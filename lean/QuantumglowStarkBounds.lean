/-
  QuantumglowStarkBounds.lean
  Formal verification of recursive STARK vote-aggregation quorum soundness,
  disjointness / zero stake double-counting, 60% slow & 80% fast quorum
  threshold preservation, and 200 ms Solana slot critical-path lower bounds.

  Target: Lean 4.36.0 (pure Init, 0 sorry, 0 custom axioms).
-/

namespace QuantumglowStarkBounds

/-- Disjointness predicate on validator index lists. -/
def Disjoint (a b : List Nat) : Prop :=
  ∀ x, x ∈ a → x ∉ b

/-- Total stake weight of a validator list under weight function w. -/
def stakeSum (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => w v + stakeSum w vs

theorem stakeSum_nil (w : Nat → Nat) : stakeSum w [] = 0 := rfl

theorem stakeSum_cons (w : Nat → Nat) (v : Nat) (vs : List Nat) :
    stakeSum w (v :: vs) = w v + stakeSum w vs := rfl

theorem stakeSum_append (w : Nat → Nat) (a b : List Nat) :
    stakeSum w (a ++ b) = stakeSum w a + stakeSum w b := by
  induction a with
  | nil => simp [stakeSum]
  | cons v vs ih =>
    simp [stakeSum, ih, Nat.add_assoc]

theorem nodup_append_of_disjoint {a b : List Nat}
    (ha : a.Nodup) (hb : b.Nodup) (hd : Disjoint a b) :
    (a ++ b).Nodup := by
  induction a with
  | nil => simpa using hb
  | cons v vs ih =>
    rw [List.nodup_cons] at ha
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih ha.2 (fun x hx => hd x (List.mem_cons_of_mem v hx))⟩
    intro hmem
    rw [List.mem_append] at hmem
    cases hmem with
    | inl hvs => exact ha.1 hvs
    | inr hvb => exact hd v (List.mem_cons_self) hvb

/-- Remove one occurrence of x from a list (used for subset stake bounding). -/
def eraseFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseFirst x ys

theorem mem_eraseFirst_of_ne {x y : Nat} {ys : List Nat}
    (hmem : x ∈ ys) (hne : x ≠ y) : x ∈ eraseFirst y ys := by
  induction ys with
  | nil => cases hmem
  | cons z zs ih =>
    simp only [eraseFirst]
    cases hmem with
    | head =>
      have hbeq : (x == y) = false := beq_false_of_ne hne
      rw [hbeq]
      exact List.mem_cons_self
    | tail _ hzs =>
      by_cases hzy : z == y
      · rw [hzy]
        exact hzs
      · simp [hzy]
        exact Or.inr (ih hzs)

theorem nodup_eraseFirst {x : Nat} {ys : List Nat} (h : ys.Nodup) :
    (eraseFirst x ys).Nodup := by
  induction ys with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    rw [List.nodup_cons] at h
    simp only [eraseFirst]
    by_cases hzx : z == x
    · simp [hzx, h.2]
    · simp [hzx]
      refine ⟨?_, ih h.2⟩
      intro hmem
      have hsub : ∀ u, u ∈ eraseFirst x zs → u ∈ zs := by
        clear h hzx hmem ih
        induction zs with
        | nil => intro u hu; cases hu
        | cons a as iha =>
          intro u hu
          simp only [eraseFirst] at hu
          by_cases hax : a == x
          · simp [hax] at hu; exact List.mem_cons_of_mem a hu
          · simp [hax] at hu
            cases hu with
            | inl heq => subst heq; exact List.mem_cons_self
            | inr hua => exact List.mem_cons_of_mem a (iha u hua)
      exact h.1 (hsub z hmem)

theorem stakeSum_eq_add_eraseFirst (w : Nat → Nat) {x : Nat} {ys : List Nat}
    (hmem : x ∈ ys) :
    stakeSum w ys = w x + stakeSum w (eraseFirst x ys) := by
  induction ys with
  | nil => cases hmem
  | cons z zs ih =>
    simp only [eraseFirst]
    cases hmem with
    | head =>
      simp [stakeSum]
    | tail _ hzs =>
      by_cases hzx : z == x
      · have hzeq : z = x := eq_of_beq hzx
        subst hzeq
        simp [stakeSum]
      · simp [hzx, stakeSum, ih hzs]
        omega

/-- Soundness bound: any duplicate-free subset of the active validator set has
    stake sum at most the active set's total stake. -/
theorem stakeSum_le_of_subset (w : Nat → Nat) {vs active : List Nat}
    (hnd : vs.Nodup) (hsub : ∀ x, x ∈ vs → x ∈ active) :
    stakeSum w vs ≤ stakeSum w active := by
  induction vs generalizing active with
  | nil =>
    simp [stakeSum]
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    have hv_in : v ∈ active := hsub v List.mem_cons_self
    have hsplit := stakeSum_eq_add_eraseFirst w hv_in
    have hsub' : ∀ x, x ∈ vs → x ∈ eraseFirst v active := by
      intro x hx
      have hne : x ≠ v := fun heq => hnd.1 (heq ▸ hx)
      exact mem_eraseFirst_of_ne (hsub x (List.mem_cons_of_mem v hx)) hne
    have hle := ih hnd.2 hsub'
    rw [stakeSum_cons, hsplit]
    omega

/-- Binary recursive STARK aggregation tree over validator vote leaves. -/
inductive AggTree where
  | leaf (validators : List Nat) : AggTree
  | merge (left right : AggTree) : AggTree
  deriving Repr

/-- Flatten all validator indices attested by an aggregation tree. -/
def AggTree.validators : AggTree → List Nat
  | .leaf vs => vs
  | .merge l r => l.validators ++ r.validators

/-- Claimed stake weight computed bottom-up inside the recursive STARK circuit. -/
def AggTree.claimedStake (w : Nat → Nat) : AggTree → Nat
  | .leaf vs => stakeSum w vs
  | .merge l r => l.claimedStake w + r.claimedStake w

/-- Depth of the recursive merge tree (0 for a single leaf proof). -/
def AggTree.depth : AggTree → Nat
  | .leaf _ => 0
  | .merge l r => 1 + max l.depth r.depth

/-- Circuit validity invariant: every leaf enforces unique validator indices and
    every 2-to-1 merge enforces disjoint validator sets across its two children. -/
def AggTree.valid : AggTree → Prop
  | .leaf vs => vs.Nodup
  | .merge l r => l.valid ∧ r.valid ∧ Disjoint l.validators r.validators

/-- Theorem 1: A valid recursive STARK aggregation tree never double-counts any validator. -/
theorem AggTree.valid_nodup {t : AggTree} (hv : t.valid) : t.validators.Nodup := by
  induction t with
  | leaf vs => exact hv
  | merge l r ihl ihr =>
    rcases hv with ⟨hl, hr, hdisj⟩
    exact nodup_append_of_disjoint (ihl hl) (ihr hr) hdisj

/-- Theorem 2: Recursive merge preserves exact stake sum with zero drift. -/
theorem AggTree.claimedStake_eq_stakeSum (w : Nat → Nat) (t : AggTree) :
    t.claimedStake w = stakeSum w t.validators := by
  induction t with
  | leaf vs => rfl
  | merge l r ihl ihr =>
    simp [AggTree.claimedStake, AggTree.validators, ihl, ihr, stakeSum_append]

/-- Theorem 3: A valid tree whose leaves only cite active validators can never
    claim more stake than the total active stake. -/
theorem AggTree.claimedStake_le_total (w : Nat → Nat) {t : AggTree} {active : List Nat}
    (hv : t.valid) (hsub : ∀ v, v ∈ t.validators → v ∈ active) :
    t.claimedStake w ≤ stakeSum w active := by
  rw [AggTree.claimedStake_eq_stakeSum]
  exact stakeSum_le_of_subset w (AggTree.valid_nodup hv) hsub

/-- Exact integer Alpenglow / SIMD-0772 quorum predicates:
    60% slow finalization (5 * stake >= 3 * total) and
    80% fast finalization (5 * stake >= 4 * total). -/
def hasSlowQuorum (stake totalStake : Nat) : Prop :=
  5 * stake ≥ 3 * totalStake

def hasFastQuorum (stake totalStake : Nat) : Prop :=
  5 * stake ≥ 4 * totalStake

/-- Theorem 4: 80% fast finalization strictly implies 60% slow finalization. -/
theorem fast_implies_slow_quorum {s T : Nat} (hf : hasFastQuorum s T) :
    hasSlowQuorum s T := by
  unfold hasFastQuorum hasSlowQuorum at *
  omega

/-- Theorem 5: Recursive tree merge preserves 60% slow quorum monotonically. -/
theorem merge_preserves_slow_quorum (w : Nat → Nat) (l r : AggTree) (T : Nat)
    (h : hasSlowQuorum (l.claimedStake w) T ∨ hasSlowQuorum (r.claimedStake w) T) :
    hasSlowQuorum ((AggTree.merge l r).claimedStake w) T := by
  simp only [AggTree.claimedStake, hasSlowQuorum] at *
  cases h with
  | inl hl => omega
  | inr hr => omega

/-- Theorem 6: Recursive tree merge preserves 80% fast quorum monotonically. -/
theorem merge_preserves_fast_quorum (w : Nat → Nat) (l r : AggTree) (T : Nat)
    (h : hasFastQuorum (l.claimedStake w) T ∨ hasFastQuorum (r.claimedStake w) T) :
    hasFastQuorum ((AggTree.merge l r).claimedStake w) T := by
  simp only [AggTree.claimedStake, hasFastQuorum] at *
  cases h with
  | inl hl => omega
  | inr hr => omega

/-- Theorem 7: Quorum intersection safety bound for 60% slow quorums.
    If sA + sB - sInter <= T and both sA, sB meet 60% quorum, then sInter >= 20% of T. -/
theorem slow_quorum_intersection_20pct {sA sB sInter T : Nat}
    (hA : hasSlowQuorum sA T) (hB : hasSlowQuorum sB T)
    (hUnion : sA + sB ≤ T + sInter) :
    5 * sInter ≥ T := by
  unfold hasSlowQuorum at *
  omega

/-- Theorem 8: Quorum intersection safety bound for 80% fast quorums.
    Two 80% fast quorums must intersect in at least 60% of total stake. -/
theorem fast_quorum_intersection_60pct {sA sB sInter T : Nat}
    (hA : hasFastQuorum sA T) (hB : hasFastQuorum sB T)
    (hUnion : sA + sB ≤ T + sInter) :
    5 * sInter ≥ 3 * T := by
  unfold hasFastQuorum at *
  omega

/-- Critical-path latency (in ms) of a depth-d recursive STARK aggregation tree:
    WAN vote collection + leaf proving + d sequential merge levels + final verify. -/
def criticalPathMs (tCollect tLeaf tMerge tVerify depth : Nat) : Nat :=
  tCollect + tLeaf + depth * tMerge + tVerify

/-- Solana Alpenglow / Quantumglow 200 ms slot budget predicate (SIMD-0525). -/
def fitsSlot200ms (totalMs : Nat) : Prop :=
  totalMs ≤ 200

/-- Theorem 9: Critical-path latency is strictly increasing in tree depth when tMerge > 0. -/
theorem criticalPath_strict_mono_depth {tCollect tLeaf tMerge tVerify d1 d2 : Nat}
    (hm : tMerge > 0) (hd : d1 < d2) :
    criticalPathMs tCollect tLeaf tMerge tVerify d1 <
    criticalPathMs tCollect tLeaf tMerge tVerify d2 := by
  unfold criticalPathMs
  have hmul : d1 * tMerge < d2 * tMerge := Nat.mul_lt_mul_of_pos_right hd hm
  omega

/-- Theorem 10: General 200 ms hardware-wall lower bound.
    Whenever a single merge + verify exceeds 200 ms, NO recursive tree of depth >= 1
    can fit inside a 200 ms slot regardless of leaf parallelism or zero WAN latency. -/
theorem recursive_wall_exceeds_200ms {tCollect tLeaf tMerge tVerify depth : Nat}
    (hdepth : depth ≥ 1) (hwall : tMerge + tVerify > 200) :
    ¬ fitsSlot200ms (criticalPathMs tCollect tLeaf tMerge tVerify depth) := by
  unfold fitsSlot200ms criticalPathMs
  have hmul : depth * tMerge ≥ 1 * tMerge := Nat.mul_le_mul_right tMerge hdepth
  omega

/-- Theorem 11: Instantiation with directly measured 8-core Xeon AVX-512 leanVM
    2-to-1 recursion (tMerge = 209 ms, tVerify = 22 ms, commit e3869eba). -/
theorem measured_leanvm_8core_avx512_recursion_exceeds_200ms
    (tCollect tLeaf depth : Nat) (hdepth : depth ≥ 1) :
    ¬ fitsSlot200ms (criticalPathMs tCollect tLeaf 209 22 depth) := by
  exact recursive_wall_exceeds_200ms hdepth (by omega)

/-- Theorem 12: Instantiation with directly measured 8-core Xeon AVX-512 single-proof
    1,024-validator aggregation (Plonky3 Flock 585 + 52 = 637 ms; leanVM 913 + 15 = 928 ms). -/
theorem measured_single_proof_1024_exceeds_200ms (tCollect : Nat) :
    ¬ fitsSlot200ms (criticalPathMs tCollect 585 0 52 0) ∧
    ¬ fitsSlot200ms (criticalPathMs tCollect 913 0 15 0) := by
  unfold fitsSlot200ms criticalPathMs
  omega

/-- Theorem 13: SIMD-0772 unaggregated ML-DSA-44 vote wire cost vs STARK certificate.
    Each vote is 3 QUIC chunks (3 * 76 B headers + 2420 B signature = 2648 B).
    At 1,300 validators, raw votes take 3,442,400 B (>13x a 252.2 KiB leanVM certificate). -/
theorem simd0772_vote_wire_bytes_and_compression :
    3 * 76 + 2420 = 2648 ∧
    1300 * 2648 = 3442400 ∧
    3442400 > 13 * 258253 := by
  omega

end QuantumglowStarkBounds
