# quantumglow-stark-bench

Reproducible AVX-512 vs AVX2 benchmarks and Lean 4 formal proofs evaluating post-quantum STARK vote aggregation (`leanVM` and `Plonky3` PR #2533 Flock) against a 200 ms slot and SIMD-0772 raw ML-DSA-44 vote wire costs.

Pinned primary-source commits:
- `leanEthereum/leanVM`: `e3869eba4a948d1f9156583ae060de658f0733a7`
- `Plonky3/Plonky3` (PR #2533 Flock `p3-xmss`): `9d4e1ce0c4a5875072b354800e046ce0c17ce6e2`
- SIMD-0772 reference commit: `2d40958ce17c733d52a230d374ba1961734c3844`

> **Correction, December 23, 2026.** These results don't measure Quantumglow. [Quantumglow](https://www.anza.xyz/blog/quantumglow-will-solana%E2%80%99s-performance-survive-quantum-computing) doesn't combine votes into one proof, so it never runs the step timed here. An earlier version of this README said that Quantumglow needs STARK certificates or faster hardware. That was wrong. The measurements themselves haven't changed.

## Hardware & Build Configuration
- CPU: Intel Xeon, 8 physical cores (1 thread/core, NUMA node0), AVX-512 (`avx512f/dq/bw/vl/vbmi/vbmi2/gfni/vaes`)
- RAM: 15 GiB, 0 B swap (every run stayed under 4.7 GiB RSS with zero OOMs)
- Toolchain: `rustc 1.100.1`, `Lean 4.36.0`
- Target flags: AVX-512 (`-C target-cpu=native`) vs AVX2 (`-C target-cpu=haswell`)

## 1. Directly Measured Results (8-Core Xeon)

### `leanVM` Single-Proof XMSS Aggregation (`log_inv_rate = 2`)
| XMSS Sigs | AVX-512 Prove (ms) | AVX2 Prove (ms) | AVX-512 Speedup | AVX-512 Verify (ms) | Proof Size (KiB) | Peak RSS (GiB) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 111.0 | 165.0 | 1.49x | 13.5 | 206.1 | 0.56 |
| 128 | 162.0 | 283.0 | 1.75x | 13.8 | 209.0 | 0.74 |
| 256 | 290.0 | 470.0 | 1.62x | 14.3 | 225.8 | 1.19 |
| 512 | 563.0 | 814.0 | 1.45x | 14.4 | 231.6 | 2.03 |
| 1,024 | 913.0 | 1,590.0 | 1.74x | 14.5 | 240.9 | 3.79 |
| 1,300 | 1,114.0 | 1,894.0 | 1.70x | 14.8 | 252.2 | 4.58 |

### `leanVM` Recursive Proof Merges (`log_inv_rate = 1`)
| Merge Arity | Sigs / Leaf | AVX-512 Prove (ms) | AVX2 Prove (ms) | AVX-512 Speedup | AVX-512 Verify (ms) | Proof Size (KiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2-to-1 | 650 | 209.0 | 355.0 | 1.70x | 22.1 | 322.0 |
| 2-to-1 | 1,300 | 217.0 | 433.0 | 2.00x | 22.0 | 321.9 |
| 4-to-1 | 325 | 369.0 | 675.0 | 1.83x | 22.0 | 302.9 |
| 8-to-1 | 162 | 619.0 | 1,032.0 | 1.67x | 22.6 | 316.1 |

### `Plonky3` PR #2533 Single-Proof Flock (`p3-xmss`)
| XMSS Sigs | AVX-512 Prove (ms) | AVX2 Prove (ms) | AVX-512 Speedup | AVX-512 Verify (ms) | Proof Size (KiB) | Max RSS (MiB) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 190.4 | 290.3 | 1.53x | 51.0 | 254.8 | 809.0 |
| 128 | 212.6 | 395.5 | 1.86x | 51.2 | 263.9 | 808.8 |
| 256 | 273.1 | 639.0 | 2.34x | 51.4 | 273.8 | 939.0 |
| 512 | 416.2 | 948.7 | 2.28x | 51.7 | 285.0 | 1,509.0 |
| 1,024 | 585.0 | 1,525.8 | 2.61x | 51.9 | 304.2 | 2,148.9 |

At 1,024 signatures on 8-core AVX-512, Plonky3 Flock beats `leanVM` on single-proof proving by **1.56x** (`585.0 ms` vs `913.0 ms`) with **1.81x** less RAM (`2.10 GiB` vs `3.79 GiB`), while `leanVM` beats Plonky3 on verification by **3.56x** (`14.5 ms` vs `51.9 ms`), proof size by **20.8%** (`240.9 KiB` vs `304.2 KiB`), and recursive merging (Plonky3's 36.9 s / 15 GB recursive tree was not run on this 15 GiB box).

## 2. Proving Time Against a 200 ms Slot

### Directly Measured 8-Core AVX-512 Critical Paths (Compute-Only, Zero WAN)
- Even a single 2-to-1 `leanVM` merge (`209.0 ms` prove + `22.1 ms` verify = `231.1 ms`) exceeds 200 ms before leaf proving or WAN vote collection.
- Single-proof Plonky3 Flock (1,024 sigs): `636.9 ms` compute-only (`3.18x` over 200 ms).
- Fastest recursive `leanVM` tree (depth-1 4-to-1 over 256-sig leaves): `681.1 ms` compute-only (`3.41x` over 200 ms).
- Single-proof `leanVM` (1,024 / 1,300 sigs): `927.5 ms` / `1,128.8 ms` compute-only.

### Explicitly Modeled 32/64-Core AVX-512 Projections (Not Directly Measured)
Using optimistic `3.0x` (32-core) and `4.5x` (64-core) prover scaling over measured 8-core AVX-512 times plus `40 ms` WAN collection and measured verify latency:
- 32-core Plonky3 Flock (1,024 sigs): `195.0 ms` prove + `51.9 ms` verify + `40.0 ms` WAN = `286.9 ms` (MISS)
- 64-core Plonky3 Flock (1,024 sigs): `130.0 ms` prove + `51.9 ms` verify + `40.0 ms` WAN = `221.9 ms` (MISS)
- 32-core depth-1 4-to-1 `leanVM` (1,024 sigs): `96.7 ms` leaf + `123.0 ms` merge + `22.0 ms` verify + `40.0 ms` WAN = `281.7 ms` (MISS)
- 64-core depth-1 4-to-1 `leanVM` (1,024 sigs): `64.4 ms` leaf + `82.0 ms` merge + `22.0 ms` verify + `40.0 ms` WAN = `208.5 ms` (MISS)

## 3. Bandwidth Comparison vs SIMD-0772
These figures use the draft at `2d40958c`, with a 76-byte header on each chunk. The version merged on December 23, 2026 has a 44-byte header, so a vote is 2,552 bytes. That makes the ratios below 10.59x, 8.39x and 12.85x.

Raw ML-DSA-44 votes under SIMD-0772 cost `2,648 B/vote` (`2,420 B` sig + 3 QUIC chunk headers at `76 B` each):
- At 1,024 validators: `2,648.0 KiB` raw vs `240.9 KiB` `leanVM` (**10.99x** smaller) and `304.2 KiB` Plonky3 Flock (**8.70x** smaller).
- At 1,300 validators: `3,361.7 KiB` raw vs `252.2 KiB` `leanVM` (**13.33x** smaller).

Conclusion: STARK vote aggregation needs 8.4x to 12.9x less bandwidth than raw ML-DSA-44 votes in the merged format (8.7x to 13.3x in the draft), but on the hardware tested here proving takes longer than a 200 ms slot. A design that aggregates votes this way would have to do it across several slots or with faster provers. Quantumglow avoids the step instead.

## 4. Lean 4.36.0 Formal Verification
`lean/QuantumglowStarkBounds.lean` builds cleanly with **0 `sorry`** and **0 custom axioms** (13 main theorems plus 8 helper lemmas) proving stake sums for disjoint sets of validators (disjointness is a condition of the model, not a result), the arithmetic of 60%/80% quorum intersection (20%/60%), strict depth monotonicity, the 200 ms recursive wall (`tMerge + tVerify > 200`), and more than 13x compression against the draft's vote size. The last one doesn't hold for the merged format, where the ratio is 12.85x. The proofs don't cover the STARK systems themselves.

## Reproducing Locally

```bash
# 1. Fetch pinned upstream leanVM and Plonky3 PR #2533 commits
./scripts/fetch-upstream.sh

# 2. Verify Lean 4.36.0 formal proofs
cd lean && lake build

# 3. Inspect raw benchmark receipts
cat ../results.json
```

## License

MIT. See [LICENSE](LICENSE).
