#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPOS_DIR="$ROOT_DIR/repos"
mkdir -p "$REPOS_DIR"

clone_pinned() {
  local name="$1"
  local url="$2"
  local sha="$3"
  local dest="$REPOS_DIR/$name"
  if [ -d "$dest/.git" ]; then
    echo "[skip] $name already present"
  else
    git clone --filter=blob:none "$url" "$dest"
  fi
  git -C "$dest" fetch --depth 1 origin "$sha" 2>/dev/null || true
  git -C "$dest" checkout --detach "$sha"
}

clone_pinned "leanVM" "https://github.com/leanEthereum/leanVM.git" "e3869eba4a948d1f9156583ae060de658f0733a7"
clone_pinned "Plonky3" "https://github.com/Plonky3/Plonky3.git" "9d4e1ce0c4a5875072b354800e046ce0c17ce6e2"

echo "Pinned upstream repos ready in $REPOS_DIR"
