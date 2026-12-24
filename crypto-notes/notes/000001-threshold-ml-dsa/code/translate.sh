#!/bin/bash
# translate.sh [--check] CRATE...  translates crates to Lean with Charon and Aeneas; see tools/translate.py.
# Cargo obeys .cargo/config.toml in each folder above a build, so the work lies where no other user can write.
export TMPDIR=${XDG_CACHE_HOME:-$HOME/.cache}/threshold-ml-dsa
mkdir -p "$TMPDIR" || exit 2
exec python3 -I -B "$(dirname "$0")/tools/translate.py" "$@"
