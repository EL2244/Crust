#!/bin/bash
# translate.sh [--check]: runs Charon and Aeneas (extract.py), then translate.py, which can write to lean/Sylvanite/Gen only.
[ $# = 0 -o "$*" = --check ] || { sed -n '2s/^# //p' "$0" >&2; exit 2; }
root=$(realpath "${SYLV_ROOT:-$(dirname "$0")/..}") && cd "$(dirname "$0")" || exit 1
[ "$*" = --check ] && out=() || out=("$root/lean/Sylvanite/Gen")
SYLV_ROOT=$root python3 extract.py && SYLV_ROOT=$root exec ./jail "${out[@]}" -- python3 translate.py "$@"
