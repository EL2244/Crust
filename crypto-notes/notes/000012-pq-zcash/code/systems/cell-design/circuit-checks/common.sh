# Shared by the scripts that run the Lean checkers. They need cargo, the Lean set-up of lean/README.md and 4 GB in TMPDIR.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
ulimit -s 1000000
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
# program FOLDER MODULE: compiles a Lean program and prints its path
program() { (cd "$root/lean" && python3 build.py --exe "$1/$2.lean" >&2 && echo "$root/lean/_build/bin/$1/$2"); }
# exported WORKSPACE PACKAGE ARGS..: runs an exporter into a new folder, and enters it
exported() { w=$1 p=$2; shift 2; d=$(mktemp -d); (cd "$root/code/shared/$w" && cargo run -q --release -p "$p" --bin export "$d" "$@"); cd "$d"; }
# each PROGRAM ARGS.. -- FILES..: one process for each file, JOBS at a time, with the lines in the order of the files
each() { c=; while [ "$1" != -- ]; do c="$c $1"; shift; done; shift; printf '%s\n' "$@" | xargs -P "${JOBS:-4}" -I{} sh -c "$c ./{} > {}.line"; for f; do cat "$f.line"; done; }
# the files of deleted checks, and a count
mutants() { ls | grep '\.' | grep -v '\.line$'; }
tally() { awk '{print} /: refused/ {n++} END {print n " of " NR " refused"}'; }
done_with() { cd /; rm -r "$d"; }
