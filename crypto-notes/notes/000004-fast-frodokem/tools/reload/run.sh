#!/bin/bash
# run.sh build            builds out/tag, out/forms and the test on the crate: out/tree, and the variants plain and stamped
# run.sh lint             > raw/lint.txt: the lint's last line on its own cases, the routines and two variants
# run.sh tag              > raw/CPU-tag.txt, seconds
# run.sh forms            > raw/CPU-forms.txt, three minutes
# run.sh BUILD SET [MODE [FROM TO]] > raw/CPU-BUILD-SET-MODE.txt, some minutes for each operation. OPERATIONS
#                         names them (default: keygen encaps decaps). FROM and TO test every placement between.
set -euo pipefail
[ "$(uname -m)" = x86_64 ] || { echo "run.sh runs on x86-64" >&2; exit 64; }
here=$(cd "$(dirname "$0")" && pwd); out=$here/out
pin() { taskset -c "$(python3 "$here/../../bench/quiet.py")" "$@"; }
if [ "$1" = lint ]; then
  "$here/lint.py" --self-test
  for build in tree plain fenced; do
    copy=$(mktemp -d); cp -r "$here/../../code/src" "$copy"
    [ $build = tree ] || python3 "$here/variant.py" $build "$copy"
    { "$here/lint.py" "$copy"/src/*/asm/x86_64/*.s || true; } |
      awk -F+ -v build=$build 'NF > 1 { routines += !seen[$1]++ } END { print build ": " $0 " in " routines + 0 " routines" }'
    rm -r "$copy"
  done
  exit
fi
if [ "$1" = build ]; then
  mkdir -p "$out"
  for program in tag forms; do cc -O2 -static "$here/$program.c" -o "$out/$program" -lm; done
  for build in tree plain stamped; do
    copy=$out/copy-$build; rm -rf "$copy"; mkdir -p "$copy/code" "$copy/tools/reload"
    cp -r "$here"/../../code/{Cargo.toml,src} "$copy/code"
    cp -r "$here"/{Cargo.toml,Cargo.lock,src} "$copy/tools/reload"
    [ $build = tree ] || python3 "$here/variant.py" $build "$copy/code"
    RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+crt-static" CARGO_TARGET_DIR=$out/target-$build \
      cargo build -q --locked --release --target x86_64-unknown-linux-gnu --manifest-path "$copy/tools/reload/Cargo.toml"
    cp "$out/target-$build/x86_64-unknown-linux-gnu/release/placed" "$out/$build"
  done
  exit
fi
echo "# $(lscpu | sed -n 's/^Model name: *//p'), $*"
[ $# -gt 1 ] || { pin "$out/$1"; exit; }
blocks=3000; [[ $2 != *SHAKE ]] || blocks=400
for operation in ${OPERATIONS:-keygen encaps decaps}; do pin "$out/$1" "$2" $operation $blocks 1040 "${3:-stack}" "${@:4}"; done
