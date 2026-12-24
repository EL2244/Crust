#!/bin/bash
# translate.sh CODE            writes Fastp/{Types,Funs,Steps}.lean from the crate in CODE
# translate.sh CODE --check    fails if they differ from what the crate gives, for x86-64 Linux and for the other targets
# translate.sh CODE --to DIR [rustc options]   writes DIR/fastp.llbc and DIR/Fastp, without source.py
# CHARON and AENEAS are what tools.sh builds. Other targets take their core from rust-src.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); code=$(cd "$1" && pwd); mode=${2:-}; tmp=$(mktemp -d); trap 'rm -rf $tmp' EXIT
export CARGO_PKG_VERSION_MAJOR=0 CARGO_PKG_VERSION_MINOR=1 CARGO_PKG_VERSION_PATCH=0
NIGHTLY=nightly-2026-08-18
translate() { # DIR SYSROOT OPTIONS..
  local out=$1 sysroot=$2; shift 2; mkdir -p $out
  (cd $code; ${CHARON:-charon} rustc --preset=aeneas --sysroot $sysroot --abort-on-error --include core::num::_::wrapping_neg --include core::num::_::div_ceil \
    --opaque crate::arch --opaque crate::system::to_line --opaque crate::other::escape --opaque crate::other::text --opaque crate::chains::STEPS --exclude crate::system::store_bypass ${more:-} --dest-file $out/fastp.llbc -- \
    --crate-name=fastp --crate-type=lib --edition=2021 -Awarnings "$@" rust/src/lib.rs)
  python3 $here/tools-aeneas/subset.py $out/fastp.llbc
  ${AENEAS:-aeneas} -backend lean -dest $out -subdir Fastp -split-files -filter-trait-methods -max-recdepth 50000 -no-progress-bar -sequential -abort-on-error $out/fastp.llbc > $out/log
  python3 $here/tools-aeneas/steps.py $code > $out/Fastp/Steps.lean; rm $out/Fastp/*_Template.lean; python3 $here/tools-aeneas/names.py $out/Fastp
}
asm='feature="asm"'
if [ "$mode" = --to ]; then out=$(mkdir -p $3 && cd $3 && pwd); shift 3; translate $out default --cfg $asm "$@"; exit; fi
python3 $here/tools-aeneas/source.py $code
sha256sum $(command -v ${CHARON:-charon} ${AENEAS:-aeneas})
if [ -z "$mode" ]; then translate $tmp/x default --cfg $asm; cp $tmp/x/Fastp/* $here/Fastp/; python3 $here/tools-aeneas/source.py $code --write; exit; fi
core() { # builds core for a target
  mkdir -p $tmp/e/src $tmp/sys/lib/rustlib/$1/lib; printf '[package]\nname="e"\nedition="2021"\n[workspace]\n' > $tmp/e/Cargo.toml; echo '#![no_std]' > $tmp/e/src/lib.rs
  (cd $tmp/e; cargo +$NIGHTLY build -q --release -Zbuild-std=core --target $1 --message-format json |
    grep -o '"[^"]*/lib\(core\|compiler_builtins\)-[^"]*\.\(rlib\|rmeta\)"' | xargs cp -t $tmp/sys/lib/rustlib/$1/lib)
}
items() { python3 $here/tools-aeneas/items.py $1; }
translate $tmp/x default --cfg $asm &
KEEP_CALLS=1 translate $tmp/kept default --cfg $asm &
more='--opaque crate::other::ASSEMBLY' # unknown, as in arch
translate $tmp/plain default &
translate $tmp/miri default --cfg miri &
wait -n; wait -n; wait -n; wait -n
outside() { grep -o 'arch\.[a-zA-Z_0-9.]*\|other\.[a-z_0-9]*\|system\.[a-zA-Z_.]*\|words\.run\|black_box' $1/Fastp/Funs.lean | sort | uniq -c; }
diff <(outside $tmp/x) <(outside $tmp/kept) # the calls outside the crate are the same with KEEP_CALLS
for t in aarch64-unknown-linux-gnu aarch64-apple-darwin x86_64-pc-windows-gnu wasm32-unknown-unknown; do core $t; translate $tmp/$t $tmp/sys --target $t --cfg $asm & done
translate $tmp/fixed-x18 $tmp/sys --target aarch64-unknown-linux-gnu --cfg $asm --cfg 'feature="fixed-x18"' &
wait -n; wait -n; wait -n; wait -n; wait -n
for f in Types Funs Steps; do cmp $tmp/x/Fastp/$f.lean $here/Fastp/$f.lean; done
for d in $tmp/{plain,miri,*-*}/Fastp; do echo ${d#$tmp/}; diff <(items $here/Fastp) <(items $d) > /dev/null || { echo "differs: ${d#$tmp/}"; diff <(items $here/Fastp) <(items $d) | cut -c1-300 | head -20 || true; bad=1; }; done
[ -z "${bad:-}" ] && echo same
