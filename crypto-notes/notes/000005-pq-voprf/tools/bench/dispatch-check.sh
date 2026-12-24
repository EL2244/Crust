#!/bin/bash
# dispatch-check.sh [BINARY ARGS...]: checks that code for newer CPUs runs only after the run-time test of code/ct/src/cpu.rs.
# 1. Instructions beyond baseline x86-64 appear only in on_avx2 and on_avx512, and AVX-512 only in the latter.
# 2. The program runs, with equal output, on emulated CPUs without AVX, without AVX2 and without AVX-512.
# 3. Registers are erased at their full width on a CPU that has AVX but not AVX2.
set -euo pipefail
cd "$(dirname "$0")"; unset CARGO_BUILD_BUILD_DIR
[ $# = 0 ] && { RUSTFLAGS= cargo build -q --release --target-dir target/x --bin bench; set -- target/x/release/bench v4 check "P192T blind"; }
objdump -d -C --no-show-raw-insn -M intel "$1" | python3 -c '
import re, sys
fn, bad, seen = "", {}, set()
new = re.compile(r"(v[a-z]\w+|k[a-z]+[bwdq]|andn|bextr|blsi|blsmsk|blsr|bzhi|mulx|pdep|pext|rorx|sarx|shlx|shrx|lzcnt|movbe|popcnt|pshufb|palignr|pminu[wd]|pmaxu[wd]|pmulld|pmuldq|pcmp(eq|gt)q|p?blend\w+|pinsr[bdq]|pextr[bdq]|pmov[sz]x\w+|ptest)\b")
for l in sys.stdin:
    if m := re.match(r"[0-9a-f]+ <(.*)>:", l): fn = m[1]
    elif (m := re.match(r"\s+[0-9a-f]+:\t(.*)", l)) and new.match(m[1]):
        level = re.match(r"sylvanite_ct::cpu::on_avx(?:2|(512))", fn)
        wide = re.search(r"zmm|mm(1[6-9]|2\d|3[01])|\bk[0-7]\b|vpternlog|vpro[lr]|vpmullq|vp(min|max)[us]q|vpsraq", m[1])
        if "guard::arch::registers" in fn: continue  # tests the level itself
        if not level or wide and not level[1]: bad[fn] = m[1]
        else: seen.add(level[1])
for f, i in bad.items(): print("outside its level:", f[:150], ":", i)
sys.exit(bool(bad) or seen != {None, "512"} and "no AVX2 or AVX-512 code found")'
Q=$(../pkg qemu-user)/bin/qemu-x86_64
want=$("$@" 2>/dev/null)
for cpu in qemu64 SandyBridge Haswell; do [ "$($Q -cpu $cpu "$@" 2>/dev/null)" = "$want" ] || { echo "differs or fails on $cpu"; exit 1; }; done
T=$(cd ../..; cargo test -p sylvanite --test residue --no-run --message-format json 2>/dev/null | jq -r '.executable // empty')
$Q -cpu SandyBridge $T upper_halves 2>/dev/null | grep -q "1 passed" || { echo "upper halves are not erased"; exit 1; }
echo "dispatch-check: OK"
