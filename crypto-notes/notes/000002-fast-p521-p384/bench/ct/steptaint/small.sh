#!/bin/bash
# small.sh [DIR]: follows secrets through ../../../code/small (gcc, clang, rustc; every field) and ../../../go, then seeds leaks.
# Needs x86-64 with AVX-512 IFMA.  WORKERS processes run at once.
cd "$(dirname "$0")"; mkdir -p ${1:-build}; dir=$(realpath ${1:-build}); w="--workers ${WORKERS:-4}"; status=0
status_branch='\[3 times;.*result\.rs' # the crate's ? on the status in public_key and sign, once a run
step() { echo "== $*" | sed "s|$dir/||g; s|$dir|build|"; python3 "$@" $w || status=1; }
again() { step "$@" > $dir/again.log; grep -v -E '^(ok|     discloses)' $dir/again.log; } # a pass that repeats the operations: reports and totals
echo "# bash small.sh on $(uname -m); gcc $(gcc -dumpfullversion), clang $(clang -dumpversion), $(rustc -V | cut -d' ' -f1,2), $(go env GOVERSION). After the name of a build: the bits of cpu (code/small/c/fastp.h)."
echo "# Left tainted: tables at the random scale, results, the digest, keys in the objects that hold them, and the copy of the random bytes made for the test's rand.Reader."
cargo build -q --locked --release --target-dir $dir/target && cp $dir/target/release/steptaint $dir || exit 2
for cc in gcc clang; do make -s -C .. OUT=$dir CC=$cc step go || exit 2; done
GOAMD64=v3 make -s -C .. OUT=$dir/v3 go || exit 2
(cd $dir/go && CGO_ENABLED=0 go build -tags ct,purego -o ../purego/ctgo ./ctgo) || exit 2
for model in 0xc06f0 0x806f0 0xa06d0 0xa10f10 0xb00f20; do # the settings for Emerald, Sapphire and Granite Rapids, Zen 4 and Zen 5
    rm -rf "${dir:?}/package"; cp -r ../../../go $dir/package; perl -0pi -e "s/ifmaFormats\(cpuModel\(\)\)/ifmaFormats(0, $model)/ or die" $dir/package/ifma_amd64.go || exit 2
    perl -0pi -e "s/isIntel\(cpuModel\(\)\)/isIntel(genuineIntel, $model)/ or die" $dir/package/cpu_amd64.go || exit 2
    make -s -C .. OUT=$dir/$model GO=$dir/package go || exit 2
done
all=$(for cc in gcc clang rust; do for cpu in 0 2 34 290 3 35 163 515 579 1539 8707 16387 65538 65570 65826 65539 65571 65699 66115 67075 74243; do echo $dir/step_$cc.so:$cpu; done; done)
step steptaint.py --build $dir --discloses "$status_branch" $all
STEPTAINT_PLACE=3,5,1,9fc0 STEPTAINT_TRIALS=0 again steptaint.py --build $dir --discloses "$status_branch" --only 'base|_sign|ecdh |with' $all
python3 gostep.py $dir control > $dir/controls.log
tool="--tool $dir/steptaint"
step gostep.py $dir/0xc06f0 ifma avx2 go $tool
again gostep.py $dir/0xc06f0 ifma avx2 go $tool --cold
for model in 0x806f0 0xa06d0 0xa10f10 0xb00f20; do again gostep.py $dir/$model ifma $tool; done
again gostep.py $dir/0xa10f10 avx2 go --only sign $tool # with the drains that Intel's cores skip
again gostep.py $dir/v3 ifma avx2 go $tool
step gostep.py $dir/purego go $tool
GOSTEP_MXCSR=1fa0 again gostep.py $dir/0xc06f0 ifma avx2 --only 'sign|mul_base|ecdh' $tool
[ "$(sed -n -E 's/^FAIL \S+ \S+ ([a-z_]+): .*/\1/p' $dir/controls.log | sort | xargs)" = "branch branch_rare lookup_large lookup_small" ] && echo "== controls: the four leaks are reported" || { echo "controls not as expected"; status=2; }
echo "== seeded.py"; python3 seeded.py $dir || status=2
exit $status
