# test.sh : ports the prover, builds the three forms under -DTEST and compares their proofs
cd "$(dirname "$0")"; ulimit -s 262144; mkdir -p build; cd build || exit; python3 ../../../../../shared/tower-kernels/portable/port.py ../.. .. || exit 1; python3 ../../instance.py 128 k 5 128 1 1 1 0 40 || exit 1
b(){ sh ../../build.sh demo 128 "-DTEST $M" t || exit 1; }; for M in "" -DMIDDLE; do b; DIR=$PWD/avx512bw ARCH="-march=x86-64-v4 -mpclmul -mprefer-vector-width=512" b; DIR=$PWD/avx2 ARCH="-march=x86-64-v3 -mpclmul -DA2" b; for x in ../.. avx512bw avx2; do [ -x $x/build/demo128t ] || { echo "missing $x/build/demo128t" >&2; exit 1; }; done
for x in ../.. avx512bw avx2; do $x/build/demo128t 1 k.stm k.wit > o; grep -E '^prove . check|^fast' o | tr '\n' ' '; grep '^body digest' o; done | uniq -c | sed "s/^ */K 128: equal proofs /; s/body digest.*/$M/"; done
echo AVX-512 instructions in the AVX2 form: $(objdump -d --no-show-raw-insn avx2/build/demo128t | grep -cE 'zmm|%k[0-7]|vptern|vprol|gf2p8')
echo GFNI or VBMI instructions in the AVX-512BW form: $(objdump -d avx512bw/build/demo128t | grep -cE 'gf2p8|vpermb|vperm[it]2b|vpshld')
