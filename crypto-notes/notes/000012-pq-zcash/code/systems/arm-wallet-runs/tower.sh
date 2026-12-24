#!/bin/bash
# tower.sh [x86 | measure]: the wallets of the short and the graded tower. Writes tower.out. The circuits and payments take five minutes to make.
. "$(dirname "$0")/runs.sh"; T=$C/systems/tower-specification; P=$C/shared/wallet-proof; H=$C/sets/pruned-epoch-nonspend/child; cd "$W" || exit
neon="$ARM -D__SSE4_1__ -D__PCLMUL__ -DNEON_CLEAN_INDEX"; F="-O3 -fno-strict-aliasing -w -Wno-narrowing"
[ $(uname -m) = aarch64 ] && host=$neon || host=-march=native
if [ ! -f graded/tag.bin ]; then
  gcc -O3 $host -w -c $P/keccak8.c -o keccak8.o || exit 1; g++ $F $host -std=c++20 $P/emit.cpp keccak8.o -o emit || exit 1
  ARCH=$host sh $T/circuits/make.sh circuits > /dev/null || exit 1
  for kind in short graded; do
    text=$C/systems/proof-tower-machine-checks/image/main.txt; from=; [ $kind = graded ] && text=$C/short-proofs/graded-tower-seal/proofs/graded.txt from=graded-
    mkdir -p $kind; for e in circ wit vars; do cp circuits/${from}V.$e $kind/V.$e; cp circuits/${from}S.$e $kind/S.$e; done
    (cd "$T" || exit; cargo build --release -q --features "${from%-}" --bin payments --target-dir $W/cargo-$kind 2> /dev/null) || exit 1
    (cd "$kind" || exit; PYTHONPATH=$C/systems/proof-tower-machine-checks/image PYTHONDONTWRITEBYTECODE=1 python3 - $text <<'END'
import pack, subprocess, sys
p = pack.read_params(open(sys.argv[1]).read())
for lane in "VS":
    s = dict(w.split("=", 1) for w in p[lane])
    shape = ",".join([s[k] for k in pack.SHAPE] + ["15", p["net"][0], p["branch"][0], "0", "0", s.get("margin", "0")])
    open(lane + ".shape", "w").write(shape + "\n")
    subprocess.run(["../emit", lane + ".circ", shape, lane + ".prog"], check=True, stdout=subprocess.DEVNULL)
pack.spill("tag.bin", pack.tag_block(p))
END
    ) || exit 1
  done
fi
for kind in short graded; do [ -x cargo-$kind/release/payments ] || { echo "cargo-$kind/release/payments is missing" >&2; exit 1; }; done
if [ "$mode" != x86 ]; then # the NEON kernels go into a copy of the prover
  rm -rf prover; cp -r $P prover; patch -s -p1 -d prover < $here/wallet_neon.patch || exit 1; P=prover
fi
for k in short:4096 graded:16384; do kind=${k%:*} rows=${k#*:} # of the history proof
  H1="$F -std=gnu++17 -fno-aggressive-loop-optimizations -I$H/common -I$H/fast -DROWS$rows -c $T/circuits/history/history.cpp -o history-$kind.o"
  P1="$F -std=c++20 -static -I$P -I$here -I$T/circuits -DHISTORY(f)=history${rows}_##f $here/tower_pay.cpp history-$kind.o -o pay-$kind"
  if [ "$mode" = x86 ]; then
    gcc -O3 -march=native -c $T/circuits/witness.c || exit 1; g++ -march=native $H1 && g++ -march=native $P1 witness.o keccak8.o
  else
    aarch64-linux-gnu-gcc -O3 $neon -c $T/circuits/witness.c || exit 1
    aarch64-linux-gnu-g++ $neon -DPORT -DW16 -fopenmp $H1 &&
      $CLANG --driver-mode=g++ $neon -DWALLET_TRIES $P1 witness.o $C/shared/neon/*.s -lgomp
  fi || exit 1
  (cd "$here" || exit; rust tower-sign sign-$kind ${kind#short}) || exit 1
done
payment() { # kind, age in epochs, and a third word for an account with two signers. Prints the folder and the number of a payment
  d=payments-$1-$2$3
  [ -d $d ] || cargo-$1/release/payments $d payments=$([ -n "$3" ] && echo 16 || echo 6) epochs=$2 oldest=1 filler=300 > /dev/null
  if [ -z "$3" ]; then echo $d $(od -v -A n -t u8 -w16 $d/reads.index | awk '$2 > most || NR == 1 { most = $2; k = NR - 1 } END { print k }')
  else echo $d $(python3 -c "b = open('$d/s.sig', 'rb').read(); n = len(b) // 32; print([b[2 * k * n:][:n] != b[(2 * k + 1) * n:][:n] for k in range(16)].index(True))"); fi
}
all() {
  for k in "graded 4095 2054 1027 1023 514 206 103 0" "short 2046 1027 514 103 0"; do set -- $k; kind=$1; shift
    for age; do
      case $age in 0 | 1027) unset HISTORY_ONLY;; *) export HISTORY_ONLY=1;; esac # the other proofs do not depend on the age
      run $kind-$age ./pay-$kind $kind $(payment $kind $age)
    done
    run $kind-sign ./sign-$kind
  done
  run graded-shared ./pay-graded graded $(payment graded 0 shared)
}
export OMP_NUM_THREADS=1
finish
