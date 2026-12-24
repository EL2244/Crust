#!/bin/bash
# verifiers.sh [measure]: the verifiers of the short tower's block proof, of the seal and of the shortened block proof, compiled for AArch64
# from their x86 sources. Writes verifiers.out. The proofs come from the x86 provers (verifier_inputs.sh).
. "$(dirname "$0")/runs.sh"; S=$C/shared; N=$S/proof-node; B=$C/short-proofs/short-tower-block; cd "$W" || exit
[ -f seal/910/seal ] || bash $here/verifier_inputs.sh $W > /dev/null 2>&1 || exit 1
F="-O3 -w -fno-strict-aliasing $ARM -ffunction-sections"; wide="-DNEON_AVX2 -include avx512_on_neon.h"
$CLANG -std=gnu11 $F -static -Wl,--gc-sections -DFB0=1 -DSOURCES='"-"' -DPORTABLE -DVERIFIER_ONLY -DNO_MAIN -DFORM=4 -DNW=6 -I$B -I$N/batch -I$N/common -I$here \
  -include portable.h -include unused_x86.h $here/{verify_block,light_tables}.c $B/{main,oracle,load}.c $N/batch/blake3.c -lm -o verify-block
rm -rf copy; mkdir -p copy/{shared,short-proofs}; cp -r $S/{terminal-layers,terminal-common,proof-node,binary-kernels,masked-seal} copy/shared
cp -r $C/short-proofs/projected-quotient-staggered copy/short-proofs; cp -r $C/short-proofs/recursive-backend-block-proof copy/short-proofs/terminal; cd copy/short-proofs/terminal || exit; python3 $here/verifiers_neon.py || exit 1; N=../../shared/proof-node
$CLANG -std=gnu11 $F $wide -static -I$S/binary-kernels ../../shared/masked-seal/main.c -lm -o $W/verify-seal
lib() { # name, folder, flags, exported names, sources
  for f in ${@:5}; do $CLANG -std=gnu11 $F $wide $3 -DNW=6 -DFB0=1 -I$2 -I$N/batch -I$N/common -c $f -o $1.$(basename $f .c).o; done
  aarch64-linux-gnu-ld -r $1.*.o -o $1.x; aarch64-linux-gnu-objcopy -w --keep-global-symbol=$4 $1.x
}
lib top inner-top "-DFORM=3 -include inner-top/noenv.h" 'nt_*' inner-top/top_join.c $N/batch/{blake3,tables}.c
lib ranked ranked -DFORM=2 'nx_*' ranked/ranked_join.c $N/batch/{blake3,tables,formats}.c
$CLANG --driver-mode=g++ -std=c++17 $F $wide -Wno-c++11-narrowing -Iterminal -I../../shared/terminal-{layers,common} -I../../shared/terminal-common \
  terminal/terminal.cpp $here/terminal_support.cpp top.x ranked.x -static -Wl,--gc-sections,--unresolved-symbols=ignore-all -o $W/verify-terminal # the provers are left out
cd "$W" || exit; pin=$($arm ./verify-terminal i terminal/tower-fast.img | head -1 | cut -c1-64)
tables=$($arm ./verify-block save files/image light)
all() {
  for n in 75 1024; do run block-$n ./verify-block files/image blocks/statement.$n block.$n 4; done
  for n in 75 1024; do TABLES=$tables run light-$n ./verify-block light blocks/statement.$n block.$n 4; done
  for n in 75 910; do run seal-$n ./verify-seal verify seal/image seal/$n/list seal/$n/seal 5; done
  for n in 512 12288; do ANCHORS=terminal/table run terminal-$n ./verify-terminal v terminal/tower-fast.img $pin terminal/list-$n.0 terminal/proof.$n 2; done
}
cp light altered; printf x | dd of=altered bs=1 seek=5000000 conv=notrunc status=none
TABLES=$tables $arm ./verify-block altered blocks/statement.75 block.75 > altered.log
changed() { # label, proof, command: the proof as it is, then with an early byte and a late one changed
  echo -n "$1"
  for at in - 40 $(($(stat -c %s $2) - 100)); do
    cp $2 changed; [ $at = - ] || python3 -c "f = open('changed', 'r+b'); f.seek($at); b = f.read(1)[0]; f.seek($at); f.write(bytes([b ^ 1]))"
    $arm "${@:3}" 2>&1 | grep -qE "^accept|, accepted" && echo -n " accepted" || echo -n " refused"
  done; echo
}
{ changed "short tower:" block.75 ./verify-block files/image blocks/statement.75 changed 1
  TABLES=$tables changed "light verifier:" block.75 ./verify-block light blocks/statement.75 changed 1
  changed "seal:" seal/75/seal ./verify-seal verify seal/image seal/75/list changed 1
  ANCHORS=terminal/table changed "shortened:" terminal/proof.512 ./verify-terminal v terminal/tower-fast.img $pin terminal/list-512.0 changed 1
} > changed.log
finish
size() { stat -c %s $1 | awk '{ printf "%.1f", $1 / 1e6 }'; }
{ echo "Accepted: $(grep -l accept $(sed 's/ .*/.log/' digests) | wc -l) of $(wc -l < digests) runs"
  echo "Circuit files, MB: short tower $(size files/image), its light verifier $(size light), seal $(size seal/image), shortened $(size terminal/tower-fast.img)"
  echo "The light verifier's file with one byte changed: $(cat altered.log)"
  echo "A proof as it is, with byte 40 changed, and with a byte near its end changed:"; cat changed.log
} > $here/verifiers.out
