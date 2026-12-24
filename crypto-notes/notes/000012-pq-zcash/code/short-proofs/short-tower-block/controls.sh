#!/bin/bash
# controls.sh : forgeries on the toy program, each against the verifier without one check -> controls.out
# It needs bin/ from build.sh, and compiles copies of verify.c and of the prover's rounds with hooks put in.
set -e; cd "$(dirname "$0")"; N=../../shared/proof-node; O=bin/hooks; W=work/controls; mkdir -p $O $W; ulimit -s 65536
edits() { s=$1; shift; for e; do sed -e "$e" $s | cmp -s - $s && { printf '%s: no match for %s\n' $s "$e" >&2; exit 1; }; set -- "$@" -e "$e"; shift; done; sed "$@" $s || exit 1; }   # sed, and each edit must take
edits verify.c 's/^static void refuse(/static void probe(Run *, int, Pv), drop(Run *, F *, int);\nstatic F last_error;\nstatic long last_bits, columns_at;\n&/' \
    's/^static void residual(Run \*r, int check, Pv x) {/& probe(r, check, x);/' \
    's/^  int p = flush(r);/& last_bits = bits;/' 's/^  const u8 \*data = r->b + r->at;/& columns_at = r->at;/' \
    's/^  CHECK(10, /  last_error = fm(w, y) ^ v;\n&/' \
    's/^  memcpy(all, r->residual, sizeof(Pv) \* n);/  drop(r, p, n);\n&/' > $O/verify-hooks.c
edits $N/batch/top_rounds.h 's/^  if (gk_dl == 31) pre\[1\] = F0;/  extern F list_weight; pre[1] = list_weight;/' 's/gk_dl == 34/gk_dl == 53/' \
    's/^  m\[3\] = fm(de, m\[2\]);/& if (gk_dl == 51 || gk_dl == 52) m[2 * gk_dl - 102] = m[2 * gk_dl - 101] = F0;/' > $O/top_rounds.h
cp $N/batch/interpreter.c $O
gcc -O3 -fopenmp -fno-strict-aliasing -w -march=native -mprefer-vector-width=512 -DFB0=1 -DSOURCES=\"\" -DFORM=4 -DNW=6 -DNO_MAIN \
    -I$O -I. -I$N/batch -I$N/common main.c controls.c $O/interpreter.c $(ls bin/o/*.o | grep -v '/verify\|/interpreter\|/batch\.') -lm -o bin/controls
cd "$W"; head -c 64 /dev/zero > tag
../../bin/compile-client toy:14,29,11 tag top.prog > /dev/null
python3 ../../make_formats.py ../../../folded-tower-openings/levels.tsv top.prog top.fmt
../../bin/block-proof toy . tag . 300 5000
../../bin/controls . statement batch.0
LARGER=1 ../../bin/controls . statement batch.0
