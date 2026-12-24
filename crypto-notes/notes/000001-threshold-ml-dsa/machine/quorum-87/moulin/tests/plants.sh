#!/bin/bash
# plants.sh OUT: OUT/coord.so and core.so with faults in the printed coordinator, its glue and the coordinator's code, each switched on by PLANT=1 .. 18; OUT comes from build.sh.
# Then: PLANTS=8 judge.py OUT framing, and PLANT=K stage.py OUT READY SEED COUNT both, which must fail for K = 9 to 16; 17, 18: accuse.py
set -eo pipefail; H=$(cd "$(dirname "$0")" && pwd); mkdir -p $1/planted/{core,batchcoord}; cp $H/../caller/*.h $H/../caller/{coord,core,batchcoord}.c $1/planted/; cp ${BATCHCOORD:-$H/../gen-batch}/* $1/planted/batchcoord; cp ${CORE:-$H/../gen-phase}/* $1/planted/core; cd "$1/planted"
echo 'char *getenv(const char *); int atoi(const char *); static int planted(int k) { const char *x = getenv("PLANT"); return x && atoi(x) == k; }' | tee -a core/prog.h batchcoord/prog.h >> coord_math.h
sed -i -e '/^#endif/{h;d}' -e '$G' core/prog.h batchcoord/prog.h
sed -i -e 's/= p_j_printed(key/= planted(1) | p_j_printed(key/' -e 's/pub\[644 + j\]/pub[644 - 128 * planted(2) + j]/' -e 's/pub\[644 + i\]/pub[644 - 128 * planted(5) + i]/' \
  -e 's/no = p_h_count(1, pub + 900, n)/& + planted(4) * (p_h_count(0, pub + 900, n) - 1)/' -e 's/sift(f, 2 \* f + 1, n,/sift(f, 2 * f + !planted(6), n,/' \
  -e 's/sift(f, 2 \* f + 1, 1792,/sift(f, 2 * f + !planted(7), 1792,/' -e 's/= p_r_covers(i, hd, v, h + 128)/= planted(9) | p_r_covers(i, hd, v, h + 128)/' \
  -e 's/= p_r_nil(a + y, 32)/= planted(10) | p_r_nil(a + y, 32)/' -e 's/r = p_r_nil(t, 64)/r = p_r_nil(t, 64 - 32 * planted(11))/' -e 's/fresh |= m\[u\]/fresh |= !planted(12) \& m[u]/' \
  -e 's/r = p_r_nil(z, 64)/r = planted(13) | p_r_nil(z, 64)/' -e 's/yes < 2 \* f/yes < 2 * f + planted(14)/' -e 's/st\[1\] = st\[5\]/st[1] = st[5] | planted(15)/' \
  -e 's/= p_r_wide(i, hd, v)/= planted(16) | p_r_wide(i, hd, v)/' core/prog.c
sed -i -e 's/c->out\[i\] != 2) bench(c, i); }$/c->out[i] != 2) (planted(3) ? cheat : late)(F, i); }/' coord_hear.h
sed -i -e 's/hd\[3\] + 1, n, p, a, w \* n/hd[3] + !planted(8), n, p, a, w * n/' batchcoord/prog.c
sed -i -e 's/if (!ok) code\[i\] = -1; }/if (!ok || (planted(17) \&\& r->batch \&\& n == 5 \&\& !i)) code[i] = -1; }/' coord_rounds.h
sed -i -e 's/|| (n > 2 \&\& msg\[i\].n < /|| (planted(18) \&\& !i) &/' coord_judge.h; sed -i -e 's/(planted(17) /((planted(17) | planted(18)) /' coord_rounds.h
[ $(cat coord_judge.h coord_rounds.h core/prog.c coord_hear.h batchcoord/prog.c | grep -o 'planted([0-9]*)' | sort -u | wc -l) = 18 ]
gcc -O1 -w -fPIC -Icore -c core.c; gcc -O1 -w -fPIC -Ibatchcoord -c batchcoord.c; gcc -shared core.o -o ../core.so; gcc -O1 -w -fPIC -shared -I../c coord.c core.o batchcoord.o -o ../coord.so
