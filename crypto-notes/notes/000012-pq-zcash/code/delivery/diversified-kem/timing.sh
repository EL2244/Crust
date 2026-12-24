# times on five builds by two compilers, then the work of key-shaped errors; three passes into timing.out; run gen.sh first
# "build" or "run" does one half only
# For the last lines Addr also draws rho and eta (32 ring elements) and adds rho.e0 - eta.s, computed on its own. This is for time only:
# the wide sampler's tables, which are at least as long as those of rho and eta, take their place, and s takes the place of e0.
cd "$(dirname "$0")"; mkdir -p bin/d; cp timing.c bin/d/
F=("-march=x86-64-v4 -mprefer-vector-width=512" "-march=x86-64-v3" "-march=x86-64-v2" "-march=x86-64-v2 -DPLAIN" "-DLN=1 -fno-tree-vectorize -fno-tree-slp-vectorize")
python3 - <<'E' || exit 1
s=open('kem.c').read()
a="u32 w[4*M+96] AL,e[M] AL;u8 t[80];"; assert a in s,a; s=s.replace(a,"u32 w[3*(4*M+96)] AL,e[M] AL;static i32 z[4*M] AL;static i16 Z[16*M] AL,y2[4*M] AL;static u32 f[M] AL;u8 t[80];")
a="mulAs(y,x->A,k->s);inv4(b,y);"; assert a in s,a; s=s.replace(a,"chiw(z,w+4*M+96,4*M);fwd16(Z,(u32*)z);mulAs(y,Z,k->s);chiw(z,w+8*M+192,4*M);fwd16(Z,(u32*)z);mulAs(y2,Z,k->s);for(int i=0;i<4*M;i++)y[i]-=y2[i];small(y);inv4(f,y);for(int i=0;i<M;i++)e[i]+=f[i];mulAs(y,x->A,k->s);inv4(b,y);")
open('bin/d/kem.c','w').write(s)
E
n=0; [ "$1" = run ] || { for f in "${F[@]}"; do for cc in gcc clang; do $cc -w -O3 -Ibin $f timing.c -o bin/tm$((n++)) -lm || exit 1; done; done
for f in "${F[@]:0:2}"; do gcc -w -O3 -Ibin $f bin/d/timing.c -o bin/tm$((n++)) -lm || exit 1; done; }
[ "$1" = build ] && exit
[ -x bin/tm11 ] || { echo "run timing.sh build first" >&2; exit 1; }
{ grep -m1 "model name" /proc/cpuinfo; for pass in 1 2 3; do n=0
for f in "${F[@]}"; do for cc in gcc clang; do echo "$cc $f: $(bin/tm$n)"; n=$((n+1)); done; done
for f in "${F[@]:0:2}"; do echo "key-shaped errors, gcc $f: $(bin/tm$n | cut -d"|" -f1)"; n=$((n+1)); done; done; } 2>&1 | tee timing.out
