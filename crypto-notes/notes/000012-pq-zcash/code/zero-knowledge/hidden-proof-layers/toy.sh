#!/bin/bash
# toy.sh [part..] : tests on a four-call toy program with uncertified shapes (build terminal-toy and compile-batch-hooks first)
# parts: plain, masked, hidden (reader and cheats, then single checks deleted), clients (two clients, two levels), flips (census; changed proofs, lists and witnesses), masks, words, rank, bits (rank of the view with one mask off; two levels, one level, masks BITS), hash, finder, get, nested (the finder through Get, on one cell)
# Without an argument, all parts run side by side and print in order. Files go to build/toy
here=$(realpath "$(dirname "$0")"); W=$here/build/toy; ALL="plain masked hidden clients flips masks words rank bits hash finder get nested"; mkdir -p $W
for x in terminal-toy compile-batch-hooks; do [ -x $here/bin/$x ] || { echo "run build.sh first" >&2; exit 1; }; done
if [ $# = 0 ]; then for p in $ALL; do bash $here/toy.sh $p > $W/$p.txt & done; wait; for p in $ALL; do cat $W/$p.txt; done; exit; fi
mkdir -p $W/$1/d; cd "$W/$1" || exit; ulimit -s 65536; export SECRET=d/secret SEED=0 OMP_STACKSIZE=64M OMP_NUM_THREADS=1
$here/bin/compile-batch-hooks - d/toy > /dev/null || exit 1
python3 -c "
import hashlib
for f,n in ('secret',32),('in1',288),('in2',544): open('d/'+f,'wb').write(hashlib.shake_128(f.encode()).digest(n)); open('d/'+f+'.lst','wb').write(hashlib.shake_128(f.encode()).digest(32))"
F="layer sch=4,8,4,8 s=120 L=21 D=6 k=180 k2=6 eta=2 q=4 a=270 t=101 t0=20 sig0=2 m0=7,6,1 thrgam=0 thrpin=0 thrq=9223372036854775 dep=13x2 gx=1"
K="layer mp=1 s=120 L=20 D=6 k2=5 eta=2 q=2 a=90 t=66 t0=20 sig0=2 m0=2 thrgam=0 thrpin=0 thrq=9223372036854775808 dep=7x9 nodes=14 gx=1 fa=2 ra=2,2,2,2,2,2,2 pa=2 tail=1"
H="layer sy=9 ua=3,3 up=3 mp=1 sch=1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2 s=120 L=20 D=6 k=180 k2=6 eta=2 q=3 a=270 t=102 t0=20 sig0=2 m0=3 thrgam=0 thrpin=0 thrq=9223372036854775808 dep=8x8 nodes=24 gx=1 fa=2 ra=2 pa=5/2 tail=2"
T=3,14,3,4,5,144,200,2/3,10,2,3,5,512,4096,6; G="lam=100 V=9 R=24 stmt=h0 nb=4"
printf '%s\n' "$G nw=184 ai=19,19 ab=4 deg=64 kl=2,10,3,4,5,144,200,2/3,9,2,3,5,512,4096,6/2,9,2,3,5,512,4096,6" "$K k=90" "$F dpar=1" > d/plain
printf '%s\n' "$G nw=236 ai=7,7,7 ab=4 deg=64 kl=$T" "$K k=93 zk=1" "$F dpar=1" > d/masked
printf '%s\n' "$G nw=236 ai=7,7,7 ab=4 deg=64 kl=$T" "$K k=93 zk=1" "$H" "$F dpar=1" > d/hidden
sed 's/dep=7x9/dep=5x9/; s/nodes=14/nodes=10/' d/plain > d/small
sed '2,3s/$/ dz=4/; 4s/t0=20 sig0=2/sig0=7 sp=1/; 4s/$/ gst=1 jb=2 gw=16 gv=4/' d/hidden > d/sorted
levels() { printf '%s\n' "lam=60 V=9 R=24 stmt=h0 nb=4 nw=$2 ai=7,7,7 ab=4 deg=999 kc=$1 kl=$5" "layer mp=1 s=120 L=20 D=6 k2=5 eta=2 q=2 a=120 t=66 t0=20 sig0=2 m0=2 lw0=9 thrgam=0 thrpin=0 thrq=9223372036854775808 dep=5x9 nodes=14 gx=1 ra=11,11 k=90 zk=1 jc=16 js=$4 jq=3 jnp=2 jd=1 jD=64 ja0=900 jk=93 jw=15 jnodes=24 jgx=1 ja=$3 jra=12,11 jdep=8x5 thrjp=0 thrjf=0 thrjq=9223372036854775808" "$F lw0=9 ua=2 up=1" > d/levels; }
two="2 238 2,3,3 3 3,19,3,4,5,160,200,2/4,10,2,3,5,512,4096,6"
# t shape mode argument [input]; del shape check,cheats.. : the cheats (bit mask) with one check deleted (30 deletes none; from 20 on, masked columns may be short)
t() { $here/bin/terminal-toy m d/img 1 1 1 d/toy d/$1 > /dev/null; $here/bin/terminal-toy $2 d/img d/toy.ops d/in${4:-1} d/in${4:-1}.lst $3 | sed '/^seed/d; s/, [0-9.]* s$//'; }
del() { s=$1; shift; for m; do MOFF=${m%,*} t $s c ${m#*,} | tail -n +2; done; }
for p; do echo "== $p"; case $p in
 plain) t plain k 1; t plain c 3839; del plain 20,3073 21,65 22,129 23,543 26,33;;
 masked) MOFF=30 t masked k 1; del masked 30,3791;;
 hidden) MOFF=30 t hidden k 1; del hidden 30,7943 24,257 25,4097 30,8225 27,8193 28,8193 26,33;;
 clients) levels $two; for m in 30,49153 29,16385; do MOFF=${m%,*} t levels c ${m#*,} 2 | tail -n +2; done;;
 flips) t plain e 0; levels $two; MOFF=30 t levels n 4 2; MOFF=30 t sorted n 4;;
 masks) for x in 0 1 2 3 4 5; do MOFF=30 t masked r $x; done;;
 words) for s in masked hidden; do MOFF=30 t $s w 3000; done;;
 rank) for s in "1 236 3,3 3 $T" "1 236 4,3 4 $T" "$two"; do levels $s; set -- $s; echo "clients $1 arities $3"; for m in 0 1 2 3 4 5 6; do t levels y $m $1; done; done;;
 bits) for m in ${BITS:-0 1 2 3 4 5 6 7 8 9}; do t masked z $m; done;;
 hash) levels $two; tail -c +33 d/in2 > d/data; t levels h 0 2 | python3 $here/terminal/hash_vectors.py 24 d/data;;
 finder) HB=8 CH=1 COL=1 AB=0 t small F 10 | tail -1; for c in 2 0; do HB=8 CH=$c t small F 10 | tail -1; done; HB=16 CH=2 t small F 2 | tail -1;;
 get) MOFF=30 JK=4 t hidden G 2; MOFF=25 JK=4 t hidden G 2;;
 nested) SEED=1 MOFF=30 ONLY=6 t hidden N 1 | grep -v digests;;
esac; done
