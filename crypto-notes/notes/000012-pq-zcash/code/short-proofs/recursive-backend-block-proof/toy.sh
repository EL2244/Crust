#!/bin/bash
# toy.sh [part..] : tests on a four-call toy program with uncertified shapes (build terminal-toy, terminal-toy-hooks and compile-batch-hooks first)
# parts: plain, hidden, staggered, seeds, framed, twelve, twelve-framed, twelve-sponges, levels (prove, check, cheats), controls, round-controls, level-controls (cheats with and without the check that stops them), rank-levels (rank over GF(2^128) of the masked two-level view at fixed coins), rank (over GF(2), one level; slow)
cd "$(dirname "$0")" || exit 1; ulimit -s 65536; mkdir -p d; export SECRET=d/secret SEED=0 MORE=1 OMP_STACKSIZE=64M OMP_NUM_THREADS=1
bin/compile-batch-hooks - d/toy > /dev/null || exit 1
python3 -c "
import hashlib
for f,n in ('secret',32),('in',288): open('d/'+f,'wb').write(hashlib.shake_128(f.encode()).digest(n)); open('d/'+f+'.lst','wb').write(hashlib.shake_128(f.encode()).digest(32))"
G="lam=100 V=9 R=24 nb=4 ai=8,8,8 ab=4 deg=64"; C="s=120 D=6 eta=2 t0=20 sig0=2 lw0=9 thrgam=0 thrpin=0 iid=1 gx=1"
K="layer $C mp=1 L=20 k2=5 q=2 thrq=9223372036854775808 nodes=6"; N="$K k=90 a=120 t=66 m0=2 dep=3x9 ra=11,11"
H="layer $C mp=1 L=20 k=180 k2=6 q=3 a=270 t=102 m0=3 thrq=9223372036854775808 dep=4x4 nodes=12 ua=3,3 up=3 sch=1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2 fa=2 ra=2 pa=5/2 tail=2"
F="layer $C sch=4,8,4,8 L=21 k=180 k2=6 q=4 a=270 t=101 m0=7,6,1 thrq=9223372036854775 dep=13x2 ua=2 up=1"
printf '%s\n' "$G nw=128" "$N" "$F" > d/plain
printf '%s\n' "$G nw=128" "$N" "$H ht=1" "$F" > d/hidden
S="sp=1 sig0=7 l0=9 l2=9"; printf '%s\n' "$G nw=128" "$N ns=1 dz=6" "$H $S ht=1 ns=1 dz=5 m31=2" "$F $S s=116 gst=1 jb=4 gw=12 gv=3" > d/staggered
printf '%s\n' "$G nw=128" "$N vg=4" "$H vg=4" "$F" > d/seeds
printf '%s\n' "$G nw=128" "$N fr=1 dz=4" "$H fr=1" "$F s=128" > d/framed
twelve() { sed 's/R=24/R=12/; s/sch=4,8,4,8/sch=2,4,2,4/; s/sch=1,2,1,2,1,2,1,2,/sch=/' d/$1 > d/$2; }; twelve staggered twelve; twelve framed twelve-framed
sed "2s/dz=4/ns=1 dz=12/; 3s/$/ $S ns=1 dz=12 ua=1 up=1/; 4s/$/ $S s=116 gst=1 jb=0 gw=12 gv=3 ua=1 maxpath=11400/" d/twelve-framed > d/twelve-sponges
printf '%s\n' "$G nw=196" "$N zk=1 jsid=0 jc=16 js=3 jq=3 jnp=2 jd=1 jD=64 ja0=900 jk=93 jw=15 jnodes=12 jgx=1 ja=3,3 jra=12,11 jdep=4x2 thrjp=0 thrjf=0 thrjq=9223372036854775808" "$F" > d/levels
printf '%s\n' "$G nw=196" "$K zk=1 k=63 a=90 t=42 m0=1 dep=3x5 fa=2 ra=2,2,2,2,2,2,2 pa=2 tail=1" "$F" > d/masked
sed s/nodes=6/nodes=10/ d/plain > d/units # four spare calls in the last layer
effective() { awk '/^honest/ || !/accepted 0 of 0 false/'; } # omit cheats that took effect in no run on this toy
B=bin/terminal-toy; A="d/img d/toy.ops d/in d/in.lst"; img() { pin=$($B m d/img 1 1 1 d/toy d/$1) || { echo "$pin" >&2; exit 1; }; pin=${pin:0:64}; }
for p in ${@:-plain hidden staggered seeds framed twelve twelve-framed twelve-sponges controls round-controls levels level-controls rank-levels rank}; do echo "== $p"; case $p in
 plain|hidden|staggered|seeds|framed|twelve*|levels) img $p; $B p d/img d/toy.ops d/proof d/in d/in.lst > /dev/null || exit 1; $B v d/img $pin d/in.lst d/proof.0 | cut -d' ' -f1-3; $B n $A 4 | tail -n +2 | effective;;
 controls) for s in twelve twelve-sponges; do img $s; $B-hooks u $A 8 | tail -n +2 | grep -v 'of 0$' | if [ $s = twelve ]; then cat; else grep -v 'TDEL 9'; fi; done;;
 round-controls) for s in seeds:'seed|chain' units:junction staggered:row; do img ${s%:*}; KER=12 $B-hooks k $A 4 | tail -n +2 | grep -E ${s#*:}; done;;
 level-controls) img levels; for j in 1:query 2:probe 3:"query and probe"; do echo "${j#*:} claims deleted"; JN=1 JDEL=${j%:*} $B n $A 4 | grep -v honest | grep 'accepted [1-9]'; done;;
 rank-levels) img levels; for m in 0 1 2 3 4; do $B y $A $m | tail -1; done;;
 rank) img masked; for m in 0 4; do rm -f "d/rank.$m"; while [ $(stat -c %s d/rank.$m 2>/dev/null || echo 0) -lt 10500000 ]; do $B z $A $m > /dev/null || exit 1; done; RANK=1 $B z $A $m | tail -2 | sed 's/ [0-9]* samples,//'; done;;
 *) echo "no part $p" >&2; exit 1;;
esac; done
