# mutants_close.sh : text mutants of close.cpp against the sections caps and windows and era_close.py
export LC_ALL=C; set -o pipefail
cd "$(dirname "$0")"; d=$PWD/build/mc; mkdir -p $d; g++ -O2 -march=native -fno-strict-aliasing -w -shared -fPIC -I. close.cpp -o $d/l.so || exit 1; while read -r m; do sed "s#$m#" close.cpp > $d/close.cpp; cmp -s close.cpp $d/close.cpp && { echo "close.cpp: no match for $m" >&2; exit 1; }; g++ -O2 -march=native -fno-strict-aliasing -w -shared -fPIC -I. $d/close.cpp -o $d/l.so || { echo "close.cpp: no build for $m" >&2; exit 1; }; (export CLOSE=$d/l.so; BR=0:Q:64 SEC="caps windows" timeout 200 python3 suite.py | grep -q "'FAIL': 0" && timeout 400 python3 era_close.py) >/dev/null 2>&1 </dev/null && echo LIVE "$m" || echo kill; done <<'E' | sort | uniq -c
return \*w<\*b.w#return 0
i=3;i;i--#i=2;i;i--
256+j)return#256+j+999)return
>=(j-i&m)#>(j-i\&m)
u.x\[i\]=0;#
u.n--;#
if(\*p)return;#
TN|d+1,l); x=#TN|d,l); x=
l\[m\]=e\[d\];#
\*b=b\[3<<CH\];#
k>3<<CH#k>=3<<CH
zi-2,w#zi,w
zi-1,(u8#zi,(u8
j->q&&j->zi&1#0
255,96#255,64
(j->k-1)/3+1#j->k/3+1
if(m&1)j->up#if(m>0)j->up
<=y)<<b#<y)<<b
memset(j->c,0,sizeof j->c);#
t<<15|i#t<<14|i
&j->n,8#\&j->f,8
d<FL;d++,j>>=1#d<FL-1;d++,j>>=1
std::sort(j->t.begin(),j->t.end()); for(N#for(N
if(o)ns_add(s,o->a,o->n);#
E
