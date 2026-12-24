# test.sh : sizes, call counts, flips and false witnesses in C++; the Python Check on honest and false vectors; the library; the rank test of hiding (coins fixed, one pad family fixed; controls must fall short); the key from two proofs on one tape
edits() { s=$1; shift; for e; do sed -e "$e" "$s" | cmp -s - "$s" && { printf '%s: no match for %s\n' "$s" "$e" >&2; exit 1; }; set -- "$@" -e "$e"; shift; done; sed "$@" "$s" || exit 1; }   # sed, and each edit must take
set -e; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$H/../build/ap/d"; cd "$H/../build/ap"; G="g++ -O3 -march=native -fno-strict-aliasing -w"; cp "$H"/*.h "$H/test.cpp" d/; edits "$H/approval.h" 's/int n){chain(rc,rd/int n){DM[rd].assign((u8*)m,(u8*)m+n);chain(rc,rd/' 's/^enum{OFF=32};/static Bytes DM[4];&/' > d/approval.h
$G -o t "$H/test.cpp" & j=$!; $G -DDUMP -o d/t d/test.cpp; wait $j; $G -shared -fPIC -fvisibility=hidden "$H/library.cpp" -o libap.so; P="3 7 2112 64 4 37 5 26 4"
./t $P 20 1; for i in 1 0 2 3; do ./t $P 1 1 1 $i; done > vec.jsonl; for b in 1 2 3 4; do d/t $P 1 1 1 1 $b; done > d/n.jsonl; python3 "$H/check.py" d/n.jsonl; python3 "$H/check.py" vec.jsonl 10; python3 "$H/test_library.py" vec.jsonl
python3 - "$H" <<'E' || exit 1
import sys; a=open(sys.argv[1]+'/approval.h').read()
for x,y in(('static bool gfin(const PQ&P,Rec&c,int i,GO&g){','static int FAM,CTL,CS;static bool gfin(const PQ&P,Rec&c,int i,GO&g_){u8 z[2]={(u8)i,(u8)CS};GO g("fix",z,2);'),('p.w[0]=p.r;','if(CTL==1)p.r.b=0;if(CTL==2&&s)p.r=fr(o[0].r,16);p.w[0]=p.r;'),('\n F(r,8){u16 z=0;','for(int q=FAM?2:0;q<(FAM?18:2);q++)F(i,np)ce(P.pc+q*np+i)=77*q+i;if(CTL==3)F(i,d+1)c[i*nr+P.rq]=0;\n F(r,8){u16 z=0;')):assert x in a,x;a=a.replace(x,y)
open('approval_fixed_coins.h','w').write(a)
E
$G -I. -I"$H" -o rank "$H/rank.cpp"; for a in "0 0 1" "1 0 2" "1 1 1" "1 2 1" "1 3 1"; do ./rank 5 4 $a; done
edits "$H/approval.h" 's/^enum{OFF=32};/static int FAULT;&/' 's/Rec rc;stm(in.m,in.g,rc);/&rc.x[0]^=FAULT;/' > approval_faulted.h; $G -I. -I"$H" -o reuse "$H/reuse.cpp"; ./reuse 1000
