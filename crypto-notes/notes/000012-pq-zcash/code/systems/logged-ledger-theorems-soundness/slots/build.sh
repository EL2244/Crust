# build.sh [NAME SED] : the chain's libraries with probe.cpp in place of the merge library, into build/NAME. SED plants a fault in the slot types
H=$(cd "$(dirname "$0")"; pwd); C=$H/../../logged-design/chain; D=$H/build/${1:-true}; rm -rf "$D"; mkdir -p $D/src; cp -r $C/node/* $C/blake_calls.h $D/src; cp $C/build/lib/*.so $D || exit 1
edits() { s=$1; shift; for e; do sed -e "$e" $s | cmp -s - $s && { printf '%s: no match for %s\n' $s "$e" >&2; exit 1; }; set -- "$@" -e "$e"; shift; done; sed "$@" $s || exit 1; }   # sed, and each edit must take
edits $C/blake_calls.h "s|../../../shared|$C/../../../shared|" > $D/src/blake_calls.h
# Check of a merge proof records the two sides' difference in each of its tests
edits $C/node/engine/check.h '1a #include <vector>\nextern std::vector<std::pair<int,K>> DEFECTS;' 's|^#define NE(x,y,m) |&DEFECTS.push_back({m,kx(x,y)}); |' 's|K d=hs(&lp); |&DEFECTS.push_back({384,d}); |' > $D/src/engine/check.h
sed -i -e '2{h;d};3{H;d};4{p;x}' $D/src/engine/check.h
[ "$2" ] && { A="$D/src/*.h $D/src/engine/*.h"; b=$(cat $A | cksum); sed -i "$2" $A; [ "$(cat $A | cksum)" != "$b" ] || { echo "$1: the fault was not planted" >&2; exit 1; }; }
g++ -std=c++17 -O2 -march=native -mprefer-vector-width=512 -mno-vzeroupper -fno-aggressive-loop-optimizations -fno-strict-aliasing -w -shared -fPIC -fvisibility=hidden \
  -I$D/src -I$D/src/engine -I$C/../../../shared/tower-kernels/node $H/probe.cpp -o $D/probe.so -pthread -ldl || exit 1
for k in 128 256 512; do cp $D/probe.so $D/libnd_M_$k.so; done
. $C/payment/config.sh M; for k in 128 256 512; do [ -e $H/build/tables$k ] || g++ $F -DTEST -DBLD=SRC -DKS=$k $I $C/payment/circuit.cpp $H/tables.cpp -o $H/build/tables$k & done; wait; for k in 128 256 512; do [ -e $H/build/tables$k ] || exit 1; done
