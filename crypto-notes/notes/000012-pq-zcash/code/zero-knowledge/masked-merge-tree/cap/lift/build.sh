# build.sh OUT [base]: the group proof's libraries at K = 256 into OUT/lib, with the lift or without. The approval proof's are the chain's
H=$(cd "$(dirname "$0")"; pwd); CH=$H/../../../../systems/logged-design/chain; SH=$H/../../../../shared; O=$1; python3 $H/patch.py $O $2 || exit 1; mkdir -p $O/lib $O/leaf
[ -f $CH/build/lib/libaq_M_256.so ] || KS=256 bash $CH/build.sh; cp $CH/build/lib/{libap,libaq_M_256}.so $O/lib; . $CH/payment/config.sh M; G="g++ $F -DBLD=\"0123456789abcdef0123456789abcdef\" -DKS=256 -shared"
cp $SH/tower-kernels/*.h $O/payment/* $O/node/leaf_lib.* $O/leaf; (cd "$O/leaf" || exit; python3 $O/node/specialise.py) || exit 1
$G -Wl,-Bsymbolic -DTEST -I$CH -I$O/payment -I$SH/tower-kernels $O/payment/circuit.cpp $O/payment/wires.cpp -o $O/lib/libpaytest_M_256.so &
$G -I$CH -I$O/leaf $O/leaf/circuit.cpp $O/leaf/leaf_lib.cpp -o $O/lib/liblf_M_256.so & $G -I$CH -I$O/leaf $O/leaf/circuit.cpp $H/../leaf_tables.cpp -o $O/lib/leaf.so &
g++ -std=c++17 -O2 -march=native -mprefer-vector-width=512 -mno-vzeroupper -fno-aggressive-loop-optimizations -fno-strict-aliasing -w -shared -fPIC -fvisibility=hidden -I$CH -I$O/node/engine -I$SH/tower-kernels/node $O/node/library.cpp -o $O/lib/libnd_M_256.so -pthread -ldl & wait
mkdir $O/lib/merge; mv "$O/lib/libnd_M_256.so" "$O/lib/merge"; cp $O/lib/lib{aq,lf}_M_256.so $O/lib/merge   # the one-slot node's library has copies of its own
