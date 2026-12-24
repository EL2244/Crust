# build.sh : the drivers, into build/. It needs Lean (the version of ../../../lean), g++, and the chain built with its proof libraries.
cd "$(dirname "$0")"; H=$PWD; C=$H/../logged-design/chain; SH=$H/../../shared; mkdir -p build
. $C/payment/config.sh Q
ID="$(set -o pipefail; cd "$C" || exit; export LC_ALL=C; cat $SH/{group-proof,tower-kernels}/*.h payment/*.h payment/{circuit,prover,wires}.cpp | g++ -fpreprocessed -dD -E -P -w -xc++ - | sha256sum | cut -c1-32)" || exit 1
for k in ${KS:-64}; do [ build/tape_$k -nt tape.cpp ] || for t in "" test; do g++ $F -DBLD=\"$ID\" -DKS=$k ${t:+-DTEST} $I $C/payment/circuit.cpp tape.cpp -o build/tape${t}_$k & P="$P $!"; done; done
U=systems/validator-further-theorems
lean_() { python3 $SH/lean-native/build.py $1 $2 build/$3 --clmul || exit 1; }
for p in ${@:-Prover Signature Builder Closer Grab}; do [ -f $p.lean ] && lean_ $U $p.lean $p; done
for p in ${@:-Node ExtendedTables}; do [ -f later-records/$p.lean ] && lean_ $U/later-records later-records/$p.lean $p; done
for j in $P; do wait $j || exit 1; done
wait
