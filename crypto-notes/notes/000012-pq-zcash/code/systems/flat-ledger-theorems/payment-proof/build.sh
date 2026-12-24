# build.sh lib|rows|PROGRAM K [flags] [suffix] : writes build/libpayK.so, build/librowsK.so or build/PROGRAMK
# bench compiles the program SOURCE against the prover, into OUTPUT
# flags: -DTEST test hooks, -DGS=4,4,4,4,4,4 short grinding, -DNIN=n inputs, -DSHA2 signer, -DMIDDLE the middle set, -fopenmp; DIR, ARCH: folder of generated sources and target flags; BLAKE2B_CHAIN=1 takes the oracle as the BLAKE2b chain
set -e; cd "$(dirname "$0")"; TK=$PWD/../../../shared/tower-kernels; FO=$TK/../flat-oracles; FB=$([ "${BLAKE2B_CHAIN:-0}" = 0 ] || echo -DBLAKE2B_CHAIN); n=$2$4
bare(){ (export LC_ALL=C; cat $TK/*.h $FO/*.h *.h prover.cpp circuit.cpp) | g++ -fpreprocessed -dD -E -P -w -xc++ -; }      # the sources without comments
bare >/dev/null || exit 1
SRC=$(bare | sha256sum | cut -c1-64) # names the verifier, enters the type id
cd "${DIR:-.}"; bare >/dev/null || exit 1; mkdir -p build; A="${ARCH:--march=native -mprefer-vector-width=512} -DKS=$2 $3 $FB"
BLD=$( (bare; echo $A) | sha256sum | cut -c1-32) # names sources and flags, enters the prover's tape
# The sources read buffers through pointers of several types, so they need -fno-strict-aliasing.
F="-std=c++17 -O2 $A -I$TK -I$FO -fno-strict-aliasing -fno-aggressive-loop-optimizations -w -Wno-psabi -mno-vzeroupper -DBLD=\"$BLD\" -DSRC=\"$SRC\""
case $1 in
lib) g++ $F -fvisibility=hidden -fPIC -shared prover.cpp circuit.cpp -o build/libpay$n.so || exit 1;;
rows) g++ $F -fPIC -shared rowlib.cpp -o build/librows$n.so || exit 1;;
sha_deletions) g++ $F -DFORCE -DTEST $1.cpp prover.cpp -o build/$1$n $(pkg-config --cflags --libs libcrypto) || exit 1;;
sha_propagation|unread_bits|sha_test) g++ $F $1.cpp -o build/$1$n || exit 1;;
bench) g++ $F -I. $SOURCE circuit.cpp -o $OUTPUT || exit 1;;
*) g++ $F $1.cpp circuit.cpp -o build/$1$n || exit 1;;
esac
