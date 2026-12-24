# finder.sh : rewinds one honest wallet proof and decodes its table; writes finder.out. J = processes
cd "$(dirname "$0")" || exit 1; H=$PWD; C=$H/../logged-design/chain; R=$H/build/rewind; rm -rf "$R"; mkdir -p "$R/lib" "$R/inc" || exit 1; [ -f "$C/build/lib/libseal.so" ] || bash "$C/build.sh" || exit 1
[ -x build/decode ] || python3 ../../shared/lean-native/build.py systems/validator-further-theorems Decode.lean build/decode --clmul || exit 1
# last calls of round queries get the number of the rerun as a salt, except block 0 of the first round, whose ground bits and nonce stay
cp ../../shared/group-proof/*.h "$R/inc" && cp "$C"/build/lib/*.so "$R/lib" || exit 1
sed -i 's|^#define B2(T,N)|__attribute__((weak,visibility("default"))) u64 RERUN;\n&|; s|i==6?~0ULL:0)); |&{T x_=(w[0]\&0x2ff)^0x204,y_=w[0]>>32\|(w[15]>>56^1); v[7]^=(z_-(x_-1>>63))\&(z_-(z_-y_>>63))\&RERUN;} |' "$R/inc/blake2b.h"; [ "$(grep -c RERUN "$R/inc/blake2b.h")" = 2 ] || { echo "blake2b.h did not take its two edits" >&2; exit 1; }
(cd "$C" && . payment/config.sh Q && g++ $F '-DBLD="00000000000000000000000000000000"' -DKS=64 -shared -Wl,-Bsymbolic -DTEST ${I/$SH\/group-proof/$R/inc} payment/circuit.cpp payment/wires.cpp -o "$R/lib/libpaytest_Q_64.so") || exit 1
BR=0:Q:64 REAL=lans python3 -c "import sys; sys.path.insert(0, sys.argv[1]); from ledger import *; P = lib(1); P.sites([]); b = open(P.files + '/tabs', 'rb').read(); open(sys.argv[2], 'wb').write(b[72:72 + num(b[64:72])])" "$C" "$R/table" || exit 1
{ LD=$R/lib THR=${J:-4} python3 rewind.py "$R" && build/decode "$R/table" "$R"; } > finder.out
