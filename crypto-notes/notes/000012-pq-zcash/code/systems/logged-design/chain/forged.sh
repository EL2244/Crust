# forged.sh : forged blocks and lying provers, on real proofs (after build.sh)
cd "$(dirname "$0")" || exit 1; H=$PWD; ulimit -s 262144; export THR=${THR:-2}; D=$H/build/forged; rm -rf "$D"; mkdir -p "$D/lib" "$D/src" && cp -p build/lib/lib* "$D/lib" || exit 1
g++ -std=c++17 -O2 -march=native -mprefer-vector-width=512 -mno-vzeroupper -fno-aggressive-loop-optimizations -fno-strict-aliasing -w -shared -fPIC -fvisibility=hidden \
  -I. -Inode/engine -I../../../shared/tower-kernels/node node/lying.cpp -o "$D/lib/libnd_M_64.so" -pthread -ldl || exit 1
cp payment/wires.cpp payment/lying.cpp "$D/src" || exit 1; echo 'extern "C" __attribute__((visibility("default"))) int test_mask(const u8*hd,u8*tab,const u8*stub,const u8*w){ini(); memcpy(tab,hd,HDS); pay_wire(B_,(u8*)w,pay_wflag(tab)+1); return pay_check(tab,stub,B_);}' >> "$D/src/wires.cpp"
edits() { s=$1; shift; for e; do sed -e "$e" "$s" | cmp -s - "$s" && { printf '%s: no match for %s\n' "$s" "$e" >&2; exit 1; }; set -- "$@" -e "$e"; shift; done; sed "$@" "$s" || exit 1; }   # sed, and each edit must take
edits payment/prover.cpp 's/bad|=stepn\?(&RE,\([0-6]\),B[^;]*;/lie(\1,B); & after(\1,stub);/g' 's/^static int tie1(const Stm\*,const u8\*);/#include "lying.cpp"\n&/' > "$D/src/prover.cpp"
for p in Q M; do . payment/config.sh $p; g++ $F -DBLD=SRC -DKS=64 -shared -Wl,-Bsymbolic -DTEST $I payment/circuit.cpp "$D/src/wires.cpp" -o "$D/lib/libpaytest_${p}_64.so" || exit 1; done
mkdir "$D/ap" && cp approval/*.* node/approval_lib.* "$D/ap" && cat "$D/ap/approval.h" "$D/ap/approval_lib.cpp" > "$D/both" || exit 1; mapfile -t E < <(grep -v '^#' approval/lying.sed); edits "$D/both" "${E[@]}" > /dev/null
sed -i -f approval/lying.sed "$D/ap/approval.h" "$D/ap/approval_lib.cpp" || exit 1; G="g++ -std=c++17 -O3 -march=native -fno-strict-aliasing -w -shared -fPIC -fvisibility=hidden"
$G "$D/ap/library.cpp" -o "$D/lib/libap.so" && $G -I. "$D/ap/approval_lib.cpp" -o "$D/lib/libaq_M_64.so" || exit 1
for b in 0:M:64,44:M:64 0:Q:64,44:M:64; do echo "branches $b"; BR=$b python3 forged_blocks.py || exit 1; done
for p in M Q; do BR=0:$p:64 LD=$D/lib python3 lying_provers.py || exit 1; done
for i in 0 1; do python3 -c "
import os; os.environ.update(REAL='lans', BR='0:M:64'); import config, seal_files; b = config.NET['BR'][0]; d = seal_files.files(b)[1]; d[$i] = '1' * 64; b.update(f0=d[0], n0=d[1])
import ledger; ledger.lib(1).sites([])" 2>&1 | tail -n 1 | cut -d, -f1 | sed 's/^/a branch record with another digest: /'; done
