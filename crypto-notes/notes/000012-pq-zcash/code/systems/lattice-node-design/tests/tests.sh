#!/bin/bash
# tests.sh [DIR [NAME...]]   builds the tests into DIR (default ../build), runs them and
# writes NAME.out beside this script. Times are left out. mldsa_interop needs OpenSSL 3.5.
S=$(cd "$(dirname "$0")" && pwd)
B=${1:-$S/../build}; shift
bash $S/../build.sh $B none || exit 1; cd "$B" || exit 1; ulimit -s 65536
export FIXED_SEED=1; set -o pipefail; status=0

compile(){ # output source options...
  local out=$1 source=$2; shift 2; rm -f "$out"
  g++ -std=gnu++17 -O3 -march=native -DFASTMUL -w -fno-strict-aliasing -Inode "$@" $source \
    kernels.o mask_kernels.o slot-kem/target/release/libslot_kem.a \
    -lcrypto -lgmpxx -lgmp -lpthread -ldl -o $out || { echo "compiling $out failed" >&2; kill $$; exit 1; }
}
no_times(){ sed -E '/ n +[0-9]+ .* ms/d'; }

signer_builds(){
  for bd in with without; do
    echo "$bd the firmware digest in the mask seed"
    for n in 0 1 2 3 4; do
      options="-DBUILD=$n"; [ $n = 1 ] && options="$options -O2"
      [ $bd = without ] && options="$options -DNOBD"
      compile signer_$n $S/signer_build.cpp $options; rm -f "signatures_$n"; ./signer_$n signatures_$n
    done
    ./signer_0 signatures_0 signatures_1; ./signer_0 signatures_0 signatures_4
  done
}

for t in ${@:-signature_lemmas signature_attacks signer_builds shared_tape mldsa_interop attest file_attacks \
              fuzz_seeds fuzz_deletions refusals_nplus retry_pad deadline_range sync_attacks slim_attacks simulator keccak_attacks steering cap_attack \
              kernel_checks sampler_checks release_counts \
              fold_forgeries final_attacks large_word witness_leak rank_tag \
              shape links pad_leaks second_fold}; do
  case $t in
    signature_lemmas) compile $t $S/$t.cpp; ./$t;;
    signature_attacks|shared_tape|retry_pad|slim_attacks|sync_attacks) compile $t $S/$t.cpp -DREAL; ./$t;;
    signer_builds) signer_builds;;
    cap_attack) compile $t $S/$t.cpp -DREAL; ./$t; ./$t 1;;
    fold_forgeries|final_attacks|large_word|witness_leak) compile $t $S/$t.cpp -DREAL -DHOOKS -I$S; ./$t;;
    rank_tag) compile $t $S/$t.cpp -DREAL -DHOOKS -DSTAMPRULE -I$S; ./$t;;
    simulator) compile $t $S/$t.cpp -DREAL; ./$t 500 100;;
    shape) compile $t $S/$t.cpp -DREAL -DHOOKS; ./$t;;
    links) compile $t $S/$t.cpp -DREAL -DHOOKS; ./$t 400;;
    pad_leaks|second_fold) compile $t $S/$t.cpp -DREAL -DHOOKS -I$S; ./$t;;
    mldsa_interop|keccak_attacks) compile $t $S/$t.cpp -DREAL -DSTOCK -DSJN=0 -DNXL=18; ./$t;;
    attest) compile $t $S/$t.cpp -DREAL -DLGE=12 -DGAP=128 -DXG_=64; ./$t 1;;
    deadline_range) for range in 13 11; do
        compile $t $S/$t.cpp -DREAL -DLGE=12 -DGAP=128 -DXG_=64 -DLGD=$range; ./$t; done;;
    file_attacks) compile $t $S/$t.cpp -DREAL; compile ${t}_mock $S/$t.cpp
      echo "with real proofs"; ./$t; echo "with ideal objects, whose tree an attacker can forge"; ./${t}_mock;;
    steering) compile ${t}_nopad $S/$t.cpp -DREAL -DNOCAP -DNOPAD; compile $t $S/$t.cpp -DREAL
      ./${t}_nopad; ./$t;;
    fuzz_seeds) compile $t node/fuzz.cpp -DLGE=5 -DGAP=8 -DXG_=4 -DMOCKNAME
      for seed in $(seq 16); do LOGGED=1 ./$t w 160 $seed > seed_$seed & done; wait
      for seed in $(seq 16); do echo "seed $seed"; cat seed_$seed; done
      cat seed_* | awk '/builds/ {gsub(";", ""); r = 100 * ($19 + $22) / $4; if (!n++ || r < lo) lo = r
        if (r > hi) hi = r} END {printf "double payments: %.1f%% to %.1f%% of builds\n", lo, hi}';;
    fuzz_deletions) compile $t node/fuzz.cpp -DLGE=5 -DGAP=8 -DXG_=4 -DMOCKNAME
      seq 0 32 | xargs -P 8 -I{} sh -c "echo rule {}: \$(./$t m 4000 1 {} | grep -c VIOLATION) violations" | sort -k2n |
        awk '{print; n += $3 > 0} END {print n " of " NR " deletions noticed in 4,000 sessions"}';;
    kernel_checks) compile $t $S/$t.cpp; ./$t && { echo "without IFMA"
        g++ -std=gnu++17 -O2 -march=native -mno-avx512ifma -DFASTMUL -w -fno-strict-aliasing -Inode $S/$t.cpp \
          node/kernels.cpp node/mask_kernels.cpp -lcrypto -lgmpxx -lgmp -o ${t}_noifma && ./${t}_noifma | tail -1; } &&
      python3 $S/planted_faults.py $t;;
    sampler_checks) compile $t $S/$t.cpp -DREAL; ./$t && python3 $S/planted_faults.py $t;;
    release_counts) compile $t $S/$t.cpp -DREAL -Wl,--wrap=EVP_EncryptUpdate
      compile ${t}_nocap $S/$t.cpp -DREAL -DNOCAP -Wl,--wrap=EVP_EncryptUpdate
      ./${t}_nocap 400 > nocap_counts & echo "with the challenge cap"; ./$t 400 && wait $! &&
        { echo "without the cap"; cat nocap_counts; };;
    refusals_nplus) compile $t node/refusals.cpp -DREAL -DGAPS -DVALTREE -DCD=16 -DCHUNK=1024
      MODEC=1 ./$t 160 1 1000;;
  esac | no_times > $S/$t.out || { echo "$t failed" >&2; status=1; }
done
exit $status
