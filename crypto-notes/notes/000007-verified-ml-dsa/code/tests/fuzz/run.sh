#!/bin/bash
# run.sh WORK: target.c under libFuzzer for FUZZ seconds (600) at each set, from honest calls and the vectors. Then faults are planted in the C at 44, and
# each has to be found within that time from the honest calls alone (alone-: by OpenSSL, with the C in place of the binary). Needs clang with libFuzzer, llvm-cov, OpenSSL (the first of OSSL) and WORK/*.so of ../libs.sh.
H=$(dirname "$(realpath "$0")"); C=$H/../..; export WORK=$(realpath -m "${1:?}"); O=$WORK/fuzz; rm -rf "$O"; mkdir -p $O; T=${FUZZ:-600}; bad=0; unset ALONE
p=${OSSL-$(pkg-config --variable=includedir libcrypto):$(pkg-config --variable=libdir libcrypto)}; p=${p%% *}
grep -m1 'define OPENSSL_VERSION_STR' ${p%:*}/openssl/opensslv.h | cut -d'"' -f2 | sed 's/^/OpenSSL /'
F="-fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all"
build() { clang -g -O2 $F -DSET=$1 -DCT=$(($1 == 44 ? 32 : $1 == 65 ? 48 : 64)) -Dgetrandom=coins_get -I$C/shell -I$C/$1/c \
  -I${p%:*} $H/target.c $2 $3 $H/../coins.c ${p#*:}/libcrypto.so.3 -Wl,-rpath,${p#*:} -o $4; }
run() { (cd "$O" && ./$1 -max_total_time=$T -max_len=16384 -len_control=0 -timeout=300 -seed=1 -print_final_stats=1 -artifact_prefix=$1- $2 > $1.log 2>&1); }
for s in 44 65 87; do sed 's/if (ok == 0 || vin_r == 0)/if (0)/' $C/$s/c/mldsa.c > $O/untested.c; ! cmp -s $O/untested.c $C/$s/c/mldsa.c &&
  gcc -O2 -w -fPIC -shared -Wl,-Bsymbolic -DCT=$((s == 44 ? 32 : s == 65 ? 48 : 64)) -I$O -I$C/$s/c $H/forge.c -o $O/forge-$s.so &&
  build $s $C/$s/c/mldsa.c $C/shell/shell.c $O/fuzz-$s && python3 $H/seeds.py $s $O/corpus-$s vectors || exit 2; done
for s in 44 65 87; do run fuzz-$s corpus-$s & done
for s in 44 65 87; do wait -n || bad=1; done
for s in 44 65 87; do echo "fuzz $s: $(grep -h -e '^Done' -e '^differ' -e 'ERROR' -e 'runtime error' $O/fuzz-$s.log | head -1); $(grep '^calls' $O/fuzz-$s.log)"
  F="-fsanitize=fuzzer -fprofile-instr-generate -fcoverage-mapping" build $s $C/$s/c/mldsa.c $C/shell/shell.c $O/cover &&      # what the inputs kept reach
  LLVM_PROFILE_FILE=$O/cover.raw $O/cover -runs=0 $O/corpus-$s 2> /dev/null && llvm-profdata merge $O/cover.raw -o $O/cover.data &&
  llvm-cov report $O/cover -instr-profile=$O/cover.data $C/$s/c/mldsa.c $C/shell/shell.c | awk '$1 ~ /\.c$/ {sub(".*/", "", $1); print "  " $1 ": " $8 - $9 " of " $8 " lines, " $11 - $12 " of " $11 " branches"}' &&
  llvm-cov show $O/cover -instr-profile=$O/cover.data $C/$s/c/mldsa.c | awk -F'|' '$2 ~ /^ *0$/ {printf "%s%d", n++ ? ", " : "  lines not reached in mldsa.c: ", $1} END {print ""}' || bad=1; done
plant() { sed "$2" $C/44/c/mldsa.c > $O/$1.c; sed "$2" $C/shell/shell.c > $O/$1-shell.c; python3 $H/seeds.py 44 $O/corpus-$1; [[ $1 != alone-* ]] || export ALONE=1
  ! { cmp -s $O/$1.c $C/44/c/mldsa.c && cmp -s $O/$1-shell.c $C/shell/shell.c; } && build 44 $O/$1.c $O/$1-shell.c $O/$1 && $O/$1 $O/corpus-$1/* > /dev/null 2>&1 || { echo "not built, or seen on a first input: $1"; return 1; }
  ! run $1 corpus-$1 && grep -q -e '^differ' -e 'runtime error' -e 'ERROR: AddressSanitizer' $O/$1.log && echo "found: $1, after $(sed -n 's/^stat::number_of_executed_units: *//p' $O/$1.log) inputs ($(grep -ho -m1 -e '^differ.*' -e 'runtime error: [a-z]* [a-z0-9]*' -e 'AddressSanitizer: [a-z-]*' $O/$1.log))" ||
  { echo "not found: $1"; return 1; }; }
n=0; while read -r name edit; do plant $name "$edit" > $O/plant-$name.txt & (( ++n % 3 )) || wait; done <<'END'
z-low-wider s/p_vin(79, /p_vin(78, /
z-high-narrower s/262066, z, 1024/262065, z, 1024/
hint-repeated s/y\[j\] <= y\[j - 1\]/y[j] < y[j - 1]/
hint-padding s/for (uint64_t j = a; j < 80; j++)/for (uint64_t j = a; j < 79; j++)/
hint-at-zero s/if (u \* 190464 < r)/if (u * 190464 <= r)/
length-of-mu /mldsa_quick_mu_body(const/,/^}/s/msg_len != 64/msg_len < 64/
signing-z-wider s/p_out5(79, /p_out5(78, /
alone-signing-z-narrower s/p_out5(79, /p_out5(80, /
alone-hint-padding s/for (uint64_t j = a; j < 80; j++)/for (uint64_t j = a; j < 79; j++)/
context-256 s/ctxlen > 255/ctxlen > 256/
short-copy s/malloc(2 + ctxlen + mlen)/malloc(2 + (ctxlen \& 127) + mlen)/
END
wait; cat $O/plant-*.txt; [ $(cat $O/plant-*.txt | grep -c '^found') = $n ] || bad=1; exit $bad
