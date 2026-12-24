#!/bin/sh
# faults.sh OUT: plants one fault at a time in a copy of the headers; the test named beside it has to fail.
out=$1 missed=0
while read -r test file change; do
  run=
  rm -rf "${out:?}/fault" && mkdir -p $out/fault && cp *.h $out/fault && sed -i "$change" $out/fault/$file
  ! cmp -s $file $out/fault/$file || { echo "no change: $change"; exit 1; }
  case $test in
    test) program=test-fault arguments="vectors.txt $out/cases.txt";;
    lanes) grep -s -q -w avx2 /proc/cpuinfo || { echo "skipped, needs AVX2: $change"; continue; }
      rm -f "$out/test-avx2"; program=test-avx2 arguments="vectors.txt $out/cases.txt";;
    taint) command -v valgrind > /dev/null || { echo "skipped, needs valgrind: $change"; continue; }
      make -s OUT=$out taint || { echo "taint fails without a fault"; exit 1; }
      program=secrets-fault arguments="taint 0" run="valgrind -q";;
    *) program=secrets-fault arguments=$test;;
  esac
  make -s FROM=$out/fault OUT=$out $out/$program 2> /dev/null || { echo "does not build: $change"; exit 1; }
  if $run $out/$program $arguments > /dev/null 2>&1; then echo "MISSED $change"; missed=1; else echo "caught by $test: $change"; fi
done <<'END'
test order.h s/0xae79787c40d06994/0xae79787c40d06995/
test order.h s/994, 5}/994, 4}/
test order.h /order_fold(o, x, o->middle)/d
test order.h s/{521, 9, 5, 13,/{521, 9, 5, 12,/
test order.h s/take = -(less\[at\] >> shift)/take = 0/
test order.h s/less, at + 1, &one/less, at, \&one/
test order.h s/product\[i + n\] = (uint64_t)t/product[i + n] = 0/
test schnorr.h s/(any - 1) >> 63/any >> 63/
test schnorr.h s/&h, 1, ctx, ctx_len/\&h, 1, ctx, 0/
test schnorr.h /absorb(&h, pk, /d
test schnorr.h /absorb(&h, rnd, 32)/d
test schnorr.h s/shake256_squeeze(&h, t, 16 \* m)/memset(t, 1, 16 * m)/
test schnorr.h s/claims, t, m)/claims, t, m - 1)/
test schnorr.h /schnorr_keep(sig, /d
lanes schnorr.h s/memcpy(in\[j\] + n, pair + L + 1,/memcpy(in[j] + n, pair,/
lanes schnorr.h s/same < LANES || //
stack schnorr.h s/below\[4032\]/below[512]/
trace schnorr.h s/any |= k\[i\]/if (k[i] \& 1) any |= (uint64_t)memcmp(k, s, 2) | 1/
trace order.h s/~take);/& if (word \& 1) __sync_synchronize();/
taint order.h s/uint64_t word = /if (take) __sync_synchronize(); &/
taint order.h s/less\[i\] & take/less[i + (take \& 1)] \& take/
END
rm -f "$out/test-avx2"
exit $missed
