#!/bin/bash
# payment.sh [x86 | measure]: the recursive design's wallet proofs and verifier, built for AArch64 and run there or under QEMU. Writes payment.out.
# x86, on x86-64: writes payment-x86.out, the digests to compare with. measure, on AArch64: times the native build into measured/.
cd "$(dirname "$0")"; W=${W:-bin/payment-data}; mkdir -p $W bin measured; ulimit -s 65536
arm="-C target-cpu=cortex-a55 -C target-feature=+aes,+crt-static -C relocation-model=static -C linker=aarch64-linux-gnu-gcc"
build() { # name, target, features
  [ $2 = aarch64 ] && flags=$arm || flags="-C target-cpu=native"
  RUSTFLAGS=$flags cargo build -q --release --manifest-path payment/Cargo.toml --target $2-unknown-linux-gnu --features "$3" --target-dir bin/rust-$1 2> /dev/null &&
    cp bin/rust-$1/$2-unknown-linux-gnu/release/payment bin/$1 || exit 1
}
build payment $(uname -m) threads
export OMP_STACKSIZE=16M OMP_NUM_THREADS=1
for v in seeded:$W johnson:$W/104 cube-root:$W/128; do # the variants of 81, 104 and 128 kB
  [ -f ${v#*:}/registry ] && continue
  RUSTFLAGS="-C target-cpu=native" sh ../../shared/recursive-proof/circuits.sh ${v%:*} ${v#*:} > /dev/null 2>&1 || exit 1
  bin/payment store ${v#*:}
done
for v in 104 128; do bin/payment record $W/$v $W/$v/new 0 2 1; bin/payment record $W/$v $W/$v/ten 1027 2 1; done
# name, age in epochs, inputs, signers
for c in new:0:2:1 year:103:2:1 five:514:2:1 ten:1027:2:1 twenty:2054:2:1 most:4095:2:1 eight:0:8:1 two-signers:0:2:2 forty:0:40:1; do
  IFS=: read name age inputs signers <<< "$c"; bin/payment record $W $W/$name $age $inputs $signers
done
bin/payment evidence $W $W/evidence
run() { # name, threads, arguments
  case $mode in
    x86) [ $2 = 8 ] || echo "$1 $(bin/payment "${@:3}" | grep digests | xargs)";;
    measure) OMP_NUM_THREADS=$2 THREADS=$2 bin/small_pages /usr/bin/time -f "peak %M" bin/payment "${@:3}" > measured/$1.txt 2>&1;;
    digests) [ $2 = 8 ] || echo "$1 $(grep digests $W/$1.log | xargs)";;
    *) while [ $(jobs -r | wc -l) -ge ${JOBS:-2} ]; do wait -n; done
       [ $2 = 8 ] || $on bin/${built:-arm} "${@:3}" > $W/$1.log 2>&1 &;;
  esac
}
all() {
  run new 1 prove $W $W/new
  for name in ten eight two-signers; do run $name 1 prove $W $W/$name; done
  for name in new year five ten twenty most; do
    run history-$name 1 history $W $W/$name
    run history-$name-all 8 history $W $W/$name
  done
  for v in 104 128; do run new-$v 1 prove $W/$v $W/$v/new; done
  for name in new ten; do # the variant of 104 kB has the history proof of 81 kB
    run history-$name-128 1 history $W/128 $W/128/$name
    run history-$name-128-all 8 history $W/128 $W/128/$name
  done
  run new-all 8 prove $W $W/new
  run sign 1 sign $W
  run check 1 check $W $W/evidence 3
}
mode=$1
if [ "$mode" = x86 ]; then all > payment-x86.out; exit; fi
if [ "$mode" = measure ]; then gcc -O2 small_pages.c -o bin/small_pages && all; exit; fi
[ $(uname -m) = aarch64 ] && on= || on="qemu-aarch64 -s 64M -cpu cortex-a76"
build arm aarch64 threads; build no-clmul aarch64 "threads no-clmul"
built=no-clmul run no-clmul 1 prove $W $W/new; all; wait
mode=digests; same() { cmp -s $1 $2 && echo yes || echo NO; }
{ echo "Digests of all proofs, signatures and evidence equal those of x86-64 (payment-x86.out): $(same <(all) payment-x86.out)"
  echo "The same for new notes without 64-bit carry-less products: $(same <(run no-clmul 1 | cut -d' ' -f2-) <(head -1 payment-x86.out | cut -d' ' -f2-))"
  echo "Stored circuits that a wallet reads: $(cd "$W" || exit; cat registry [mpw].5 [mpw].11 | wc -c | awk '{ printf "%.0f", $1 / 1e6 }') MB"
  echo "Forty inputs: $(bin/payment count $W $W/forty)"
  echo "Mergeable and block evidence:"; grep "one byte" $W/check.log
} > payment.out
