# Sourced by tower.sh, leaf.sh, flat.sh and verifiers.sh. Their argument is the mode. x86, on x86-64: write the digests to compare with.
# measure, on AArch64: time the programs into measured/. Otherwise the AArch64 builds run, under QEMU on other machines, JOBS at a time.
cd "$(dirname "$0")"; here=$PWD; C=$(cd ../..; pwd); mode=$1; name=$(basename $0 .sh); W=$(realpath -m ${W:-bin/$name-data}); mkdir -p $W bin measured; ulimit -s 65536
ARM="-mcpu=cortex-a55+crypto -ffixed-x18 -fsigned-char -I$C/shared/neon" CLANG="clang --target=aarch64-linux-gnu"
RUST="-C target-cpu=cortex-a55 -C target-feature=+aes,+crt-static -C relocation-model=static -C linker=aarch64-linux-gnu-gcc"
rust() { # crate, name, features
  if [ "$mode" = x86 ]; then t=x86_64 f="-C target-cpu=native"; else t=aarch64 f=$RUST; fi
  RUSTFLAGS=$f cargo build -q --release --manifest-path $1/Cargo.toml --target $t-unknown-linux-gnu --features "$3" --target-dir bin/rust-$2 2> /dev/null &&
    cp bin/rust-$2/$t-unknown-linux-gnu/release/$1 $W/$2
}
gcc -O2 small_pages.c -o bin/small_pages; [ $(uname -m) = aarch64 ] && arm= || arm="qemu-aarch64 -s 64M -cpu cortex-a76"
run() { # name, program and arguments
  case $step in
    x86) echo "$1 $("${@:2}" | head -1)";;
    measure) $here/bin/small_pages "${@:2}" > $here/measured/$name-$1.txt;;
    arm) while [ $(jobs -r | wc -l) -ge ${JOBS:-1} ]; do wait -n; done
      $arm "${@:2}" > $W/$1.log 2>&1 &;;
    digests) echo "$1 $(head -1 $W/$1.log)";; # the first line of a run holds its digest
  esac
}
finish() { # calls the script's function all
  if [ "$mode" = x86 ]; then step=x86; all > $here/$name-x86.out; exit; fi
  if [ "$mode" = measure ]; then step=measure; all; exit; fi
  step=arm; all; wait; step=digests; all > $W/digests
  [ ! -f $here/$name-x86.out ] || echo "Digests equal those of x86-64 ($name-x86.out): $(cmp -s $W/digests $here/$name-x86.out && echo yes || echo NO)" > $here/$name.out
}
