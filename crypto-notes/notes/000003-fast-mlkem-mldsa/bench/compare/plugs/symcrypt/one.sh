#!/bin/bash
# one.sh SRC NAME ARCH COMPILER "FLAGS" [RUSTCPU]: the static libraries, self-tests off. FLAGS come last on each command line.
# RUSTCPU (a target-cpu, or -) turns on the Rust ML-KEM and SHA-3, built by the cargo on PATH from crates.io.
set -e; S=$1 NAME=$2 A=$3 C=$4 FL=$5 R=$6; want $NAME $A || exit 0; H=$(dirname $(realpath $0)); D=$(mktemp -d); mkdir $D/bin
case "$FL" in *flto*) FL="$FL -B$CMP/cc/llvm -fuse-ld=lld"; export LDFLAGS="$FL -O3";; esac
for p in "xcc $C" "xc++ $(echo $C | sed 's/gcc/g++/; s/clang22/clang22++/')"; do set -- $p; printf '#!/bin/sh\nexec %s "$@" -ffunction-sections -w %s\n' $CMP/cc/$2-$A "$FL" > $D/bin/$1; done
printf '#!/bin/sh\ncase "$1" in +*) shift;; esac\nRUSTUP_TOOLCHAIN=%s exec %s "$@"\n' $(cd /; rustup show active-toolchain | cut -d' ' -f1) $(which cargo) > $D/bin/cargo; chmod +x $D/bin/*
X=; [ $A = x86 ] || X="-DCMAKE_SYSTEM_NAME=Linux -DCMAKE_SYSTEM_PROCESSOR=aarch64 -DSYMCRYPT_TARGET_ARCH=ARM64"
[ -z "$FL" ] || X="$X -DSYMCRYPT_STACK_PROTECTION=OFF"
if [ -n "$R" ]; then
  X="$X -DSYMCRYPT_SYMCRUST=ON"; cp -r $S $D/s; S=$D/s
  awk '/^\[/ { skip = /^\[(source|registr)/ } !skip' $S/SymCRust/.cargo/config.toml > $D/c; cp $D/c $S/SymCRust/.cargo/config.toml
  [ $A = x86 ] || export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=$CMP/cc/gcc14-arm
  [ $R = - ] || export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-Ctarget-cpu=$R" CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-Ctarget-cpu=$R $RF"
fi
PATH=$D/bin:$PATH cmake -S $S -B $D/b -G Ninja -DCMAKE_BUILD_TYPE=Release -DSYMCRYPT_FIPS_BUILD=OFF -DCMAKE_C_COMPILER=$D/bin/xcc -DCMAKE_CXX_COMPILER=$D/bin/xc++ -DCMAKE_AR=$CMP/cc/llvm/llvm-ar -DCMAKE_RANLIB=$CMP/cc/llvm/llvm-ranlib $X
PATH=$D/bin:$PATH cmake --build $D/b --target symcrypt_common symcrypt_posixusermode $([ -n "$R" ] || echo symcrypt_mlkem)
CC=$CMP/cc/$C-$A CFLAGS="-I$S/inc -I$D/b/inc $FL -fno-lto $([ -z "$R" ] || echo -DRUST)" plug-link $NAME $A $H/plug.c $D/b/lib/*.a $(find $D/b -name 'libsymcrust*.a' | head -n 1)
rm -rf "${D:?}"
