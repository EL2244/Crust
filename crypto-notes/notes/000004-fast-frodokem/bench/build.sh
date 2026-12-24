#!/bin/bash
# [OQS_TARGET=NAME] [S2N=SOURCE] [TEAM=SOURCE] build.sh [LIBOQS_SOURCE [WOLFSSL_SOURCE]]: builds, in ./out,
#   solo, kb, after, pages, sibling   the timing programs
#   ours.so              the crate
#   ours-options.so      the crate with --cfg fastfrodo_bench, in which FASTFRODO_CPU_DISABLE hides features
#                        from detection and FASTFRODO_VARIANT changes the choice of routines
#   kernels.so           the routines alone
#   s2n.so               the Keccak routines of s2n-bignum, if S2N names a source tree of it or of AWS-LC
#   ports.so             mixes of instructions
#   ours-madd.so, kernels-madd.so   x86-64: the variants without VPDPWSSD (alt/)
#   oqs-*.so             four builds of a liboqs 0.15 or 0.16 source tree, three of them for the processor that
#                        OQS_TARGET names as -march or -mcpu would (default: this one)
#   team-*.so            four builds (x86-64: five) of the FrodoKEM team's code for that processor, if TEAM names
#                        a source tree of PQCrypto-LWEKE
#   wolf-*.so            five builds of a wolfSSL 5.9.4 source tree, four of them (aarch64: three) for that processor
# Needs cargo, python3 and a C compiler; for the other libraries also gcc, clang, make, binutils and OpenSSL's headers, for
# liboqs cmake, and for wolfSSL autotools.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); out=$here/out; mkdir -p "$out"
arch=$(uname -m)
case $arch in
  x86_64) flags="-Ctarget-cpu=x86-64-v3" cflags="" ;;
  *) flags="-Ctarget-cpu=neoverse-n1" cflags="-march=armv8.2-a+crypto+dotprod" ;;
esac
crate() {  # NAME ROOT [FLAGS]
  RUSTFLAGS="$flags -Cforce-frame-pointers=yes ${3:-}" CARGO_TARGET_DIR=$out/target-$1 \
    cargo build --locked --release --manifest-path "$2/bench/plug/Cargo.toml"
  cp "$out/target-$1/release/libplug.so" "$out/$1.so"
}
kernels() {  # NAME ROOT
  cc -O2 $cflags -fPIC -shared -Wa,--noexecstack "$here/kernels/kernels.c" \
    "$2"/code/src/{keccak,frodo}/asm/"$arch"/*.s -o "$out/$1.so"
}
for p in solo kb after pages sibling; do cc -O2 -Wall -Wno-unused-function "$here/$p.c" -o "$out/$p" -ldl -lm -pthread; done
crate ours "$here/.."
crate ours-options "$here/.." "--cfg fastfrodo_bench"
kernels kernels "$here/.."
if [ -n "${S2N:-}" ]; then
  s2n=$S2N/third_party/s2n-bignum/s2n-bignum-imported; [ -d "$s2n" ] || s2n=$S2N
  case $arch in x86_64) folder=x86_att ;; *) folder=arm ;; esac
  cc -O2 $cflags -fPIC -shared -Wa,--noexecstack -I"$s2n/include" -I"$S2N/include" "$here/kernels/s2n.c" \
    "$s2n/$folder"/sha3/sha3_keccak*.S -o "$out/s2n.so"
fi
python3 "$here/kernels/ports.py" "$arch" > "$out/ports.c"
cc -O2 -fPIC -shared "$out/ports.c" -o "$out/ports.so"
if [ "$arch" = x86_64 ]; then
  rm -rf "$out/alt"; mkdir -p "$out/alt/bench" "$out/alt/code"
  cp -r "$here/plug" "$out/alt/bench"
  cp -r "$here"/../code/{Cargo.toml,src} "$out/alt/code"
  python3 "$here/alt/madd.py" "$out/alt/code"
  crate ours-madd "$out/alt"
  kernels kernels-madd "$out/alt"
fi
team() {  # NAME COMPILER USE_OPENSSL
  local b=$out/b-team-$1 g n f
  rm -rf "$b"; mkdir "$b"
  for g in AES SHAKE; do
    cp -r "$TEAM" "$b/$g"
    make -C "$b/$g/FrodoKEM" CC="$2" USE_OPENSSL="$3" GENERATION_A=${g}128 "${level[@]}" lib640 lib976 lib1344 >> "$b.log"
    for n in 640 976 1344; do
      ld -r --whole-archive "$b/$g/FrodoKEM/frodo$n/libfrodo.a" -o "$b/$n$g.o"
      for f in keypair enc dec; do
        objcopy --redefine-sym "crypto_kem_${f}_Frodo$n=crypto_kem_${f}_Frodo$n$g" "$b/$n$g.o"
      done
      objcopy --wildcard --keep-global-symbol='crypto_kem_*' "$b/$n$g.o"
    done
  done
  cc -O2 -fPIC -shared -Wl,-Bsymbolic "$here/plug_team.c" "$b"/*.o -lcrypto -o "$out/team-$1.so"
}
if [ -n "${TEAM:-}" ]; then
  case $arch in
    x86_64) level=(ARCH=x64 OPT_LEVEL=FAST "EXTRA_CFLAGS=-O3 -fPIC -march=${OQS_TARGET:-native} -mtune=${OQS_TARGET:-native}") ;;
    *) level=(ARCH=ARM OPT_LEVEL=FAST_GENERIC "EXTRA_CFLAGS=-O3 -fPIC -mcpu=${OQS_TARGET:-native}") ;;
  esac
  team gcc gcc FALSE
  team clang clang FALSE
  team gcc-ossl gcc TRUE
  team clang-ossl clang TRUE
  level[1]=OPT_LEVEL=FAST_GENERIC
  [ "$arch" != x86_64 ] || team generic clang TRUE
fi
[ $# -ge 1 ] || exit 0
src=$(cd "$1" && pwd)
sets=$(printf 'KEM_frodokem_%s;' 640_aes 640_shake 976_aes 976_shake 1344_aes 1344_shake)
oqs() {
  local name=$1 libs=$2; shift 2
  rm -rf "$out/b-$name"
  cmake -S "$src" -B "$out/b-$name" -DCMAKE_BUILD_TYPE=Release -DOQS_BUILD_ONLY_LIB=ON -DOQS_USE_OPENSSL=OFF \
    -DOQS_MINIMAL_BUILD="${sets%;}" -DCMAKE_POSITION_INDEPENDENT_CODE=ON "$@" > "$out/b-$name.log"
  make -C "$out/b-$name" -j"$(nproc)" >> "$out/b-$name.log"
  cc -O2 -fPIC -shared -Wl,-Bsymbolic,--exclude-libs,ALL -I"$out/b-$name/include" "$here/plug_oqs.c" \
    "$out/b-$name/lib/liboqs.a" $libs -o "$out/oqs-$name.so"
}
tuned=(-DOQS_DIST_BUILD=OFF -DOQS_OPT_TARGET="${OQS_TARGET:-auto}")
oqs dist "" -DOQS_DIST_BUILD=ON
oqs gcc "" "${tuned[@]}"
oqs clang "" "${tuned[@]}" -DCMAKE_C_COMPILER=clang
oqs ossl -lcrypto "${tuned[@]}" -DOQS_USE_OPENSSL=ON -DOQS_USE_AES_OPENSSL=ON -DOQS_USE_AES_INSTRUCTIONS=OFF
[ $# -ge 2 ] || exit 0
src=$(cd "$2" && pwd)
[ -f "$src/configure" ] || (cd "$src" && ./autogen.sh)
wolf() {  # NAME COMPILER CFLAGS DEFINITIONS OPTIONS...
  local name=$1 b=$out/b-wolf-$1
  local options=(--enable-experimental --enable-frodokem=aes --enable-cryptonly --enable-static --disable-shared
    --disable-examples --disable-crypttests --with-pic "${@:5}" "CC=$2")
  [ -z "$3$4" ] || options+=("CFLAGS=$3${4:+ $4}" "CCASFLAGS=$4")
  rm -rf "$b"; mkdir "$b"
  (cd "$b" && "$src/configure" "${options[@]}" && make -j"$(nproc)" src/libwolfssl.la) > "$b.log"
  cc -O2 -fPIC -shared -Wl,-Bsymbolic,--exclude-libs,ALL -I"$b" -I"$src" "$here/plug_wolf.c" \
    "$b/src/.libs/libwolfssl.a" -lm -o "$out/wolf-$name.so"
  echo "# wolf-$name: wolfSSL $("$src/configure" --version | sed -n '1s/.* //p'), configure ${options[*]@Q}" | tr -d "'" > "$out/wolf-$name.txt"
}
if [ "$arch" = x86_64 ]; then
  # Run-time detection takes AVX-512 where it exists, and on Intel a serial Keccak in AVX2, not BMI2.
  tuned="-O3 -march=${OQS_TARGET:-native}" ymm=-DNO_AVX512_SUPPORT bmi=-DWOLFSSL_SHA3_NO_AVX2
  wolf plain gcc "" "" --enable-intelasm
  wolf clang clang "$tuned" "" --enable-intelasm
  wolf bmi clang "$tuned" "$bmi" --enable-intelasm
  wolf ymm clang "$tuned" "$ymm" --enable-intelasm
  wolf ymm-bmi clang "$tuned" "$ymm $bmi" --enable-intelasm
else
  # A build with SVE or SME falls back on products of two rows in NEON. The other builds take four.
  tuned="-O3 -mcpu=${OQS_TARGET:-native} -mno-strict-align"
  wolf plain gcc "" "" --enable-armasm
  wolf clang clang "$tuned" "" --enable-armasm
  wolf sha3 clang "-O3 -mno-strict-align" "" --enable-armasm=sha3-crypto
  wolf sve clang "$tuned" "" --enable-armasm --enable-frodokem-sve
  wolf sme clang "$tuned" "" --enable-armasm --enable-frodokem-sme
fi
