# Builds bin/test and bin/bench. BLAKE3 names the c/ folder of BLAKE3's sources.
# SRC names another copy of the sources, and OUT another folder, for mutants.py.
set -e
cd "$(dirname "$0")"
: "${BLAKE3:?set BLAKE3 to the folder of the BLAKE3 C sources}"
S=${SRC:-.} O=${OUT:-bin} CC=${CC:-clang} F="-O3 -Wall -Wno-unused-function -I."
mkdir -p bin "$O"
if [ ! -f bin/blake3.a ]; then
  for f in blake3.c blake3_dispatch.c blake3_portable.c blake3_sse2_x86-64_unix.S \
      blake3_sse41_x86-64_unix.S blake3_avx2_x86-64_unix.S blake3_avx512_x86-64_unix.S; do
    $CC -O3 -mavx512f -mavx512vl -c "$BLAKE3/$f" -o bin/$f.o $(case $f in *.c) echo -mno-avx;; esac)
  done
  ar rcs bin/blake3.a bin/blake3*.o
fi
$CC $F -I"$BLAKE3" -c "$S/common.c" -o "$O/common.o"
$CC $F -I"$BLAKE3" -c "$S/ref.c" -o "$O/ref.o"
$CC $F -I"$BLAKE3" -mavx2 -c "$S/fast.c" -o "$O/avx2.o"
$CC $F -I"$BLAKE3" -mavx2 -mavx512f -mavx512bw -mavx512dq -mavx512vl -mavx512vnni -c "$S/fast.c" -o "$O/avx512.o"
for p in ${PROGRAMS:-test bench}; do
  $CC $F -I"$BLAKE3" $p.c "$O/common.o" "$O/ref.o" "$O/avx2.o" "$O/avx512.o" bin/blake3.a -o "$O/$p"
done
