#!/bin/sh
# make.sh OUT : builds the compiler, the filler and the tests of tables, and compiles the circuits into OUT
set -e
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; cd "$1"; F="-O2 ${ARCH:--march=native}"
cc $F -c "$H/witness.c" -o witness.o
c++ -std=c++17 $F "$H/compile.cpp" witness.o -o compile
for p in fill check_table faults; do cc $F "$H/$p.c" witness.o -o $p; done
while read name options; do
  xz -dc "$H/text/$name.txt.xz" > $name.txt
  echo "$name"; ./compile $name.txt $name $options
done <<END
S blocks=2720
V blocks=2512
V0 words=28
graded-S blocks=3360
graded-V blocks=3096
graded-W blocks=3096
END
sha256sum *.circ
