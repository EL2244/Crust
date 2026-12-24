#!/bin/bash
# build.sh OUT [taint]: links the adapter with the library as OUT/@/plain.so and OUT/@/marked.so (CC and CFLAGS as for make);
# with taint also withheld.so, planted-plain.so and planted-marked.so (../taint/plants.sed)
set -e; here=$(cd "$(dirname "$0")" && pwd); code=$here/../../code; tools=$here/../../../../tools/ct; mkdir -p "$1"; out=$(cd "$1" && pwd)
flags="${CFLAGS:--O2} -g"; rm -rf "${out:?}"/lib-{plain,marked,planted-plain,planted-marked,source}
held=$(for t in portable avx2 avx512 neon; do for e in 2 4; do echo -Dfastpq_dsa_eta${e}_$t=held_eta${e}_$t; done; done)
libraries() { # source prefix
  local make="make -s -j8 -C $1" lib=$out/lib-$2
  $make OUT="${lib}plain" CFLAGS="$flags"
  $make OUT="${lib}marked" CFLAGS="$flags -DFASTPQ_TAINT $(echo $held)" $(cd "$code/c"; for f in target_*.c; do echo ${lib}marked/${f%c}o; done)
  $make OUT="${lib}marked" CFLAGS="$flags -DFASTPQ_TAINT"
}
link() { bash $tools/link.sh "$out" $1 $here/adapter.c "$out"/lib-$2/*.o -I$code/include -I$code/c "${@:3}"; }
libraries $code
link plain plain
link marked marked -DFASTPQ_TAINT
[ -n "$2" ] || exit 0
link withheld marked -DFASTPQ_TAINT -DWITHHOLD
mkdir "$out/lib-source"; cp -r $code/{Makefile,asm,c,include,tools} "$out/lib-source"; sed -i -f $here/../taint/plants.sed "$out"/lib-source/{c/*,asm/*/*.S}
libraries "$out/lib-source" planted-
link planted-plain planted-plain
link planted-marked planted-marked -DFASTPQ_TAINT
