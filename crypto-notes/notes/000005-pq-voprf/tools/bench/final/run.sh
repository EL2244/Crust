#!/bin/bash
# run.sh build OUT: the programs for both architectures into OUT/bin, and the sizes of the wasm files of code/wasm.
# run.sh time OUT [COLUMNS] (PARTS limits the parts): raw timings into OUT, on an x86-64 machine with AVX-512 and on an arm64 machine. It needs only
# OUT/bin, node and, on x86-64, the browsers (BROWSERS, or tools/pkg). Then report.py writes the results.
# run.sh ssbd OUT LABEL: lines of results/ct/ssbd.csv, the times without and with SSBD on this processor. It needs only OUT/bin/x or a64.
# base v3 v4: run-time dispatch capped at that level, as in the library; sv4: the whole program built for x86-64-v4;
# node chrome firefox: wasm; a64 with sha3: aarch64; keys: key generation on 150 seeds; profile: samples in V192 Blind.
set -uo pipefail
O=$(realpath -m "$2"); B=$O/bin; mkdir -p $B && cd "$(dirname "$0")" || exit 1; unset CARGO_BUILD_BUILD_DIR
if [ $1 = build ]; then
  rm -f "$B"/{x,sv4,a64,a64sha3}{,.sym} "$B"/final.wasm "$O"/size
  (cd ../../..; find code/*/src -name '*.rs' ! -path '*/re*/src/*' | LC_ALL=C sort | xargs sed -s '/^#\[cfg(test)\]$/,$d' | sed 's|//.*||; /^ *$/d' | sha256sum | cut -c1-16) > $O/code; rustc -V > $O/version-rustc; cp run.sh wasm.js ../host.js $B
  X=$(../../pkg pkgsCross.aarch64-multiplatform.buildPackages.gcc); nm=$(rustc --print target-libdir)/../bin/llvm-nm
  native() { RUSTFLAGS="$3" cargo build -q --release --target-dir target/$1 --target $2-unknown-linux-gnu --bin final "${@:4}" &&
    cp target/$1/$2-unknown-linux-gnu/release/final $B/$1 && $nm -nC --defined-only $B/$1 > $B/$1.sym || echo "build failed: $1"; }
  arm="-Clinker=$X/bin/aarch64-unknown-linux-gnu-gcc -Clink-arg=-Wl,--dynamic-linker=/lib/ld-linux-aarch64.so.1"
  native x x86_64 "" & native sv4 x86_64 "-Ctarget-cpu=x86-64-v4 --cfg=sylvanite_unchecked_target" &
  native a64 aarch64 "$arm" & native a64sha3 aarch64 "$arm -Ctarget-feature=+sha3" &
  # The flags of the wasm file of code/wasm, with names for the profile.
  { RUSTFLAGS="$(../../../code/wasm/build.sh flags) -Cstrip=none" cargo build -q --release -Zbuild-std=std,panic_abort --target-dir target/w --lib --target wasm32-unknown-unknown &&
    cp target/w/wasm32-unknown-unknown/release/sylvanite_final.wasm $B/final.wasm || echo "build failed: wasm"; } &
  ../../../code/wasm/build.sh && for f in ../../../code/wasm/js/dist/*.wasm; do
    echo "$(basename $f) $(stat -c %s $f) $(node -e 'console.log(zlib.brotliCompressSync(fs.readFileSync(process.argv[1])).length)' $f)"; done > $O/size
  wait; for f in $B/{x,sv4,a64,a64sha3}.sym $B/final.wasm $O/size; do [ -s $f ] || exit 1; done; exit
fi
P=${PASSES:-4}; export no_proxy=127.0.0.1 NO_PROXY=127.0.0.1 BENCH_JS=$B/wasm.js
# glibc keeps freed memory below 32 MiB a block, whatever ran before.
export MALLOC_TRIM_THRESHOLD_=1073741824 MALLOC_MMAP_THRESHOLD_=33554432
if [ $1 = ssbd ]; then
  x=$B/x; [ $(uname -m) = x86_64 ] || x=$B/a64
  for r in 1 2; do for s in 0 1; do for g in P192T V192; do for c in blind evaluate finalize; do SSBD=$s $x v4 $P $g $c 2> /dev/null | sed "s/^/$s\t/"; done; done; done; done |
    python3 -c 'import statistics, sys
t = {}
for s, name, *_, x in (r for l in sys.stdin if len(r := l.split("\t")) == 6): t.setdefault(name, ([], []))[int(s)].append(list(map(float, x.split(","))))
assert len(t) == 9 and all(p[1] and (p[0] or n == "empty") for n, p in t.items()), "a run failed"
for name, both in t.items():
    a, b = (statistics.median(map(min, zip(*p))) if p else 0 for p in both)
    print(sys.argv[1], name, f"{a:.2f}", f"{b:.2f}", f"{b / a:.3f}" if a else "", sep=",")' "$3"; exit
fi
if [ $(uname -m) = aarch64 ]; then A=a64; N=nodea64; COLS=${3:-nodea64 a64 a64sha3 profile}
else A=x86; N=node; COLS=${3:-firefox chrome node base v3 v4 sv4 keys profile}; BR=${BROWSERS:-$(../../pkg playwright-driver.browsers)}; fi
w=$(mktemp -d) || exit 1; trap 'rm -rf "$w"' EXIT
lscpu > $O/cpu-$A; nproc > $O/cores-$A; echo node on $A $(node -v) > $O/version-$N
one() { case $1 in  # COLUMN PART [PASSES FILTER]
  base|v3|v4) $B/x $1 ${3:-$P} "$2" ${4:-};;
  sv4) $B/sv4 base $P $2;;
  a64*) $B/$1 v4 ${3:-$P} $2 ${4:-};;
  node*) node $B/host.js $B/final.wasm "${3:-$P}:$2:${4:-}";;
  chrome) b=$(echo $BR/chromium_headless_shell-*/*/chrome-headless-shell); $b --version > $O/version-chrome
    node $B/host.js $B/final.wasm "$P:$2:" $b --no-sandbox --disable-gpu --no-proxy-server --remote-debugging-port=0 --user-data-dir=$(mktemp -dp $w);;
  firefox) b=$(echo $BR/firefox-*/firefox/firefox); p=$(mktemp -dp $w) || exit; HOME=$p $b --version > $O/version-firefox
    printf 'user_pref("network.proxy.type", 0);\nuser_pref("dom.max_script_run_time", 0);\n' > $p/user.js
    HOME=$p node $B/host.js $B/final.wasm "$P:$2:" $b --headless --no-remote --profile $p;;
esac; }
job() { while [ $(jobs -rp | wc -l) -ge ${JOBS:-3} ]; do wait -n; done; one "${@:2}" > $O/$1.tmp 2>/dev/null && mv "$O/$1.tmp" "$O/$1" & }
# Sample k does the same work in every pass and column. Two rounds, since the clock of a shared host drifts. A part that has its file is not run again; the profile is taken in each round, and the last stays.
for r in 1 2; do for c in $COLS; do case $c in
  keys) for s in V192 B192 V192T P192T; do [ -e $O/keys.$s.$r ] || job keys.$s.$r v3 "keys $s" 1; done;;
  profile) n=v3; [ $A = x86 ] || n=a64
    for x in $n $N; do job profile-$x $x V192 profile blind; done; wait;;
  sv4|a64?*) [ -e $O/$c.core.$r ] || job $c.core.$r $c core;;
  *) for p in ${PARTS:-core tokens passwords primitives}; do [ -e $O/$c.$p.$r ] || job $c.$p.$r $c $p; done;;
esac; done; done; wait
