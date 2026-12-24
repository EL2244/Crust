#!/bin/bash
# run.sh WORK CORE_NAME: builds the drivers in WORK, times them one at a time, and writes the lines of this core in results.csv and the numbers of attempts in attempts.csv.
# OPENSSL: a build folder of OpenSSL 3.5 or later (default: pkg-config). AWSLC: the source of AWS-LC (left out if unset).
# KEYS (500), RUNS (12; each on the next core, two rounds over the keys).
set -e; H=$(dirname "$(realpath "$0")"); W=$(realpath -m "$1"); C=$H/../code; P=$H/../../000003-fast-mlkem-mldsa/code; mkdir -p "$W"
AWSLC=${AWSLC:+$(realpath $AWSLC)}; OPENSSL=${OPENSSL:+$(realpath $OPENSSL)}; cd "$W"
A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); O=${OPENSSL:+-I$OPENSSL/include $OPENSSL/libcrypto.a}; O=${O:-$(pkg-config --cflags --libs libcrypto)}
make -s -C $C/shell OUT=$W/shell; make -s -j8 -C $P CC=gcc OUT=$W/fastpq
L="binary binary+shell generated-c note-000003 openssl openssl+import"
for k in ${AWSLC:+aws-lc:0 aws-lc-portable:1}; do L+=" ${k%:*}"; [ -f ${k%:*}/crypto/libcrypto.a ] && continue
  cmake -S $AWSLC -B ${k%:*} -GNinja -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_COMPILER=gcc -DBUILD_TESTING=OFF -DBUILD_LIBSSL=OFF -DBUILD_TOOL=OFF -DDISABLE_GO=ON -DDISABLE_PERL=ON \
    -DENABLE_SOURCE_MODIFICATION=OFF -DOPENSSL_NO_ASM=${k#*:} > log; ninja -C ${k%:*} crypto >> log; done
for s in 44 65 87; do for l in $L; do b="gcc -O2 -DSET=$s $H/bench.c -o $l.$s"; case $l in
  binary) sed 's/balign 64/balign 4096/' $C/$s/$A/image.s > image$s.s; $b -DENTRIES -I$C/$s/$A image$s.s;;
  binary+shell) objcopy --set-section-alignment .text=4096 shell/$s.o; $b -DSHELL -I$C/shell shell/$s.o;;
  generated-c) gcc -O2 -ffreestanding -fstack-clash-protection -fPIC -c $C/$s/c/mldsa.c -o c$s.o; $b -DENTRIES -I$C/$s/c c$s.o;;
  note-000003) $b -DFASTPQ -I$P/include fastpq/libfastpq.a;;
  openssl) $b -DOPENSSL $O;;
  openssl+import) $b -DOPENSSL -DIMPORT $O;;
  aws-lc*) $b -DAWSLC -I$AWSLC -I$AWSLC/include $l/crypto/libcrypto.a;;
esac; done; done
for r in $(seq ${RUNS:-12}); do for s in 44 65 87; do for l in $L; do taskset -c $((r % $(nproc))) ./$l.$s ${KEYS:-500} 2 | sed "s/^/$s $l /"; done; done; done > raw.txt
python3 - "$2" $H/results.csv $H/attempts.csv <<'E'
import collections, statistics as st, sys
runs, sums, tries, clock = collections.defaultdict(list), collections.defaultdict(set), collections.defaultdict(set), []
for s, l, op, *v in map(str.split, open('raw.txt')):
    assert op != 'failed', (s, l)
    if op == 'checksum': sums[s].add(v[0])
    elif op == 'attempts': tries[s].add(tuple(map(int, v)))
    elif op == 'clock': clock.append(float(v[0]))
    else: runs[s, l, op].append(list(map(float, v)))
assert all(len(v) == 1 for v in sums.values()), 'keys or signatures differ'
assert all(len(v) == 1 for v in tries.values()), 'numbers of attempts differ'
open(sys.argv[3], 'w').writelines(['set,keys,mean,median\n'] + [f'{s},{len(v)},{st.mean(v):.3f},{st.median(v):g}\n' for s, (v,) in tries.items()])
mhz, least = max(clock), lambda v: list(map(min, zip(*v)))
new = []
for (s, l, op), v in runs.items():
    t, a, b = least(v), st.mean(least(v[::2])), st.mean(least(v[1::2] or v))
    new.append(f'{sys.argv[1]},{mhz:.0f},{s},{l},{op},{st.median(t):.2f},{st.mean(t):.2f},{st.mean(t) * mhz / 1000:.0f},{100 * abs(a - b) / min(a, b):.1f}\n')
head, *old = open(sys.argv[2]).readlines()
open(sys.argv[2], 'w').writelines([head] + [x for x in old if x.split(',')[0] != sys.argv[1]] + new); print(*new, sep='', end='')
E
