#!/bin/sh
# run.sh test writes test.out; run.sh time writes time.out. ML-KEM and SHAKE256 come from the library of note 000003.
set -e
cd "$(dirname "$0")"
L=${FASTPQ:-../../../../../000003-fast-mlkem-mldsa/code}
make -s -C "$L" OUT="$PWD/build" CC=gcc "$PWD/build/libfastpq.a"
for s in 512 768 1024; do gcc -O2 -std=gnu11 -DSET=$s -I"$L/include" scan.c build/libfastpq.a -o build/scan$s; done
case $1 in
test) { for s in 512 768 1024; do build/scan$s test; done
        echo "a check deleted: the cases that then go wrong"
        while read -r check; do
          sed "s/$check/1/" scan.c > build/less.c
          if cmp -s scan.c build/less.c; then echo "scan.c: no match for $check" >&2; exit 1; fi
          gcc -O2 -std=gnu11 -DSET=512 -DTRIES=50 -I"$L/include" build/less.c build/libfastpq.a -o build/less
          build/less test > build/less.out || :
          if [ "$(grep -c verdicts build/less.out)" != 12 ]; then echo "no verdicts without $check" >&2; exit 1; fi
          echo "  $check: $(grep verdicts build/less.out | grep -vc 50/50)"
        done <<'END'
(class_of(a, e) == y)
same(&key, &key2, 32)
same(ct, c->ct, CT)
same(&key, &key2, 32) & same(ct, c->ct, CT)
(v >> 51 == 0)
same(&cm, &c->cm.j., 32)
(amt <= v)
same(&g, &c->tag, 16)
END
      } > test.out;;
time) { echo "# one core of $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ //'), $(gcc --version | head -1)"
        for s in 512 768 1024; do build/scan$s time; build/scan$s time portable; done; } > time.out;;
*) echo "usage: run.sh test|time" >&2; exit 2;;
esac
