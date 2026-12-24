#!/bin/bash
# cut.sh: after text.py, in proofs/ with the tools built: cuts the base functions out of machine.S, and finds their certificates
[ -d $(dirname $0)/../../../.lake/packages ] || { echo "no .lake/packages: not a Lake directory with its packages" >&2; exit 1; }
set -eo pipefail; t=$(mktemp -d); python3 NistP/Small/A64/turns.py $t; lake build smallx64 stagex lanex svex | tail -1; cd NistP/Small/A64      # first without the straight loops
for c in 384:neon384 384s:sve384 384w:words384 521s:sve521; do TURNS=$t smallx64 machine.S ${c%:*} ../Dump/${c#*:}.txt /dev/null /dev/null 0 1 5 10 > /dev/null & done; wait
python3 turns.py $t; (cd ../../..; lake build smallx64 | tail -1)
for c in 384 521; do LINKS=g521.links smallx64 machine.S $c ../Dump/neon$c.txt f$c.fn g$c.fn 0 1 2 9 10 & LINKS= smallx64 machine.S ${c}s ../Dump/sve$c.txt /dev/null g${c}s.fn 1 9 10 & done | { grep -v ' -> ' || :; }
EARLY=1 smallx64 machine.S 384w ../Dump/words384.txt /dev/null g384w.fn 9 5 0 | { grep -v ' -> ' || :; }
python3 words384.py; python3 gen.py; python3 neon.py; python3 lag.py; python3 sve.py; python3 lines.py
ls *.stages | xargs -P8 -I{} python3 ../../../tools-machine/stage.py lean {} -o . | { grep -v "^  " || :; }
cd ../../..; bash NistP/Small/A64/certs.sh Certs384 Certs521
