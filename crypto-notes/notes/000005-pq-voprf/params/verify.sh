#!/bin/bash
# Fails unless suites.json passes check.py and every file generated from it in params/ is up to date.
set -eo pipefail; cd "$(dirname "$0")"
python3 check.py | diff -q - check.out > /dev/null || { grep FAIL <(python3 check.py --fast) || true; echo "check.py fails or check.out is stale"; exit 1; }
python3 -c "import gen, json, sys; sys.exit(open('../code/core/src/suites.rs').read() != gen.rust(json.load(open('suites.json'))))" || { echo "suites.rs is stale"; exit 1; }
python3 sampler.py rust | diff -q - ../code/core/src/sample_table.rs > /dev/null || { echo "sample_table.rs is stale"; exit 1; }
python3 sampler.py lean | diff -q - ../lean/Sylvanite/Spec/SampleTable.lean > /dev/null || { echo "SampleTable.lean is stale"; exit 1; }
python3 ../tools/fp_vectors.py primes.json | diff -q - ../code/core/tests/fp_vectors.in > /dev/null || { echo "fp_vectors.in is stale"; exit 1; }
python3 -c "
import json, sys
a = json.load(open('primes.json'))['cat3']; b = json.load(open('suites.json'))['field']
sys.exit(any(int(a[k]) != int(b[k]) for k in 'plg') or any(int(a['rings'][d]['y0']) != int(r['y0']) or int(a['rings'][d]['t_prime'][0]) != int(r['t_prime'][0]) for d, r in b['rings'].items()))" || { echo "primes.json and suites.json differ"; exit 1; }
h=$(sha256sum < ../code/core/src/params_prf.rs); python3 emit_prf.py
[ "$h" = "$(sha256sum < ../code/core/src/params_prf.rs)" ] || { echo "params_prf.rs was stale and has been rewritten"; exit 1; }
h=$(cat ../writeup/SPEC.md bounds.md | sha256sum); python3 spec_tables.py; python3 security_table.py > /dev/null
[ "$h" = "$(cat ../writeup/SPEC.md bounds.md | sha256sum)" ] || { echo "document tables were stale and have been rewritten"; exit 1; }
f="../lean/Sylvanite/Spec/Par.lean ../code/core/src/params.rs ../code/tokens/src/kind.rs ../code/pw/src/envelope.rs"; h=$(cat $f | sha256sum); python3 emit_par.py
[ "$h" = "$(cat $f | sha256sum)" ] || { echo "widths were stale and have been rewritten"; exit 1; }
for x in prf/costs prf/published mlwe/quasipoly; do python3 evidence/$x.py | cmp -s - evidence/$x.out || { echo "evidence/$x.py fails or its output is stale"; exit 1; }; done
(cd ..; python3 params/evidence/prf/consts.py > /dev/null) || { echo "SPEC.md prints other constants of the field"; exit 1; }
