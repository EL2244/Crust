#!/bin/bash
# Regenerates the files that verify.sh compares, the Lean copies of the constants and the translation. "regen.sh keep" leaves suites.json as it is.
# After a change of the Module-LWE instances the order is gen.py, evidence/mlwe/levels.py, regen.sh keep.
# After a change of suites.json, vectors/ (ref/gen_vectors.py, then regen.sh keep), Spec/ParSteps.lean (tools/gen/steps.py) and the other outputs in evidence/ are left to be made again.
set -eo pipefail; cd "$(dirname "$0")"
if [ "$1" = keep ]; then python3 -c "import gen, json; open('../code/core/src/suites.rs', 'w').write(gen.rust(json.load(open('suites.json'))))"; else python3 gen.py; fi
python3 sampler.py rust > ../code/core/src/sample_table.rs; python3 sampler.py lean > ../lean/Sylvanite/Spec/SampleTable.lean
python3 ../tools/fp_vectors.py primes.json > ../code/core/tests/fp_vectors.in; python3 emit_prf.py; python3 emit_par.py
for x in prf/costs prf/published mlwe/quasipoly; do python3 evidence/$x.py > evidence/$x.out; done
python3 check.py > check.out; tail -1 check.out
cd ..
tools/lean_consts.sh; for g in spec_tables security_table; do python3 params/$g.py > /dev/null; done; tools/lean_consts.sh
cargo check -q -p sylvanite-core; tools/translate.sh | tail -1
