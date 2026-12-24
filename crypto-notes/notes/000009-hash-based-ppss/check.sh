#!/usr/bin/env bash
# ./check.sh quick      pages, programs, tests of the models and stored records
# ./check.sh one        the proofs from source: axioms, statements and a replay
# ./check.sh full       both, the search on the models, the paper and the other kernels
# ./check.sh mutants    changes of the programs and of the Lean definitions and statements
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release.
cd "$(dirname "$0")" && . ../../tools/check/lib.sh

programs() { for s in ppss oneround algebra; do same code/$s.out python3 code/$s.py; done; }
search() {
    cc -O2 -shared -fPIC -I"$(python3 -c 'import sysconfig; print(sysconfig.get_paths()["include"])')" code/model/fast.c -o "$logs/fast.so"
    export PYTHONPATH=$logs
    python3 code/model/test_search.py
    same code/model/verdicts.txt python3 code/model/verdicts.py
    echo "COUNT $(tail -n 1 code/model/verdicts.txt)"
}
build() {
    cd lean
    [[ -d .lake/packages/mathlib/.lake/build/lib ]] || lake exe cache get
    lake build --wfail
}

quick() {
    stage text python3 text
    stage tests/programs python3 programs
    stage tests/protocols python3 python3 code/test_protocols.py
    stage tests/search python3 python3 code/model/test_search.py
    stage tests/replay python3 same code/model/replay.out python3 code/model/replay.py
    stage records python3 records mutants-{protocols,numbers,algebra,search,lean}
}
one() {
    stage build lake build
    stage audit =build proofs audit built used
    for name in basis lock replay; do stage $name =build proofs $name; done
}
full() {
    quick
    stage tests/models 'python3 cc' search
    stage sanitize 'python3 gcc' same code/model/fastcheck.out python3 code/model/fastcheck.py
    stage build/paper latexmk sh writeup/build.sh "$logs/paper.pdf"
    one
    stage controls =build proofs controls
    stage kernels '=build $LEAN435' proofs kernels --all
}
mutants() {
    for set in protocols numbers algebra; do stage mutants/$set python3 mutate $set; done
    stage mutants/search 'python3 cc' mutate search
    stage build lake build
    stage mutants/lean =build proofs mutate ${RECORD:+--record results/mutants-lean.txt}
    stage records python3 records
}

check "$@"
