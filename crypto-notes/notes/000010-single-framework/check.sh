#!/usr/bin/env bash
# ./check.sh quick      pages, figures and Lean names in the text, and stored records
# ./check.sh one        the realization theorem, from source
# ./check.sh full       quick, then a clean build and all checks of the proofs
# ./check.sh mutants    changes of definitions and statements against the tests, witnesses and proofs; MUTANTS names a file that keeps the verdicts
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release.
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
export LEAN_NUM_THREADS=$JOBS

table() { cd writeup && same table-lean.tex python3 mklean.py -; }
smallest() {
    cd lean
    lake build Frm.RunMain
    printf 'import Frm.RunMain\n#print axioms Frm.run_realizes\n' | lake env lean --stdin | grep -F '[propext, Classical.choice, Quot.sound]'
}
clean() { rm -rf lean/.lake/build ../000014-standards/lean/.lake/build; env -C lean lake build; }

quick() {
    stage text python3 text
    stage tests/figures python3 python3 writeup/figures.py
    stage tests/names python3 python3 writeup/names.py
    stage tests/recursion python3 python3 writeup/recursion.py
    stage generated python3 table
    stage records python3 records mutants
}
one() {
    stage build lake smallest
}
full() {
    quick
    stage build lake clean
    stage audit =build proofs audit built used
    for name in basis lock replay controls; do stage $name =build proofs $name; done
    stage kernels '=build $LEAN435' proofs kernels
}
mutants() {
    stage build lake env -C lean lake build
    stage mutants =build proofs mutate --time 20 --memory 16 ${MUTANTS:+--resume "$MUTANTS"} ${RECORD:+--record results/mutants.txt}
    stage records python3 records
}

# The modules of note 000014 that the proofs import.
standards=(Basic Basic/Binary Basic/Lemmas Basic/Recompile BinaryField Curve Domain Field Field/Lemmas Fips180
    Fips180/Fast Fips180/Lemmas Fips197 Fips197/Fast Fips197/Lemmas Fips198 Fips202 Fips202/Fast Fips202/Lemmas
    Modes Rfc2104 Rfc3394 Rfc6979 Rfc7748 Rfc8017 Rfc8032 Rfc8391 Rfc8554 Sec1 Sp800186 Sp80038a Sp80038b Sp80090a
    X690)
standards=("${standards[@]/#/../000014-standards/lean/Standards/}")
covers=(. '!lean/survivors.txt' "${standards[@]/%/.lean}")
check "$@"
