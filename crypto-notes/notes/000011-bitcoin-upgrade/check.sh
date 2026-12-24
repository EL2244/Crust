#!/usr/bin/env bash
# ./check.sh quick      pages, the shorter programs, generated files, vectors and stored records
# ./check.sh one        the figures, small-scale check and Lean proof of the classical bound of Appendix H
# ./check.sh full       quick, then the longer programs, planted faults, sanitizers, fuzzing and all proofs
# ./check.sh mutants    changes of the code against the tests, and of the Lean definitions against the proofs and tests
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release.
# SHRINCS_BIP and FAEST_REF add the comparisons with reference code to full (scripts/README.md).
cd "$(dirname "$0")" && . ../../tools/check/lib.sh

# rerun PROGRAM...: each prints its saved output.
rerun() { bash scripts/run.sh "$@"; }
build() {
    cd lean
    [[ -d .lake/packages/mathlib/.lake/build/lib ]] || lake exe cache get
    lake build --wfail "$@"
}
sighashes() { cd lean && same Witness/Vectors.lean python3 tools/vectors.py; }
signatures() { cd lean && same Test/sign.csv python3 tools/sign.py; }
on_bytes() { cd lean && lake exe vectors; }
# Changes of what the test program runs, against tests alone.
on_bytes_changed() {
    proofs --claims claims-vectors.txt mutate --lists vectors --under main --no-proofs --strict --vectors Test/changed.sh \
        $(printf -- '--only Upgrade.Shrincs.%s ' 'Reference.*' fxmss fin base2b digitSum toBytes encodeMessage bound \
            Word Digest Bytes Tree Pair KL KF Ad Tw Tw.address Tw.ar) \
        --reads scripts/vectors/verify.csv --reads scripts/vectors/verify_long.csv --reads lean/Test \
        ${RECORD:+--record results/mutants-lean-vectors.txt}
}
sanitized() { dynamic sanitize "$1" scripts/sanitize.sh "${@:2}" -C scripts -- bash sanitize.sh "$1"; }
SETS="verify shrincs schnorr sharing p521 hashsig faest faest-portable bounds many-keys salts quantum budget"

quick() {
    stage text python3 text
    stage tests/short 'python3 gcc' rerun weights block_space bounds/{dspr,second} shrincs/{answers,keys,zeroed_secret,payload} \
        channel/{costs,key_reuse,one_time_key} tripwire/{opt_out,rule} backup/{wallet,linking} hybrids/{trees,combiners} \
        validation/{budget,cache} schnorr/leaves sharing/edges frontier/reconcile naest/{variant,quantum}
    stage generated/sighashes python3 sighashes
    stage generated/signatures python3 signatures
    stage vectors/short 'python3 gcc' rerun vectors/verify schnorr/{vectors,answers} bips/bips
    stage records python3 records $(printf 'mutants-%s ' $SETS lean lean-vectors) sanitize-{vectors,validation,frontier,faest} fuzz-verify
}
one() {
    stage tests/appendix-h python3 rerun bounds/dspr
    stage build lake build +Proof.DsprClassical
    for name in audit replay; do stage $name =build proofs --claims claims-one.txt --part one $name; done
}
full() {
    stage sanitize/vectors gcc sanitized vectors scripts/vectors/{checked.h,verify.c,verify.csv,verify_long.csv}
    stage sanitize/validation gcc sanitized validation scripts/validation/verify_time.c scripts/schnorr/vectors.out
    stage sanitize/frontier g++ sanitized frontier scripts/frontier/hashsig.cpp
    stage sanitize/faest '@x86_64 python3 gcc' sanitized faest scripts/faest/{*.h,test.c,crt.py}
    stage fuzz/verify clang dynamic fuzz verify scripts/vectors/{fuzz.{c,sh},checked.h,verify.{c,csv}} -C scripts/vectors -- bash fuzz.sh
    stage fuzz/differential 'python3 gcc' rerun vectors/fuzz
    quick
    stage tests/long 'python3 gcc g++' rerun channel/model_check sharing/check shrincs/{pruning,coin_flip,two_messages,wots_reuse} \
        bounds/{many_keys,bounds,kudinov_scheme} backup/checks schnorr/port \
        hybrids/{hidden_reuse,shared_nonce} frontier/{search,wots_counter,hashsig_test} \
        faest/{test,pitfalls} naest/toy_checks
    stage generated/vectors python3 rerun vectors/generate
    stage generated/figure python3 rerun frontier/compare
    stage vectors/long 'python3 gcc g++' rerun frontier/acvp validation/verify_test
    stage controls/programs 'python3 gcc' rerun vectors/{faults_own,wider} sharing/mutants
    [[ -z ${SHRINCS_BIP:-} ]] || stage tests/shrincs-reference 'python3 gcc' rerun vectors/faults
    [[ -z ${FAEST_REF:-} ]] || stage tests/faest-reference 'python3 gcc' rerun faest/reference
    stage build lake build Upgrade vectors
    stage vectors/lean =build on_bytes
    stage audit =build proofs audit
    stage basis =build proofs basis built spec used
    for name in lock replay; do stage $name =build proofs $name; done
    stage controls/proofs =build proofs controls
    stage kernels '=build $LEAN435' proofs kernels
}
mutants() {
    for name in $SETS; do stage mutants/$name '@x86_64 python3 gcc g++' mutate $name; done
    stage build lake build Upgrade vectors
    stage mutants/lean =build proofs mutate ${RECORD:+--record results/mutants-lean.txt}
    stage mutants/lean-vectors =build on_bytes_changed
    stage records python3 records
}

check "$@"
