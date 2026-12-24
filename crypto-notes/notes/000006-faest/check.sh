#!/usr/bin/env bash
# ./check.sh quick      pages, the tables of the papers, the prototypes, generated files and stored records
# ./check.sh one        the smallest claim, from source: a signature is bound to one message
# ./check.sh full       the Python, Rust and Lean tests, sanitizers, taint tracking, all proofs, and then quick
# ./check.sh mutants    changes of the code against the tests, and of the definitions against tests and proofs
# ./check.sh timing     timing tests of the Rust code on this processor
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release,
# and FAEST_REF a build of the FAEST team's reference code.
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
export LEAN_NUM_THREADS=$JOBS
[[ -z ${FAEST_REF:-} ]] || FAEST_REF=$(realpath "$FAEST_REF")
x86='@x86_64 +aes +pclmulqdq +avx2'
standards=(../000014-standards/lean/{Standards/{Basic{,/Binary,/Lemmas,/Recompile},Fips{197,202}{,/Fast,/Lemmas}},Forms/{Aes,Keccak}}.lean)
covers=(. "${standards[@]}" '!bench/ct/results/*' '!potluck/rust/results/*.txt' '!*survivors.txt' '!lean/mutants.txt' '!mutants.toml')
bounds="$(echo bounds-{parameters,paper,quantities,generic-attacks,rom,qrom,specification,multi-user,lean-rows,ideal-cipher}) potluck-scripts"
models='model-first model-second schnorr-estimates'
crates=$(echo rust-{core,faest,net,check,mpc,tcp,rep3,shamir,circuit,threshold,cli,vector})

bounds() { faest-v3-security/python/bounds/check.sh && potluck/scripts/check.sh; }
prototypes() { cd schnorr-tricks/python && python3 -m unittest && same estimates.txt python3 estimates.py; }
counts() {   # the numbers of statements on the pages are those of Challenge.lean and claims.txt
    local r c
    r=$(( $(grep -c '^def ' lean/Challenge.lean) + $(grep -o '∧' lean/Challenge.lean | wc -l) ))
    c=$(awk '$1 == "witness" && $2 == "Solution" { n += NF - 2 } END { print n }' lean/claims.txt)
    grep -q "proves $((r + c)) statements" README.md && grep -q "proves $((r + c)) statements.* $r of the statements, .* remaining $c " lean/README.md
}
reference() {
    python3 faest-v3-security/python/check_reference.py "$FAEST_REF"
    potluck/rust/scripts/reference.sh "$FAEST_REF"
    potluck/rust/scripts/differential.sh "$FAEST_REF"
}
ties() { python3 "$TOOLS/lean/check.py" -C lean/ties "$@"; }
build_ties() { bash "$TOOLS/aeneas/get.sh"; cd lean/ties; lake exe cache get > /dev/null; lake build --log-level=error; }
cases() { bash lean/ties/test/run.sh; bash lean/ties/test/verifier.sh; }
messages() {
    lean/Test/Replay/run.sh $1 | tee "$logs/messages"
    [[ -z $RECORD ]] || python3 "$TOOLS/check/record.py" write replay results/replay-$1.txt PASS \
        lean/Test/Replay lean/*/Spec potluck/rust/crates "${standards[@]}" < "$logs/messages"
}
definitions() {
    env -C lean python3 Test/Potluck/build.py .lake/test kat primekat rejected games static attacks party game
    proofs mutate --sample 150 --time 8 --memory 12 --vectors 'Test/compiled.py "$@"' --resume .lake/mutants.txt \
        --reads lean/Test --reads potluck/rust/crates/faest/tests/vectors.txt ${RECORD:+--record results/mutants-lean.txt}
}
# leaks FOLDER CHECK...: these checks of bench/ct on a build for this processor.
leaks() {
    for tool in steptaint scan; do make -s -C "$TOOLS/ct/$tool"; done
    bash bench/ct/build.sh "$logs/$1" native
    for name in "${@:2}"; do
        bash bench/ct/run.sh $name "$logs/$1/native" "$logs/$1/runs" > "$logs/$name.txt" || { cat "$logs/$name.txt"; return 1; }
        echo "COUNT $name: $(tail -n 1 "$logs/$name.txt")"
    done
}
planted() {
    PLANTED=1 leaks planted
    for name in taint cleared scan; do
        bash bench/ct/run.sh $name "$logs/planted/native" "$logs/planted/runs" --only 'potluck round' > "$logs/$name.txt" || true
        grep '^4 operations.* 4 with reports' "$logs/$name.txt"
    done
}
table() { local t; t=$(python3 bench/ct/summary.py) && [[ -n $t ]] && ! grep -vxFf bench/ct/README.md <<< "$t"; }

quick() {
    stage text python3 text
    stage text/counts python3 counts
    stage text/leaks python3 table
    stage tests/bounds python3 bounds
    stage tests/prototypes "python3 cc $x86" prototypes
    stage generated python3 lean/Test/run.sh tables
    stage generated/sums sha256sum bash lean/ties/translate.sh --sums lean/ties
    stage records python3 records mutants-lean sanitize-rust replay-rep3 replay-shamir replay-signing
}
one() {
    stage build lake lean/Test/run.sh one
}
full() {
    stage sanitize/address "cargo $x86" dynamic sanitize rust potluck/rust '!potluck/rust/results/*' -C potluck/rust --options allocator_may_return_null=1 -- cargo test --locked --release --tests --workspace \
        --config profile.release.debug-assertions=true --config profile.release.overflow-checks=true
    stage tests/python "python3 g++ gp $x86" sh faest-v3-security/python/check.sh
    stage tests/attacks python3 python3 potluck/scripts/attacks.py
    stage tests/demo "cargo $x86" potluck/rust/scripts/demo.sh
    stage tests/rust "cargo $x86" potluck/rust/scripts/test.sh
    stage vectors/published "cargo $x86" potluck/rust/scripts/vectors.sh
    stage vectors/reference "cargo $x86 \$FAEST_REF" reference
    stage fuzz "cargo-fuzz $x86 \$FAEST_REF" env FAEST_LIBRARY="${FAEST_REF:-}/build/libfaest.so" potluck/rust/fuzz/run.sh 60
    stage sanitize/miri "cargo $x86" potluck/rust/tools/miri.py
    stage sanitize/miri-ends "cargo $x86" env ENDS=1 potluck/rust/tools/miri.py
    stage taint/msan "cargo addr2line $x86" potluck/rust/scripts/taint.sh msan
    stage taint/memcheck "cargo valgrind $x86" potluck/rust/scripts/taint.sh memcheck
    stage taint/binary "cargo python3 cc addr2line $x86" leaks build taint cleared scan parties
    stage taint/planted "cargo python3 cc addr2line $x86" planted
    stage taint/float "cargo $x86" potluck/rust/scripts/float.sh
    stage build lake lean/Test/run.sh build
    stage audit =build proofs audit
    stage audit/spec =build proofs spec
    stage audit/built =build proofs built
    stage basis =build proofs basis
    stage lock =build proofs lock
    stage controls =build proofs controls
    stage vectors/lean =build lean/Test/run.sh vectors
    stage vectors/python "=build $x86" lean/Test/Potluck/run.sh python
    stage vectors/rust "=build cargo $x86" lean/Test/Potluck/run.sh rust static
    stage tests/games =build lean/Test/run.sh games reductions
    stage tests/potluck =build lean/Test/Potluck/run.sh attacks probes reductions
    stage tests/mpc "=build cargo $x86" lean/Test/Potluck/run.sh mpc
    for part in rep3 shamir signing; do stage tests/messages-$part "=build cargo $x86" messages $part; done
    stage replay =build proofs replay
    stage kernels '=build $LEAN435' proofs kernels --all
    stage generated/ties 'cargo charon aeneas' bash lean/ties/translate.sh --check lean/ties
    stage build/ties 'lake git' build_ties
    stage audit/ties =build/ties ties audit basis spec built used
    stage lock/ties =build/ties ties lock
    stage tests/ties "=build/ties cargo $x86" cases
    stage replay/ties =build/ties ties replay
    stage kernels/ties '=build/ties $LEAN435' ties kernels
    quick
}
mutants() {
    stage build lake lean/Test/run.sh build
    stage mutants/lean =build definitions
    stage build/ties 'lake git' build_ties
    stage mutants/ties "=build/ties cargo charon aeneas $x86" bash lean/ties/test/plants.sh
    for set in $bounds; do stage mutants/$set python3 mutate $set; done
    for set in $models; do stage mutants/$set "python3 cc $x86" mutate $set; done
    for set in $crates; do stage mutants/$set "cargo-mutants ps $x86 +avx512bw" mutate $set; done
    stage mutants/skip-checks "cargo $x86" potluck/rust/scripts/skip-checks.sh
    stage records python3 records
}
timing() {
    stage timing "cargo python3 cc $x86" leaks build primitives gates rounds long signer
}

check "$@"
