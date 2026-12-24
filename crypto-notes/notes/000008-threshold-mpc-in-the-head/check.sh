#!/usr/bin/env bash
# ./check.sh quick      counts, constants, tables, known answers, the short Python tests and stored records
# ./check.sh one        Theorem 2(a) in Lean, from source
# ./check.sh full       quick, then all programs, the paper, the Rust tests, sanitizers, fuzzing, taint tracking and all proofs
# ./check.sh mutants    changes of the code and of the definitions against the tests and proofs
# ./check.sh timing     timing tests on this processor
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release.
# MQOM_TREE and SDITH_TREE name the reference code (vectors/README.md). REQUIREMENTS.md lists what each level needs.
for tree in MQOM_TREE SDITH_TREE; do [[ -z ${!tree:-} ]] || export $tree="$(realpath "${!tree}")"; done
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
export LEAN_NUM_THREADS=$JOBS HEAVY=$((JOBS / 3 + 1))
rust='cargo @x86_64 +aes +pclmulqdq +avx2'
trees='cc make cmake $MQOM_TREE $SDITH_TREE'

at() { (cd "$1" && shift && "$@"); }
# script FILE.py ARGUMENTS...: the program prints FILE.out.
script() { same "${1%.py}.out" at "$(dirname "$1")" python3 "$(basename "$1")" "${@:2}"; }
# rows FOLDER COMMAND...: every line that the command prints is a line of README.md.
rows() { at "$@" > "$logs/rows" && [[ -s $logs/rows ]] && ! grep -vxFf README.md "$logs/rows"; }

tables() {
    script code/costs.py
    same tex/tab-cost.tex at code python3 costs.py --tex
    rows code python3 costs.py --md
    for name in mqom potluck; do
        same rust/results/$name.md at rust python3 ../../000006-faest/potluck/rust/tools/tables.py --breakdown results/$name.jsonl.xz
    done
    same rust/results/stages.out at rust python3 scripts/values.py stages
    same tex/numbers.tex at rust python3 scripts/values.py numbers
    same tex/tab-measured.tex at rust python3 scripts/values.py table
    rows rust python3 scripts/values.py readme
    same lean/Test/compact.txt at lean/Test python3 compact.py
    python3 bench/ct/summary.py > "$logs/leaks"
    [[ -z $(grep -vxFf bench/ct/README.md "$logs/leaks") ]]
}
short_tests() {
    for name in proofs/constants proofs/key_check proofs/lemma test_threshold model/test_search; do script code/$name.py; done
}
long_tests() {
    for name in threshold proofs/hidden_calls proofs/openings; do script code/$name.py; done
    script code/model/model.py -j "$JOBS"
}
c_search() {
    cc -O2 -shared -fPIC -I "$(python3 -c 'import sysconfig; print(sysconfig.get_paths()["include"])')" \
        code/model/searchfast.c -o "$logs/searchfast.so"
    PYTHONPATH=$logs script code/model/model.py -j "$JOBS"
}
figure() {
    python3 figures/table.py "$logs"
    for name in table.png table-dark.png; do cmp figures/$name "$logs/$name"; done
}
paper() {
    pdftex --version | grep -q 'TeX Live 2023' || { echo 'SKIP needs TeX Live 2023'; exit 77; }
    sh build-pdf.sh "$logs/paper.pdf"
    cmp paper.pdf "$logs/paper.pdf"
}
reference() {
    same code/reference.out at code sh reference.sh "$MQOM_TREE" "$SDITH_TREE"
    sh vectors/check.sh "$MQOM_TREE" "$SDITH_TREE"
}
miri() {
    cargo +nightly-2026-11-14 miri --version || { echo 'SKIP needs nightly-2026-11-14 with miri'; exit 77; }
    python3 ../000006-faest/potluck/rust/tools/miri.py rust
}
fuzz() {
    for set in mqom-gf16-fast-ct mqom-gf16-short-ct; do sh code/reference/build_mqom.sh "$MQOM_TREE" $set "$logs/$set.so"; done
    MQOM_LIBRARIES=$logs rust/fuzz/run.sh 60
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
        ! bash bench/ct/run.sh $name "$logs/planted/native" "$logs/planted/runs" --only 'fast.* round' > "$logs/$name.txt"
        grep '^5 operations.* 5 with reports' "$logs/$name.txt"
    done
}
ties() { python3 "$TOOLS/lean/check.py" -C lean/ties "$@"; }
translate() { bash ../000006-faest/lean/ties/translate.sh "$1" lean/ties; }
build_ties() {
    bash "$TOOLS/aeneas/get.sh"
    cd lean/ties
    lake exe cache get > /dev/null
    lake build --log-level=error
}
# The table of lean/ties/README.md names the statements of claims.txt.
audit_ties() {
    ties audit basis spec built used
    diff <(grep '^| `[A-Z]' lean/ties/README.md | cut -d'|' -f2 | grep -o '[A-Za-z]*' | sort)         <(grep -E '^(claim|witness)' lean/ties/claims.txt | grep -o ' Refine.Mqom.[A-Za-z]*' | cut -d. -f3 | grep -vx Main | sort)
}
cases() {
    bash ../000006-faest/lean/ties/test/run.sh
    bash lean/ties/test/run.sh
}
# Theorem 2(a) is built in an empty folder, replayed and audited.
smallest() {
    mkdir -p "$logs/notes/note"
    tar --exclude .lake -c lean | tar -C "$logs/notes/note" -x
    tar -C .. --exclude .lake -c 000006-faest/lean 000014-standards/lean | tar -C "$logs/notes" -x
    cd "$logs/notes/note/lean"
    lake build Selection.Proof.Threshold.Main
    sed -i '/^claim\|^witness\|^modules/d' claims.txt
    echo claim Selection.Proof.Threshold.Main Selection.Protocol.{Unforgeable,ReductionCalls,ReductionHashCalls} >> claims.txt
    sed -i '/^opaque/!d' basis.txt
    python3 "$TOOLS/lean/check.py" replay
    python3 "$TOOLS/lean/check.py" audit
}

quick() {
    stage text python3 text
    stage generated/tables python3 tables
    stage generated/sums sha256sum translate --sums
    stage vectors/python python3 script code/test_schemes.py
    stage tests/python python3 short_tests
    stage records python3 records mutants-{mqom,sdith,trees,threshold,model,rust-mqom,rust-threshold,rust-cli,lean}
}
one() {
    stage build 'lake python3' smallest
}
full() {
    quick
    stage tests/python-long python3 long_tests
    stage tests/c-search 'python3 cc python3-config' c_search
    stage tests/rust "$rust" at rust cargo test --locked --release
    stage tests/demo "$rust" sh rust/scripts/demo.sh
    stage generated/figure python3 figure
    stage generated/paper 'latexmk pdftex' paper
    stage vectors/reference "python3 $trees" reference
    stage vectors/reference-rust "$rust $trees" same rust/results/reference.out at rust sh scripts/reference.sh "${MQOM_TREE:-}"
    stage vectors/differential "$rust $trees" same rust/results/differential.md at rust sh scripts/differential.sh "${MQOM_TREE:-}"
    stage sanitize/address "$rust" dynamic sanitize rust rust vectors ../000006-faest/potluck/rust -C rust -- cargo test --locked --release --tests \
        --config profile.release.debug-assertions=true --config profile.release.overflow-checks=true
    stage sanitize/miri "$rust python3" miri
    stage fuzz "$rust cargo-fuzz $trees" fuzz
    stage taint "$rust python3 cc addr2line +avx512f" leaks build taint cleared scan party
    stage controls/taint "$rust python3 cc addr2line +avx512f" planted
    stage taint/float "$rust python3" sh rust/scripts/float.sh
    stage build lake at lean lake build
    for name in audit basis lock controls; do stage $name =build proofs $name; done
    stage audit/spec =build proofs spec built used
    stage audit/names =build at lean lake env lean --run Test/Names.lean
    stage vectors/lean =build lean/Test/vectors.sh
    stage vectors/rust "$rust python3 =build" lean/Test/Replay/run.sh
    stage replay =build proofs replay
    stage kernels '=build $LEAN435' proofs kernels --slices
    stage generated/ties 'cargo charon aeneas' translate --check
    stage build/ties 'lake git' build_ties
    stage audit/ties =build/ties audit_ties
    for name in lock replay; do stage $name/ties =build/ties ties $name; done
    stage kernels/ties '=build/ties $LEAN435' ties kernels
    stage tests/ties "=build/ties $rust" cases
}
mutants() {
    local reads=(vectors lean/Test/{vectors.sh,compact.txt,{KnownAnswers,MqomKat,MqomFunctions,SdithKat}.lean} ../000006-faest/lean/Test/Prims.lean
        ../000014-standards/lean/Standards/{Basic{,/Binary,/Lemmas,/Recompile},Fips197,Fips202{,/Fast,/Lemmas},Sp80090a}.lean)
    for set in mqom sdith trees threshold; do stage mutants/$set python3 mutate $set; done
    stage mutants/model 'python3 cc python3-config' mutate model
    for set in rust-mqom rust-threshold rust-cli; do stage mutants/$set "$rust cargo-mutants" mutate $set; done
    stage build lake at lean lake build Selection mqomkat sdithkat
    stage mutants/lean =build proofs mutate --sample 1200 ${RECORD:+--record results/mutants-lean.txt} "${reads[@]/#/--reads=}" \
        --vectors 'Test/vectors.sh first "$@"'
    stage build/ties 'lake git' build_ties
    stage mutants/ties "=build/ties $rust charon aeneas" bash lean/ties/test/plants.sh
    stage records python3 records
}
timing() {
    stage timing "$rust python3 cc" leaks build inner rounds long
}

covers=(. '!bench/ct/results/*' '!rust/results/*.xz'
    ../000006-faest/lean/Faest/{Spec,Proof/{Avg{Enum,Reg,Sum},Bits{,Lin},GF{,Field,Irred},Irred{,Fast},Prob{AtMost,Basic,Fat,Sim,WP},UPoly{,GF}}.lean}
    ../000006-faest/lean/{Potluck/{Spec/{PreGame,Protocol,Scheme},Threshold/{Exec,Lagrange}}.lean,Test/{Prims.lean,Replay},lakefile.toml}
    ../000006-faest/{lean/ties/{FaestRust,TfCore,lake*,test,translate.sh},bench/ct/{src,public.py},potluck/rust/{Cargo.toml,crates,fuzz,tools}}
    ../000005-pq-voprf/tools/{pins.toml,models.tested} ../../tools/aeneas/{get,port}.sh
    ../000014-standards/lean/Standards/{Basic{,/Binary,/Lemmas,/Recompile},Fips{180,197,202}{,/Fast,/Lemmas},Fips198,Modes,Sp80090a}.lean)
check "$@"
