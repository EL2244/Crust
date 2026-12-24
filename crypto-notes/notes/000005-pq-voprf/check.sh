#!/usr/bin/env bash
# ./check.sh quick      pages, trusted files, lint, parameters, tests, reference code, generated tables and stored records
# ./check.sh one        the smallest claim, from source: the hash function of the code is SHAKE256 of FIPS 202
# ./check.sh full       quick, then the translation, all proofs, other kernels, planted faults, taint tracking and fuzzing
# ./check.sh mutants    changes of the code and of the definitions against the proofs and tests; writes results/
# ./check.sh timing     timing tests on this processor; writes target/timing
# With --record after the level, the results are stored in results/. The Dockerfile lists what the machine needs.
# CACHE names a folder for the compiled Lean modules. The stage build fills it if it is empty, and otherwise compiles each module again and compares.
# PASSED names a folder of one's own that keeps which exports the other kernels and Comparator have accepted; they do not run on these again.
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
covers=(. $(< tools/standards.list) ../../tools/{check,lean,ct/{valgrind,float,landing,listing.py},aeneas/{get,port}.sh} 
    '!bench/results.json' '!bench/ct/accept.txt' '!mutants-survivors.txt' '!tools/mutate/equivalent' '!tools/mutate/missed' '!writeup/docs/*' '!writeup/read.lock')
PATH=${PATH#"$PWD/venv/bin:"}
# Settings that shrink or move the note's own checks.
unset SHARDS ANY_IMPORT BROWSERS BY_FILE COMPARE COVERAGE_SELFTEST CT_AGAIN FEW_DESCRIPTORS HERE IND_RUNS L4L LEVEL OUT PART PARTS PIECES PLANTS PROVED \
    SCANS SUITES SYLV_ROOT TSC UPDATE $(compgen -e | grep -E '^SYLVANITE_FUZZ|^(COSIM|CARGO_ENCODED|LK)_')
export PATH=${SYLV_TC:-$HOME/.cache/sylvanite}/bin:$PATH PYTHONPYCACHEPREFIX=$logs/pyc SCANS=$logs/scans LK_OFFLINE=1
export LAKE_CACHE_DIR=$(realpath -m "${CACHE:-$logs/cache}")
[[ -z ${PASSED:-} ]] || export PASSED=$(realpath -m "$PASSED")
[[ -z $(ls -A "$LAKE_CACHE_DIR" 2> /dev/null) ]] && build=build || build=again
# Processes at a time, at 8 GB or 3 GB each.
fit() { awk -v n="$JOBS" -v kb="$1" '/MemTotal/ { m = int($2 / kb); print (m < 1 ? 1 : m < n ? m : n) }' /proc/meminfo; }
few=$(fit 8e6) many=$(fit 3e6)
note=$PWD tree=$logs/tree/notes/${PWD##*/} x86='cargo nix-build @x86_64' wide=

# The stages run in a copy of the files that the record names, which is a repository of its own.
copy() {
    if [[ ! -d $tree ]]; then
        python3 -c 'import sys; sys.path[0] = sys.argv[1]; import pathlib, record
record.copy([".", *sys.argv[3:]], pathlib.Path(sys.argv[2]))' "$TOOLS/check" "$logs/new" $(< tools/standards.list)
        [[ -z $(find "$logs/new/notes" -name .gitattributes) ]]
        (cd "$logs/new/notes/${PWD##*/}" && ${1:-true})
        git -C "$logs/new" init -q
        git -C "$logs/new" add -Af notes
        git -C "$logs/new" -c user.name=check -c user.email=check@localhost -c commit.gpgsign=false commit -qm check
        mv "$logs/new" "$logs/tree"
    fi
    cd "$tree"
    unset ONLY
}
# Nothing is built from sources that were refused.
sound() { ! said 'FAIL \(generated/files\|audit/source\)' || { echo 'the sources were refused'; exit 1; }; }
# gate PART...: a part of tools/gate.sh.
gate() {
    sound
    copy
    [[ $1 =~ ^(files|params|tables|tests|cases|variants|reference|vectors)$ ]] || tools/setup.sh
    JOBS=$few tools/gate.sh part "$@" 2>&1 | tee "$logs/gate" |
        sed -uE 's/^gate: (modules|planted)/COUNT \1/; s/^(PASS \w+|arena|axioms|claims|comparator|kernels|references): /COUNT &/'
    [[ $(tail -n 1 "$logs/gate") == 'gate: accepted' ]]
}
# No file that ships is left out of the copy, and no setting of Cargo lies above the note.
files() {
    (copy)
    { git ls-files --error-unmatch . 2> /dev/null || find code ! -type d | sed -E '\,^code/wasm/js/(node_modules|dist)/,d'; } | sort > "$logs/shipped"
    ! comm -23 "$logs/shipped" <(git -C "$tree" ls-files | sort) | sed 's/$/: left out of the copy/' | grep . || exit 1
    [[ ! -e ../.cargo && ! -e ../../.cargo ]]
    gate files
}
# Parts that need no proofs keep what they compile apart.
apart() { LAKE_CACHE_DIR=$logs/apart gate "$@"; }
light() { few=$many gate "$@"; }
guards() {
    sound
    copy
    bench/ct/guards.sh "$1"
}
browser() {
    gate browser
    [[ -z $RECORD ]] || cp results/wasm.md "$note/results/"
}
native() {
    apart ct-bytes
    [[ -z $RECORD ]] || cp tools/ct/target/BUILD "$note/results/native.md"
}
rust=(Cargo.toml Cargo.lock rust-toolchain.toml code '!code/wasm/js/*' vectors '!vectors/cases.txt' params/suites.json)
# Left out are the tests that read dead stack or registers, flip bits at length or replace calls of the C library.
# Leaks are not sought in those that keep memory on purpose or end while their servers run.
address() {
    sound
    dynamic sanitize tests "${rust[@]}" '!code/ct/tests/[ps]*' -- env RUST_MIN_STACK=67108864 bash -c 'set -e
        all=$(ls code/*/tests/*.rs | sed -E "s|.*/(.*)\.rs|--test \1|" | grep -vE " (constants|disk|flip.*|host_guards|residue|signal_stack)$" | sort -u)
        kept=" (fault_apps|freed_.*|passwords|tokens)$" skip="-- --skip copy:: --skip secrets_leave_no_copy"
        cargo test --locked --lib $(grep -vE "$kept" <<< "$all") $skip
        ASAN_OPTIONS+=:detect_leaks=0 cargo test --locked $(grep -E "$kept" <<< "$all") $skip'
}
# On targets without our assembly, where the barriers are black_box. The second has a usize of 32 bits.
# Wiping reaches the ends of the inner block through the pointer that it handed out, which Tree Borrows allows and Stacked Borrows does not.
miri() {
    sound
    dynamic miri unsafe "${rust[@]}" --options='-Zmiri-tree-borrows -Zmiri-strict-provenance -Zmiri-symbolic-alignment-check' -- env RUSTFLAGS='--cfg sylvanite_unchecked_target' bash -c 'set -e; t="--locked --target riscv64gc-unknown-linux-gnu"
        cargo miri test $t -p sylvanite-ct --tests; cargo miri test $t -p sylvanite --lib --test latch -- latch coins withheld
        cargo miri test --locked --target i686-unknown-linux-gnu -p sylvanite-tokens --lib lengths_are_not_cut'
}
fuzz() {
    sound
    dynamic fuzz parsers "${rust[@]}" '!code/*/tests/*' fuzz -C fuzz -- \
        bash -c 'cargo run -q --release --example seeds && mv corpus/* $SEEDS && cargo fuzz build --fuzz-dir .'
}
# agree FILE: the stages in these lines read the same compiled modules and the same export.
agree() {
    awk 'NF > 1 && $(NF - 1) ~ /^(modules|export)$/ && $NF ~ /^[0-9a-f]+$/ { if (($(NF - 1) in seen) && seen[$(NF - 1)] != $NF) exit 1; seen[$(NF - 1)] = $NF }' "$1"
}
stored() {
    # A record that record.py has joined from several machines is tested here.
    if [[ $(tail -n 1 results/check-full.txt 2> /dev/null) == PASS ]]; then
        agree results/check-full.txt
        (($(grep -cE '^PASS (build|kernels/pins|lock/pins) ' results/check-full.txt) == 3))
    fi
    bench/ct/summary.py check
    records mutants-code mutants-definitions fuzz-parsers ct/timing ct/guards-{x86_64,aarch64} ct/taint-{x86_64,aarch64}
    records mutants-hand-hosts mutants-hand-tokens sanitize-tests miri-unsafe
}
# For one: this claim and the translation of code/core alone.
hash_only() {
    echo core > tools/verified-crates
    find lean/Sylvanite/Gen/* -maxdepth 0 -type d ! -name T -exec rm -r {} +
    find lean/Challenge lean/Sylvanite/Solution -type f ! -name Hash.lean -delete
    sed -i '/^import .*\.Hash$/!d' lean/{Challenge,Solution}.lean
    sed -i '/^name /d' tools/comparator/imports.allow
    sed -i -E '/^(modules|witness) /d' lean/claims.txt
}
small() {
    copy hash_only
    tools/setup.sh
    export LAKE_CACHE_DIR=$logs/small JOBS=$few
    "$@"
}
built() {
    tools/setup.sh
    unset ONLY LK_OFFLINE LAKE_CACHE_DIR
    tools/lk build Sylvanite Meta > /dev/null
    "$@"
}

first() {
    stage text python3 text
    stage generated/files 'cargo python3' files
    stage generated/params python3 gate params
    stage tests/rust "cargo $wide" gate tests
    stage tests/cases 'cargo python3' gate cases
    stage tests/reference python3 gate reference
    stage generated/tables python3 gate tables
}
last() { stage records python3 stored; }

quick() {
    first
    last
}
one() {
    stage audit/translation "$x86" small tools/translate.sh --check
    stage build "$x86" small tools/gate.sh lean Sylvanite.Solution.Hash
    stage lock =build small bash -c 'tools/claims.py check Hash && tools/comparator/run.sh full Hash'
    stage replay =lock small tools/lk env python3 "$TOOLS/lean/check.py" replay
    stage audit/raw =build small tools/raw.py
}
full() {
    local name
    wide=+avx512f
    first
    stage audit/source "$x86" gate source
    stage build "$x86" light $build
    for name in audit basis lock; do stage $name "$x86" gate shared $name; done
    stage audit/spec "$x86" gate shared spec built used
    stage audit/note "$x86" gate lean
    stage audit/blocks "$x86" gate blocks
    stage lock/pins "$x86" gate pins
    stage lock/comparator "$x86" gate challenge
    stage lock/references "$x86" gate references
    stage replay "$x86" light shared replay
    for name in pins con-leche lean paranoid lean4lean nanoda; do stage kernels/$name "$x86" gate kernels $name; done
    stage kernels/arena "$x86" apart arena
    stage controls "$x86" apart controls
    stage controls/gate "$x86" gate selftest
    stage audit/translation "$x86" gate translation
    stage audit/second "$x86" gate second
    stage tests/variants "$x86 $wide" gate variants
    for name in cover real64 real32 fast64 fast32 models probes reduce; do stage tests/$name "$x86" apart $name; done
    stage vectors 'python3 cc' gate vectors
    stage vectors/targets "$x86 $wide" apart targets
    for name in x86 a64 dit div wide count profiles stable; do stage taint/$name "$x86 $wide" apart ct-$name; done
    stage taint/float 'cargo cc' guards float
    stage tests/landing 'cargo cc make' guards landing
    stage taint/bytes "$x86" native
    stage tests/browser "$x86" browser
    stage sanitize/address cargo address
    stage sanitize/miri cargo miri
    stage fuzz "cargo-fuzz $wide" fuzz
    last
    agree "$logs/lines"
}
# both SET: the set is judged once MUTANTS holds its outcomes on x86-64 and on aarch64.
both() {
    export MUTANTS=${MUTANTS:-$logs/mutants}
    python3 "$TOOLS/mutate/mutate.py" run "$1"
    ls "$MUTANTS/$1"/{x86_64,aarch64}-*.tsv || { echo 'SKIP needs the outcomes of the other architecture in MUTANTS'; exit 77; }
    mutate "$1"
}
# The copies of this set have no tools/pkg.
module() {
    TSC=$(tools/pkg typescript)/bin/tsc
    PATH=$(tools/pkg nodejs)/bin:$PATH
    export TSC
    mutate wasm
}
mutants() {
    stage mutants/code "$x86" built tools/mutate/mutate.py all
    stage mutants/definitions "$x86" built bash -c 'tools/mutate-spec/run.py && tools/mutate-spec/run.py table'
    stage mutants/traces "$x86" built tools/mutate/traces.py
    for name in library passwords tokens reduce; do stage mutants/$name cargo-mutants mutate $name; done
    stage mutants/ct cargo-mutants both ct
    stage mutants/wasm 'cargo-mutants nix-build' module
    stage mutants/hand-tokens cargo tools/mutate/tokens.py
    stage mutants/hand-hosts cargo tools/mutate/host.py
    stage records python3 records
}
timing() {
    local run cpus=$(seq -s, $((JOBS > 4)) $((JOBS > 4 ? 4 : JOBS - 1))) x86=
    [[ $(uname -m) != x86_64 ]] || x86=whole
    stage build cargo bench/ct/build.sh "$logs/built" release $x86
    for run in release/{planted,q31,q48,short,middle,long,longer,further} ${x86:+release/base whole/q48 whole/short}; do
        stage timing/${run/\//-} =build bench/ct/time.sh ${run#*/} "$logs/built/${run%/*}" target/timing/$run $cpus here
    done
}

check "$@"
