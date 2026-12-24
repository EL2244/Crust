#!/usr/bin/env bash
# ./check.sh quick      links, Python programs behind the figures of README.md, and stored records
# ./check.sh one        the proofs on polynomial multipliers, or those of the folders of lean/builds.txt in FOLDERS
# ./check.sh full       sanitizers, Miri and fuzzing, quick, then all proofs and the test programs in Lean
# ./check.sh mutants    changes of Lean definitions and statements, of the programs in code/mutants.md and of assembly
# ./check.sh timing     taint tracking and timing tests on this processor (bench/ct)
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release.
# python3 code/check.py reruns the other programs.
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
sets=(recursive lattice-node logged one-proof cells hash-node ledgers # of code/sanitize.txt, then the other folders of code
    commitments keys signing sets short-proofs recursion zero-knowledge delivery wallets systems quantum-proofs shared)
[[ ! -x code/outside/venv/bin/python3 ]] || PATH=$PWD/code/outside/venv/bin:$PATH
fuzzed=(c rust more-c more-rust blocks firmware python) # of code/fuzz
export SCANS=$PWD/lean/_build/scans SLICE=100e6

build() {
    cd lean
    lake exe cache get
    python3 build.py -j "$JOBS" "$@"
}
theorems() { proofs --claims _build/claims.txt "$@"; }
stored() {
    local names
    names=$(python3 code/check.py --mutants --list)
    records $names ${sets[@]/#/sanitize-} miri-rust ${fuzzed[@]/#/fuzz-} mutants-lean-{multipliers,sponge,floors,ledger,validator,mldsa,primitives,hashes,hashes-adapters,slh}
}
programs() {
    [[ ! -e code/outside/env ]] || . code/outside/env
    python3 code/check.py full --mutants -j $(((JOBS + 3) / 4))
}
assembly() {
    [[ ! -e code/outside/env ]] || . code/outside/env
    mutate "$1"
}
compiled() {
    [[ ! -e code/outside/env ]] || . code/outside/env
    bash code/dynamic.sh "$@"
}

quick() {
    stage text python3 text
    stage tests/figures python3 python3 code/check.py quick --python -j "$JOBS" keys/list-rejection-signature shared/tachyon-sizes \
        signing/plain-signature-floors quantum-proofs/sponge-quantum-indifferentiability systems/logged-ledger-theorems-stages
    stage records python3 stored
}
one() {
    local folders=(${FOLDERS:-short-proofs/reed-solomon-polynomial-multipliers}) steps='audit basis replay'
    folders=("${folders[@]%/}")
    ! grep -qF "$(printf ' %s:\n' "${folders[@]}")" lean/claims.lock || steps='audit basis lock replay'
    stage build lake build "${folders[@]}"
    for name in $steps; do stage $name =build theorems "${folders[@]/#/--part=}" $name; done
}
full() {
    for name in "${sets[@]}"; do stage sanitize/$name 'python3 gcc clang cargo' compiled sanitize $name; done
    stage sanitize/miri cargo compiled miri
    for name in "${fuzzed[@]}"; do stage fuzz/$name 'python3 gcc clang cargo' compiled fuzz $name; done
    quick
    stage build lake build
    for name in audit basis lock controls; do stage $name =build theorems $name; done
    stage audit/built =build theorems built
    stage replay =build theorems replay --passed _build/replayed
    stage kernels '=build $LEAN435' theorems kernels --slices --passed _build/kernels
    stage tests/lean '=build cc' python3 lean/runs.py -j "$JOBS"
}
# changes SET SAMPLE OPTION...: a part of lean/mutated.txt. MUTANTS names a folder in which verdicts are kept between runs.
changes() {
    local set=$1 sample=$2 kept
    kept=$(realpath -m "${MUTANTS:-$logs}") && mkdir -p "$kept"
    shift 2
    export LEAN_BACKTRACE=0  # an index out of range prints a long trace at each use
    proofs --claims mutated.txt --part "$set" mutate --sample "$sample" ${RECORD:+--record "results/mutants-lean-$set.txt"} \
        --resume "$kept/$set.tsv" "$@"
}
mutants() {
    local cases=shared/hash-vectors/tools/cases.py compare=shared/hash-vectors/HashVectors/Compare.lean at=code/shared/standard-vectors
    local hidden=signing/hidden-stock-signatures
    local hashes=(--under HashVectors.all --no-proofs --reads lean/changed.py --reads lean/$cases
        --vectors "python3 $cases random | python3 changed.py $compare")
    stage build/proofs lake build short-proofs/reed-solomon-polynomial-multipliers quantum-proofs/sponge-quantum-indifferentiability \
        signing/plain-signature-floors systems/logged-design-premises systems/lean-validator-trust \
        $hidden shared/hash-vectors shared/standard-vectors
    stage mutants/multipliers =build/proofs changes multipliers 150
    stage mutants/sponge =build/proofs changes sponge 150
    stage mutants/floors =build/proofs changes floors 150
    stage mutants/ledger =build/proofs changes ledger 80 --only 'Ledger.*' --only 'Join.*'
    stage mutants/validator =build/proofs changes validator 80 --only Validator.Statement --only Validator.Spec --only Validator.ValidatorParts.Sig
    stage build/relation =build/proofs python3 lean/runs.py HiddenVectors
    stage mutants/mldsa =build/relation changes mldsa 150 --reads lean/changed.py --reads lean/$hidden/vectors.txt \
        --vectors "python3 changed.py $hidden/Vectors.lean < $hidden/vectors.txt"
    stage mutants/primitives =build/proofs changes primitives 300 --under '*' --no-proofs --strict --only Validator.Prim --only Validator.Aes
    stage build/hashes =build/proofs eval 'cd lean && python3 $cases random | python3 build.py --exe $compare'
    stage mutants/hashes =build/hashes changes hashes 150 --strict "${hashes[@]}"
    stage mutants/hashes-adapters =build/hashes changes hashes-adapters 250 "${hashes[@]}" --only 'Words.*' \
        --only '*.fL' --only '*.p12' --only '*.gB' --only '*.g2' --only '*.b2' --only '*.keyOf' --only '*Lane.sha256' \
        --only '*.turbo' --only '*TurboShake.hash'
    stage build/answers =build/proofs python3 $at/run.py -j "$JOBS" --lean
    stage mutants/slh =build/answers changes slh 250 --under '*' --reads $at/run.py --reads $at/mutant.py \
        --reads $at/acvp_slh.txt --reads lean/changed.py --vectors "python3 ../$at/mutant.py"
    stage mutants/code 'python3 cc cargo lake' programs
    for name in $(sed -n 's/^\[\(.*\)\]$/\1/p' mutants.toml); do
        stage mutants/$name 'python3 clang ld.lld g++ cargo qemu-aarch64 $BLAKE3' assembly $name
    done
    stage records python3 stored
}
links() {
    make -s -C ../../tools/ct
    if [[ $(uname -m) == aarch64 ]]; then bash bench/ct/build.sh "$logs/ct" arm; return; fi
    bash bench/ct/build.sh "$logs/ct" x86
    bash bench/ct/rust/build.sh "$logs/ct"
}
taint() {
    make -s -C ../../tools/ct/$1
    bash ../../tools/ct/$1/selftest.sh | tail -n 1 | grep -E '^(PASS|SKIP)'
    bash bench/ct/taint.sh "$logs/ct" $1
}
timing() {
    local groups='scanner parts trials diversified' on
    on=$(uname -m)
    if [[ $on == aarch64 ]]; then
        stage build/$on 'python3 gcc g++ clang' links
        stage taint/valgrind-$on "=build/$on valgrind" taint valgrind
    else
        groups+=' rust'
        stage build/$on 'python3 gcc g++ clang cargo $BLAKE3' links
        stage taint/valgrind-$on "=build/$on valgrind" taint valgrind
        stage taint/steptaint "=build/$on +avx512_vbmi2" taint steptaint
    fi
    for name in $groups; do
        stage timing/$name-$on =build/$on bash bench/ct/time.sh "$logs/ct" "$logs/times" $name --cpus 1,2,3,4 --accept bench/ct/public.txt
    done
}

# A record names the files of note 000014 that the proofs import. Outputs, timing tests and mutants have records of their own.
[[ -z ${2:-} ]] || covers+=('!code/*.out' '!bench/*' '!lean/mut*.txt' '!lean/survivors.txt' $(python3 lean/build.py --standards))
[[ ${1:-} != timing ]] || covers=(bench '!bench/ct/results/*' '!code/*.out' code/{rust-toolchain.toml,sets/cell-light-clients,systems/lattice-node-design/slot-kem}
    code/delivery/{trial-decapsulation,diversified-kem,one-key-kem-wallets,lwe-diversified-addresses,delivery-and-authority/many-key-kem}
    code/shared/{keccakf.h,uniform-ciphertext,cortex-emulator,cell-prototype,blake3-proof/prover,sealed-cells/{kem,values,Cargo.toml}})
check "$@"
