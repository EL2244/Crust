#!/usr/bin/env bash
# ./check.sh quick      pages, tests, generated files, the rules on loaded words and shift counts, stored records
# ./check.sh one        _CORRECT and _SAFE of one routine, the sampler on x86-64, from source
# ./check.sh full       quick, then all vectors, aarch64 under QEMU, sanitizers, fuzzing, Lean, Verus,
#                       Kani, branches and addresses
# ./check.sh mutants    changes of the code against the tests, and of lean/Spec against witnesses and proofs
# ./check.sh timing     timing tests on this processor, in about 75 minutes on four idle cores
# With --record after the level, the results are stored in results/. REQUIREMENTS.md lists the tools and the
# variables EMULATORS, PARTS (for --join of tools/ct/check.py), LEAN435, CHARON, AENEAS, VERUS_BIN, KANI, FRODO_BOTAN_KAT, BOTAN_SOURCE and LIBOQS_SOURCE.
# With PASSED, a folder, a later run keeps the Lean build, what the other kernels have accepted, and the records of
# taint/compiled, Miri and fuzzing that hold.
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
PATH=${EMULATORS:+$EMULATORS/qemu/bin:$EMULATORS/valgrind-x86_64/bin:}$PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-$JOBS} SLICE=6e6 THREADS=1
x86='@x86_64 python3' cross='qemu-aarch64 aarch64-linux-gnu-gcc' bytes='as objdump llvm-mc llvm-objcopy llvm-objdump'
verus=${VERUS_BIN:+$VERUS_BIN/}verus arch=$(uname -m)
MIRI_NIGHTLY=$(cargo +nightly-2026-11-14 miri --version 2> /dev/null)
RUST_SOURCE=$(ls -d "$(rustc --print sysroot 2> /dev/null)/lib/rustlib/src" 2> /dev/null)
unset SELECTIONS FASTFRODO_TEST_RUNNER FASTFRODO_CPU_DISABLE

# count PATTERN COMMAND...: the lines of the output that match go into the record.
count() { "${@:2}" 2>&1 | sed -E "s/; finished.*//; /$1/s/^ */COUNT /"; }
within() { cd "$1" && "${@:2}"; }
tests() { cd code && count '^test result' cargo test --locked "$@"; }
emulate() {
    export FASTFRODO_TEST_RUNNER="qemu-aarch64 -L /usr/aarch64-linux-gnu -cpu $1" CARGO_BUILD_TARGET=aarch64-unknown-linux-gnu
    export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER=$FASTFRODO_TEST_RUNNER \
        CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=aarch64-linux-gnu-gcc
}
aarch64() {
    for cpu in neoverse-n1 neoverse-v1 max; do
        emulate $cpu
        (tests --release --tests)
    done
    (RUSTFLAGS="-Ctarget-cpu=neoverse-n1 -Ctarget-feature=-dotprod" tests --release --lib kernels)
    emulate cortex-a72
    tests --release --test interface -- --ignored
}
assembly() {
    local out
    out=$(mktemp -d -p "$logs")
    mkdir "$out/frodo" "$out/keccak"
    python3 code/src/frodo/asm/gen_frodo_x86_64.py --check
    python3 code/src/frodo/asm/gen_frodo_aarch64.py "$out/frodo"
    diff -r -x 'sha3_*' "$out/frodo" code/src/frodo/asm/aarch64
    diff <(cat "$out"/frodo/sha3_*.s) <(cat code/src/keccak/asm/aarch64/*.s)
    python3 code/src/keccak/asm/gen_sha3_keccak_x86_64.py "$out/keccak"
    diff -r "$out/keccak" code/src/keccak/asm/x86_64
    count '^calls.py' python3 lean/tools/calls.py --check
}
tables() {
    for program in bench/tables.py bench/ct/summary.py tools/{optime,reload}/summary.py tools/lines.py; do python3 $program --check; done
}
# The starts of the search, and what it finds in two seconds.
searched() { for s in 0 2; do python3 tools/schedule/search.py --seconds $s "$logs/found-$s"; done; }
proved() { for s in 0 2; do python3 tools/schedule/prove.py "$logs/found-$s"; done; }
fuzzing() { count '^PASS' fuzz/run.sh "$@"; }
# Four tests read registers or dead stack, and some child processes are meant to fault on a guard page.
address() {
    dynamic sanitize "$arch" code rust-toolchain.toml lean/{kernels.toml,Spec/{Keccak,X86Statements}.lean,Witness/X86{Instances,Keccak}.lean} \
        -C code --options handle_segv=0 -- cargo test --locked --release --tests -- \
        --skip the_entry_points_clear --skip nothing_depends_on_secrets --skip when_the_kdf_unwinds --skip a_draw_clears
}
holds() { [[ -n ${PASSED:-} ]] && { python3 "$TOOLS/check/record.py" check || true; } | grep "^results/$1.txt holds" | sed 's/^/COUNT /' | grep .; }
interpreted() { fuzzing miri && fuzzing pointers; }
miri() { holds "miri-$arch" || kept miri "miri-$arch" code fuzz '!*test*' -- interpreted; }
# Each target against liboqs, under each selection of routines.
fuzz() {
    export LIBOQS_BUILD=$logs/liboqs SELECTION
    local selections
    fuzz/run.sh library
    selections=$(fuzz/run.sh selections | tail -n +2 | grep .)
    for SELECTION in $selections; do
        holds fuzz-$SELECTION || dynamic fuzz $SELECTION code fuzz rust-toolchain.toml '!*test*' -C fuzz --seconds $((RECORD ? 300 : 30)) -- \
            ./run.sh targets "$(grep -o 'OQS_VERSION_TEXT.*' "$LIBOQS_BUILD/include/oqs/oqsconfig.h")"
    done
}
# kept KIND NAME PATH... -- COMMAND...: with --record, the counted lines are stored as results/NAME.txt.
kept() {
    local at=3 before
    until [[ ${!at} == -- ]]; do at=$((at + 1)); done
    before=$(python3 "$TOOLS/check/record.py" hash "${@:3:at-3}")
    "${@:at+1}" | tee "$logs/kept"
    [[ -z $RECORD ]] || sed -n 's/^COUNT //p' "$logs/kept" |
        BEFORE=$before python3 "$TOOLS/check/record.py" write "$1" "results/$2.txt" PASS "${@:3:at-3}"
}
guards() { tools/guards.sh float && tools/guards.sh landing; }
moves() {
    cd code
    for cpu in x86-64-v3 x86-64-v4; do
        RUSTFLAGS="-Ctarget-cpu=$cpu -Ctarget-feature=+aes" cargo build -q --locked --release --target-dir target/guards/$cpu
        count ' instructions, ' python3 "$TOOLS/ct/cmov/cmov.py" target/guards/$cpu/release/libfastfrodo.rlib
    done
}
branches() {
    if holds taint-compiled; then python3 -m unittest discover -s tools/ct; return; fi
    local files=(code tools/ct rust-toolchain.toml lean/kernels.toml ../../tools/ct/{x86,arm}step/*.{h,mk} ../../tools/ct/x86step/src '!*test*') before
    before=$(python3 "$TOOLS/check/record.py" hash "${files[@]}")
    python3 -m unittest discover -s tools/ct -k Sites -k Memcheck -k Instructions -k Expected
    count '^check.py' python3 tools/ct/check.py ${EMULATORS:+--tools "$EMULATORS"} ${PARTS:+--join $PARTS}
    same tools/ct/plain.txt python3 tools/ct/plain.py ${EMULATORS:+--tools "$EMULATORS"}
    [[ -z $RECORD ]] || BEFORE=$before python3 "$TOOLS/check/record.py" write taint results/taint-compiled.txt PASS \
        "${files[@]}" < tools/ct/out/RESULTS.txt
    python3 -m unittest discover -s tools/ct
}

build() {
    [[ -n ${PASSED:-} ]] || rm -rf lean/.lake
    env -C lean lake build "$@" | tee "$logs/lake"
    ! grep -q 'declaration uses' "$logs/lake"
}
# Of notes 000014 and 000015, the kernels check what the theorems here rest on. Long evaluations get slices of their own.
kernels() {
    sed 's/^source.*/library Standards Forms Isa\nheavy Proof.Bridge.X86.Routines.* *Laid Witness.Verus/' lean/claims.txt > "$logs/claims.txt"
    HEAVY=$JOBS proofs --claims "$logs/claims.txt" kernels --slices --passed "${PASSED:-$logs/passed}"
}
# Lean's library from nothing, and each module under the claims against its imports. The two modules Routines only import.
checker() {
    cd lean
    lake env leanchecker --fresh Lean &
    for d in . ../../00001[45]-*/lean; do
        find $d/.lake/build/lib/lean -name '*.olean' -printf '%P\n' | while read -r m; do [[ ! -e $d/${m%olean}lean ]] || echo "${m%.olean}"; done
    done | sed '/^Witness/d; /^All/d; /Routines$/d; s#/#.#g' | lake env xargs -P $(((JOBS + 1) / 2)) -n 1 leanchecker
    wait $!
}
commands() {
    cd lean
    diff <(find Challenge.lean Solution.lean Spec Gen Proof Witness -name '*.lean' | sed 's#\.lean$##; s#/#.#g' | sort) \
        <(sed -n 's/^import //p' All.lean | sort)
    diff <(grep -rl '^theorem' Witness | sed 's#\.lean$##; s#/#.#g' | sort) <(sed -n 's/^witness \(Witness.*\) \*$/\1/p' claims.txt | sort)
    ! grep -rnE '\bexample\b|\bnative|bv_decide|[rR]educeBool|#eval|run_cmd|run_elab|run_meta|run_tac|initialize|IO\.|extern|implemented_by|unsafe|debug\.' \
        All.lean Challenge.lean Solution.lean Spec Gen Proof Witness || return
    # The claims do not reach the working model.
    ! grep -rnE '^import (Proof|Witness)' Challenge.lean Spec Gen
}
lists() {
    cd lean
    for program in "$@"; do count "^$program" python3 tools/$program.py --check; done
}
# The Rust code in Lean.
rust_build() {
    "$TOOLS/aeneas/get.sh"
    env -C lean-rust lake exe cache get
    env -C lean-rust lake build | tee "$logs/rust"
    ! grep -q '^warning: Rust.*declaration uses' "$logs/rust"
}
rust_proofs() { python3 "$TOOLS/lean/check.py" -C lean-rust "$@"; }
# The stage replay covers the proofs of lean/.
rust_replay() {
    sed 's/^library/& Proof Solution/' lean-rust/claims.txt > "$logs/replay.txt"
    rust_proofs --claims "$logs/replay.txt" replay
}
# The join rests on the proofs of lean/ and is checked in slices, most of which the stage kernels has passed.
rust_kernels() {
    grep -vE 'Solution.Join|^modules' lean-rust/claims.txt > "$logs/rust.txt"
    count 'kernels: ' rust_proofs --claims "$logs/rust.txt" kernels --passed "${PASSED:-$logs/passed}"
    { grep -E 'Solution.Join|^source' lean-rust/claims.txt
      sed -n 's/^library/& Standards Forms Isa/p' lean-rust/claims.txt
      echo 'heavy Proof.Bridge.X86.Routines.* *Laid'; } > "$logs/join.txt"
    HEAVY=$JOBS count 'kernels: ' rust_proofs --claims "$logs/join.txt" kernels --slices --passed "${PASSED:-$logs/passed}"
}
rust_commands() {
    ! grep -rnE '\bexample\b|native|bv_decide|bv_tac|[rR]educeBool|#eval|run_cmd|run_elab|run_meta|run_tac|initialize|IO\.|extern|implemented_by|unsafe|debug\.' lean-rust/Rust
}
# Statements and keys against the witnesses alone, then the join against its proofs.
rust_definitions() {
    rust_proofs --claims statements.txt mutate --no-proofs --time 10 --only 'FrodoRust.Challenge.*' --only Rust.Spec.Keys \
        --only Rust.Spec.Views --only rng.fill --only '*Chosen*' ${RECORD:+--record results/mutants-lean-rust.txt}
    rust_proofs --claims join.txt mutate --time 20 --memory 16 --sample 300 --only Rust.Challenge.Join --only Rust.Spec.Calls \
        --only Rust.Spec.Machine --only Rust.Spec.Contracts ${RECORD:+--record results/mutants-lean-join.txt}
}
rust_controls() { for step in rust lean proofs; do lean-rust/tools/controls.sh $step "$logs/planted"; done; }
# judged FILE PATTERN N: N lines match.
judged() { [[ $(grep -cE "$2" "$1") == "$3" ]] && echo "COUNT $3 $2"; }
# An operator changed in the ensures of each Verus contract.
changed_contracts() {
    python3 tools/mutants.py contracts 1 --only ' operator/ensures' --jobs "$JOBS" | tee "$logs/contracts"
    judged "$logs/contracts" '^killed' 15
}
# One weakening of each statement in lean/Spec, which the files of lean/Witness have to refuse.
weaker_claims() {
    python3 tools/mutants.py claims 1 --jobs 4 --only ' (leak|narrow|add)/.*[a-z]$' | tee "$logs/weaker"
    judged "$logs/weaker" '^instance' 68
}
# Changes and planted leaks in the two samplers each cost a proof, and the harmless controls of aarch64 none.
changed_code() {
    { python3 tools/mutants.py code 3 --jobs 4 --only /sample.s
      python3 tools/mutants.py planted 1 --jobs 4 --only '/sample.s (address|flags)'; } | grep -v '^#' | tee "$logs/code"
    judged "$logs/code" '^proof' 10
    judged "$logs/code" ' (public|address|terms); control: ' 4
    judged "$logs/code" 'aarch64.*control: proved' 2
}
emulated() {
    [[ $(uname -m) == aarch64 ]] || emulate max
    mutate "$1"
}
# The kills of the run on this processor stand, and the other mutants run again under QEMU.
both() {
    export MUTANTS=${MUTANTS:-$logs/mutants}
    python3 "$TOOLS/mutate/mutate.py" run "$1" '^(?!.*aarch64.rs)'
    mv "$MUTANTS/$1/x86_64-0-1.tsv" "$MUTANTS/$1/host.tsv"
    emulate max
    python3 "$TOOLS/mutate/mutate.py" run "$1" '^(?!.*(x86_64|avx512).rs)'
    python3 "$TOOLS/mutate/mutate.py" "$([[ -n $RECORD ]] && echo record || echo report)" "$1"
}
# The other files of lean/Spec are in results/mutants/claims.txt.
definitions() {
    proofs mutate --only Spec.Frodo --only Spec.Keccak --only Spec.X86Tables --sample 365 \
        ${RECORD:+--record results/mutants-lean.txt}
}

quick() {
    stage text python3 text
    stage tests 'cargo cc' tests --release
    stage generated/assembly python3 assembly
    stage generated/schedules "$x86 $bytes" python3 tools/schedule/search.py --check
    stage generated/tables python3 tables
    stage taint/loaded-words "$x86 cc objdump" same tools/reload/raw/lint.txt tools/reload/run.sh lint
    stage taint/shift-counts python3 count '^shifts.py' python3 tools/shifts.py
    stage records python3 records mutants-rust mutants-x86-64 mutants-aarch64 mutants-lean{,-rust,-join} translation taint-compiled \
        guards-{x86_64,aarch64} {sanitize,miri}-{x86_64,aarch64} fuzz-{aesni,vaes,clx,icx,spr,gnr,zen4}
    stage records/proof-mutants python3 python3 tools/mutants-log/tally.py --check
}
one() {
    stage generated/bytes "$x86 $bytes" lists bytes programs
    stage build lake build +Proof.One
    stage audit =build proofs --claims one.txt audit
}
full() {
    stage taint/compiled "$x86 cargo make valgrind +avx512_vnni +vaes $cross" branches
    quick
    stage tests/unoptimized 'cargo cc' tests
    stage tests/aarch64 "@x86_64 cargo $cross" aarch64
    stage tests/without-vpdpwssd 'cargo +avx512_vnni +vaes' count '^test result' bench/alt/test.sh
    stage tests/stored-key cargo tests --release --test stored_key -- --ignored --nocapture
    stage tests/schedule-search "$x86 $bytes cc" searched
    stage taint/loaded-words-compiled "$x86 cargo" tools/reload/count.py
    stage taint/conditional-moves "$x86 cargo cc objdump" moves
    stage tests/targets 'cargo cc' tools/guards.sh targets
    stage tests/guards 'cargo cc make $RUST_SOURCE' kept guards "guards-$arch" code tools/guards.sh rust-toolchain.toml -- guards
    stage vectors/liboqs cargo tests --release --lib liboqs_in_full -- --ignored
    stage vectors/botan 'cargo $FRODO_BOTAN_KAT' tests --release --lib botan_in_full -- --ignored
    stage vectors/hashes cargo fuzzing hashes
    stage vectors/specification python3 count '^Ran' python3 -m unittest discover -s tools/spec
    stage generated/vectors 'python3 $BOTAN_SOURCE $LIBOQS_SOURCE' same code/tests/vectors/frodo.txt \
        python3 code/tests/vectors/generate.py "${BOTAN_SOURCE:-}" "${LIBOQS_SOURCE:-}"
    stage sanitize/address 'cargo cc' address
    stage sanitize/miri 'cc python3 $MIRI_NIGHTLY' miri
    stage fuzz 'cargo-fuzz cmake $LIBOQS_SOURCE' fuzz
    stage controls/fuzz 'cargo-fuzz cmake $LIBOQS_SOURCE' fuzzing planted

    stage generated/bytes "$x86 $bytes" lists bytes programs
    stage build lake build
    for name in audit basis lock replay controls; do stage $name =build proofs $name; done
    stage replay/leanchecker =build checker
    stage kernels '=build $LEAN435' kernels
    stage audit/built =build proofs built
    stage audit/spec =build proofs spec
    stage audit/commands grep commands
    stage audit/routines =build lists routines
    stage audit/frames =build within lean lake env lean tools/Frames.lean
    stage audit/runs =build within lean lake env lean --run tools/Runs.lean
    stage vectors/lean '=build python3' within lean python3 tools/vectors.py --jobs "$JOBS"
    stage build/schedule-search "=build =tests/schedule-search $x86 $bytes" proved
    stage controls/code "=build $x86 $bytes rsync pkill" changed_code
    stage controls/claims '=build rsync pkill' weaker_claims

    stage build/rust 'lake git curl' rust_build
    for name in audit basis lock; do stage $name/rust =build/rust rust_proofs $name; done
    stage replay/rust =build/rust rust_replay
    stage audit/rust-spec =build/rust rust_proofs spec
    stage audit/rust-built =build/rust rust_proofs built
    stage audit/rust-commands grep rust_commands
    stage controls/rust =build/rust rust_proofs controls
    stage kernels/rust '=build/rust $LEAN435' rust_kernels
    stage vectors/translation '=build/rust python3' count '^cosim.sh' env SETS=640 lean-rust/tools/cosim.sh "$logs/cosim"
    stage generated/translation '$CHARON $AENEAS' lean-rust/tools/translate.sh --check

    stage build/verus "$x86 $verus" count '^verif|^verus_' tools/verus.sh
    stage controls/contracts '=build =build/verus rsync pkill' changed_contracts
    stage controls/verus =build/verus tools/verus_broken.py
    stage build/kani "$x86 ${KANI:-cargo-kani}" count 'harnesses verified|^PASS' tools/kani.sh
}
mutants() {
    stage mutants/rust "$x86 cargo-mutants +avx512_vnni +vaes $cross" both rust
    stage mutants/x86-64 "$x86 cargo +avx512_vnni +vaes" mutate x86-64
    stage mutants/aarch64 'python3 cargo aarch64-linux-gnu-gcc' emulated aarch64
    stage build lake build
    stage mutants/lean =build definitions
    stage build/rust 'lake git curl' rust_build
    stage mutants/lean-rust =build/rust rust_definitions
    stage mutants/translation '=build/rust $CHARON $AENEAS' kept mutants translation code/src lean-rust '!*test*' '!*survivors.txt' -- \
        count . rust_controls
    stage records python3 records
}
timing() {
    stage build 'cargo cc make' eval 'make -s -C "$TOOLS/ct" && bench/ct/build.sh'
    for group in codec routines small middle large; do
        stage timing/$group '=build python3' bench/ct/time.sh $group "$logs/$group" 1,2,3,4 "$(uname -m)"
    done
}

covers=(. '!*survivors.txt' '!*tested.txt' '!tools/mutants-log/*' '!bench/ct/results/*')
check "$@"
