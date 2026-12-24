#!/usr/bin/env bash
# ./check.sh quick      generated code, tests and vectors on each target that this processor runs, and stored records
# ./check.sh one        the proof of one Keccak routine
# ./check.sh full       quick, then sanitizers, taint tracking, all proofs and the tests of the models
# ./check.sh mutants    changes of the code against the tests; faults in code, specifications and claims against the proofs
# ./check.sh timing     timing tests on this processor (four idle cores, an hour)
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release.
# AWSLC names the source of AWS-LC (bench/compare/compare.py fetch awslc).
# MUTANTS names a folder that keeps the outcomes of mutants; the sets c and plans need those of both architectures in it.
# Built modules and passed checks are kept: rm -r lean/.lake/{build,fresh,scans,passed} {lean/base,../*-standards/lean,../*-processor-model/lean}/.lake starts afresh.
# HEAVY is the number of modules of 16 to 40 GB that are replayed or checked by the other kernels at one time (2); GB bounds the memory of the build.
for path in LEAN435 AWSLC; do [[ -z ${!path:-} ]] || export $path="$(realpath "${!path}")"; done
cd "$(dirname "$0")" && . ../../tools/check/lib.sh

export -n ONLY # the tests of the code read a variable of this name
code() { make -s -C code -j"$JOBS" "$@" | sed -E "s/^(check-[a-z]+): skipped/skip \1/"; }
export WIDER=40 SLICE=10e6 SIZE=600 SCANS=$PWD/lean/.lake/scans passed=$PWD/lean/.lake/passed
room=$(($(awk '/MemTotal/ {print $2}' /proc/meminfo) / 10000000 + 1)) # a module of the proofs takes up to 16 GB, 8 GB on average
with_room() { JOBS=$((JOBS < room ? JOBS : room)) "$@"; }
in_lean() { cd lean && LEAN_NUM_THREADS=$JOBS "$@"; }
faults=(api kem dsa kem_routine dsa_routine sample ball port read)
declare -A judges=( # the modules that have to refuse the faults
    [api]='Proof.Api.Table Proof.Api.Init' [kem]=tools.KemTop [dsa]=tools.DsaTop [kem_routine]=Proof.Kem.Run.neon
    [dsa_routine]="Proof.Dsa.Claims.Terms $(echo Proof.Dsa.{avx2,avx512,avx512y,neon,wide}.commit_row44)" [sample]='Proof.Sample.Shapes Proof.Sample.Code.DsaAvx2Eta2'
    [ball]=Proof.Sample.Ball.Command [port]='Proof.Port.KemProved Proof.Port.Sha3Proved Proof.Port.Run.Dsa.Proved' [read]='Witness.Read Proof.Read.neon Proof.Read.keccak_portable')
case $(uname -m) in x86_64) model=x86 target=avx2 all=+avx512_vbmi2 ;; *) model=a64 target=neon all=+sha3 ;; esac

generated() {
    python3 tools/expand.py --check
    python3 base/NistP/Read/copy.py --check
    python3 tools/bounds.py | diff - tools/bounds.txt
    find Gen Proof Witness -name '*.lean' | xargs sha256sum > "$logs/sums"
    sh tools/generate.sh
    sha256sum --quiet -c "$logs/sums"
}
[[ $model == a64 ]] && emulator=cc cross=() ||
    emulator='aarch64-linux-gnu-gcc qemu-aarch64' cross=(OUT=build/aarch64 CC=aarch64-linux-gnu-gcc 'RUN=qemu-aarch64 -cpu max -L /usr/aarch64-linux-gnu')
with_miri() {
    cargo +nightly-2026-11-14 miri --version || exit 77
    "$@"
}
beside() { lean/tools/under.py "$@" | xargs -n 1 | grep '^[.][.]'; } # what these modules import from other notes
tainted() {
    make -s -C "$TOOLS/ct/$1"
    bash bench/taint/run.sh "$logs/taint" here $1 | sed 's/^/COUNT /'
}
gnu='x86_64-linux-gnu-gcc aarch64-linux-gnu-gcc'
images() { tools/images.sh "$logs/images" && diff -r "$logs/images" Gen/Image; }
specifications() {
    .lake/build/bin/kemvectors ../vectors/*_kem.txt ../vectors/*_sha3.txt
    .lake/build/bin/dsavectors ../vectors/*_dsa.txt
    .lake/build/bin/dsavectors rare ../vectors/*_dsa.txt
}
# planted NAME: runs lean/tools/NAME_faults.py and stores the outcome of each fault.
planted() {
    local verdict=PASS
    (in_lean python3 "tools/$1_faults.py") > "$logs/$1" || verdict=FAIL
    [[ -z $RECORD ]] || python3 "$TOOLS/check/record.py" write faults "results/faults-$1.txt" $verdict \
        "lean/tools/$1_faults.py" lean/{Gen/Text,lake*,lean-toolchain} code/asm $(lean/tools/under.py TCB.Observer ${judges[$1]}) < "$logs/$1"
    tail -n 1 "$logs/$1"
    [[ $verdict == PASS ]]
}
adapters() { make -s -C "$TOOLS/ct" && bench/ct/build.sh "$logs/ct"; }

quick() {
    stage text python3 text
    stage generated/code 'make python3' code check-gen
    stage tests/c 'make cc' code check check-plain check-binding check-imports
    stage tests/rust 'make cargo' code check-rust
    stage records python3 records guards-aarch64 differential-{x86_64,aarch64,lean} fuzz-faults mutants-lean "${faults[@]/#/faults-}"
}
one() {
    stage build lake in_lean tools/build.sh Proof.Keccak.Routines.One136Avx2
    stage audit/files =build in_lean tools/audit.sh Proof.Keccak.Routines.One136Avx2
    for name in audit replay; do stage $name =build proofs --claims one.txt --part one $name; done
    stage kernels '=build $LEAN435' proofs --claims one.txt --part one kernels --split-numerals 32768
}
full() {
    quick
    stage sanitize 'make cc' dynamic sanitize code code vectors -C code -- make -s -j"$JOBS" check-sanitize
    stage sanitize/rust 'make cargo clang' code check-rust-sanitize
    stage sanitize/miri 'make cargo python3' with_miri code check-miri check-miri-faults
    stage fuzz 'clang cmake $AWSLC' env -C code OUT="$logs/fuzz" tests/fuzz/run.sh fuzz 60
    [[ $model == a64 ]] || stage taint/steps 'make gcc clang cargo' tainted steptaint
    stage taint/valgrind 'make gcc clang valgrind' tainted valgrind
    stage taint/scan 'make gcc clang' tainted scan
    stage taint/compilers 'make gcc clang' code check-selects check-lto
    stage taint/float 'make gcc clang' code/tests/guards.sh float "$logs/guards"
    stage tests/veneers "make $emulator" code check-veneers "${cross[@]}"
    stage tests/landing 'make gcc clang' code/tests/guards.sh landing "$logs/guards"
    stage generated/lean 'python3 clang' in_lean generated
    stage generated/bytes "lake $gnu" in_lean images
    stage build lake in_lean tools/build.sh
    for name in audit basis lock controls; do stage $name =build proofs $name; done
    stage audit/spec =build proofs spec built
    stage replay =build with_room proofs replay --passed "$passed"
    stage audit/files =build in_lean tools/audit.sh
    stage controls/files =build in_lean tools/audit_controls.sh
    stage vectors =build in_lean specifications
    stage tests/processor 'lake gcc clang' in_lean bash models/$model.sh processor assemblers extensions table
    stage tests/linked "=build make $gnu" in_lean tests/linked.sh
    stage tests/compiler '=build clang' in_lean tests/seam.sh 1 $target
    stage tests/portable '=build clang' in_lean tests/seam.sh 1 portable
    stage kernels '=build $LEAN435' with_room proofs kernels --slices --split-numerals 32768 --passed "$passed"
}
mutants() {
    stage mutants/x86-64 'cc @x86_64 +avx512_vbmi2' mutate x86-64
    stage mutants/aarch64 'cc @aarch64 +sha3 +dit +sb' mutate aarch64
    for name in c plans; do stage mutants/$name "cc clang $all" mutate $name; done
    stage mutants/rust cargo-mutants with_miri mutate rust
    stage build lake in_lean tools/build.sh
    stage mutants/lean =build with_room proofs --claims mutate.txt mutate --no-proofs --sample 80 --memory 28 \
        --vectors 'python3 tests/relink.py "$@"' --reads vectors --reads lean/tests/relink.py $(beside KemVectors DsaVectors Challenge | sed 's/^/--reads /') \
        ${RECORD:+--record results/mutants-lean.txt}
    for name in "${faults[@]}"; do stage mutants/$name =build with_room planted $name; done
    stage records python3 records
}
timing() {
    stage build 'make cc python3' adapters
    for group in hashes kem512 kem dsa65 dsa44-87; do stage timing/$group =build bench/ct/time.sh "$logs/ct" "$logs" $group; done
}

covers=(. '!*/results/*' '!*mutants*.t*' '!lean/mutate.txt' '!lean/survivors.txt' $(beside Solution))
check "$@"
