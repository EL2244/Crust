#!/usr/bin/env bash
# ./check.sh quick      pages, one crate (rime) with its second program, generated lists and stored records
# ./check.sh one        one folder of lean/ (Digest) and the smallest development of machine/, from source
# ./check.sh full       all crates (less their long tests) and scripts, all of lean/ with the ties, all of machine/
# ./check.sh mutants    changes of code against tests and proofs, and of statements against pins and vectors
# ./check.sh timing     timing tests on this processor
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release.
# ACVP, WYCHEPROOF and SHA3 name the folders of published vectors (code/common/mldsa/vectors/README.md).
# Runs under sanitizers take hours and several processors. One whose stored result fits the files is repeated only with AGAIN=1.
# WORK names a folder outside the note that keeps builds and marks of what has passed. REQUIREMENTS.md lists the tools.
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
# What the note imports from the others
beside=(../000007-verified-ml-dsa/lean/shared ../000010-single-framework/lean/Base/{Dist,Prog}.lean ../000015-processor-model/{lean/{Isa,tools},test/{a64,x86,include,run.sh}}
    ../{000014-standards,000015-processor-model}/lean/{lakefile.toml,lake-manifest.json,lean-toolchain}
    ../000014-standards/lean/Standards/{{Basic,Fips180,Fips202,Fips203,Pseudocode,Rfc2104,Rfc9861}{,/Lemmas},Fips204,Sp800185,X690}.lean
    ../000014-standards/lean/Standards/{Basic/{Lsb,Recompile},Fips180/Fast,Fips202/{Fast,Functions},Fips203/Kernel,Fips204/Lemmas/{Bits,Encoding,Hints,NTT,Norm,Packing}}.lean
    ../000014-standards/lean/Forms/{Keccak,KeccakLanes,ListForm,MlDsa,MlDsaLoops,MlDsaMod,MlKem,TurboShake}.lean)
# What commonware builds from note 000002. On AArch64 its assembly is joined first.
curve=(../000002-fast-p521-p384/code/{small/{Cargo.toml,asm/{abi.h,elf.inc,macho.inc,machine_x86_64.S},rust/src},parts})
# What lean/Channels alone imports from note 000014
curve+=(../000014-standards/lean/Standards/{Basic/Binary,BinaryField,Curve,Domain,Field,Fips186,Modes,Rfc7748,Rfc8017,Rfc8032,Sp800186}.lean
    ../000014-standards/lean/Standards/{Field/Lemmas,Fips197{,/Fast,/Lemmas},Fips198,Rfc3394,Rfc3526,Rfc7919,Sec1,Sp800108,Sp800185/{Fast,Lemmas},Sp80038{a,b},Sp80056{a,c}}.lean
    ../000014-standards/theorems/Theorems/{Basic,Field,Curve/{Chord,Count,Jacobian,Primality,Weierstrass},Sp800186/Primes}.lean)
[[ ! $(uname -m) =~ aarch64|arm64 ]] || sh ../000002-fast-p521-p384/code/parts/join.sh || exit 2
# A record names the pages that tests read. It leaves out stored outputs and indexes, which are for readers or which the stages text, generated and records check.
covers=(. "${beside[@]}" "${curve[@]}" specs/*.md proofs/glaze-lean.md code/rime{,-earned}/src/single_use.md
    '!lean/run/aggregate-'{forms,kernel,lists-run,regist,sample}'*.last' '!lean/'{ties/test,run/mutants}'/*.last'
    '!*/runs/'{mutants.txt,test-mutants\*} '!code/common/ct/runs/*.out' '!code/calc/'{methods/_tie_premises.txt,\*.out} '!lean/run/index/claims.tsv' '!map/*' '!mutants'{.toml,-survivors.txt}
    '!machine/*/'{results,times}'-*.txt' '!machine/survivors.txt' '!code/tools/mutants-survived.tsv')
export WORK=${WORK:-$logs/work}
export -n ONLY # some tests and scripts read a variable of this name
unset ROWS SECS TAPES TRIES

reading() { lean/check.sh --jobs "$JOBS" "$@"; }
both() {
    reading "$@"
    reading --ties "$@"
}
kit() { SCANS=$WORK/scans HEAVY=${HEAVY:-$((JOBS / 4 + 1))} proofs "$@"; }
kernels() { SLICE=100e6 THREADS=1 kit "$@"; }
# crates [ARGUMENT...]: what code/check.sh could not run here makes the stage a skip
crates() {
    local status=0
    bash code/check.sh "$@" | sed -u '/ 0 not run$/!s/^.* not run$/SKIP &/' || status=$?
    ((status != 3)) || echo "SKIP a script needs a tool that is missing"
    ((status == 0 || status == 3))
}
# lanes WORKSPACE [K N]: its crates, or each N-th from the K-th on, in lanes of eight cores, with a folder for builds each
lanes() {
    export -f crates kept
    (cd "$1" && cargo tree --workspace --locked --depth 0 --prefix none --format '{p}') | awk 'NF {print $1}' | sed -n "${2:-1}~${3:-1}p" |
        xargs -n 1 -P $((JOBS < 16 ? 1 : JOBS / 8)) --process-slot-var=LANE bash -o pipefail -c \
            'export OMP_NUM_THREADS=4 # nproc then says 4, which doubles the limits on time
            ((JOBS < 16)) || taskset -pc $((8 * LANE))-$((8 * LANE + 7)) $$ >/dev/null
            CARGO_TARGET_DIR=$WORK/target-$LANE kept "$(python3 -B code/common/ct/runs/key.py "$@" tests)" crates -C "$@"' - "$1" |
        sed -u -E 's/^SKIP (.* test:(icelake-server|cortex-a72)) +not run$/\1 has a stage of its own/'
}
# built_for PROCESSOR: the tests that code/check.sh builds again for it, which few machines can run with all the others
built_for() {
    export -f kept one_for
    sed -n 's/^\(.*\)\.processors = "\(.*\)"$/\1 \2/p' code/Cargo.toml |
        awk -v cpu=$1 '{ for (i = 2; i <= NF; i++) if (split($i, a, ":") && a[1] == cpu) print $1, cpu, "--features=" a[2] }' |
        xargs -n 3 -P $((JOBS < 16 ? 1 : JOBS / 8)) --process-slot-var=LANE bash -o pipefail -c \
            'CARGO_TARGET_DIR=$WORK/target-for-$LANE kept "$(python3 -B code/common/ct/runs/key.py code "$1" tests "${@:2}")" one_for "$@"' -
}
one_for() {
    local host out
    host=$(cd code && rustc -vV | sed -n 's/^host: //p')
    out=$(cd code && cargo test --locked -p $1 $3 --target $host --config "target.$host.rustflags=['-Ctarget-cpu=$2']" 2>&1 </dev/null) &&
        grep -Eq '^test result: ok\. [1-9]' <<<"$out" || { tail -n 30 <<<"$out" | sed 's/^/    /'; echo "$* FAIL"; return 1; }
    echo "$* pass"
}
# kept KEY COMMAND...: a command that passed in WORK under this hash of its files is not run again
kept() {
    local mark=$WORK/kept-${1:?}
    if [[ -s $mark ]]; then cat "$mark"; else mkdir -p "$WORK" && "${@:2}" | tee "$mark.new" && mv "$mark.new" "$mark"; fi
}
# played SCRIPT ARGUMENT...: a script of lean/, kept under a hash of what it reads; mutants.sh reads stored reports
played() { if [[ $1 == */mutants.sh ]]; then reading "${@:2}"; else kept "$(python3 -B lean/run/key.py $1)" reading "${@:2}"; fi; }
calc() { CALC_KEEP=$WORK/calc JOBS=$(((JOBS + 1) / 2)) crates calc "$@"; }
# changed PROGRAM: changes of a program's printed code and checks against its tests
changed() {
    export FIXED=$WORK/fixed
    bash machine/kit/mutants/fixed.sh $1
    for set in $(sed -n "s/^\[\($1-.*\)\]$/\1/p" mutants.toml); do mutate $set; done
}
taint() { CT_KEEP=$WORK/taint CT_ENDS=99 bash code/common/ct/runs/all.sh "$@" | sed -u 's/^.*NOT checked$/SKIP &/'; }
machine() { bash machine/check.sh "$1" "$WORK/machine" "${@:2}"; }
# tested, printed STAGE [FOLDER]: the same, kept under a hash of the programs and tests, or of these with the proofs.
# Printed files and the tables that tests read count with their comments.
hashed() {
    {
        python3 "$TOOLS/check/record.py" hash machine '!machine/'{check.sh,claims.lock,basis.txt,survivors.txt,mutants.txt,statements/\*,kit/mutants/\*} '!*/'{results,times}'-*.txt' "$@"
        PYTHONPATH=$TOOLS/check python3 -c 'import record; print(*record.files(["machine"]), sep="\n")' | grep -E '/gen[^/]*/|/Bin/|Data\.lean$|/Rows\w*\.lean$' | xargs sha256sum
        sed '/^# mutate/,/^new/d; /^  mutants)/,/esac/d' machine/check.sh
        echo "${ACVP:+ACVP} ${BC_JAR:+BC_JAR}"
    } | sha256sum | cut -c-16
}
tested() { local key; key=$(hashed '!*.lean' '!machine/claims.txt'); kept "$1-$2-$key" machine "$@"; }
printed() { local key; key=$(hashed "${beside[@]}"); kept "$1-${2:-}-$key" machine "$@"; }
programs='quorum-65 quorum-87 chained-65 chained-44'
lists() {
    python3 lean/check/claims.py --check
    python3 lean/check/bounds.py
    python3 lean/check/voids.py
    python3 lean/run/index/index.py --check
    python3 code/tools/lines.py --check
}
translations() {
    find code commonware -name translate.toml -execdir sed -n 's/^name = "\(.*\)"/\1/p;T;q' Cargo.toml \; |
        xargs -n 1 -P $(((JOBS + 2) / 3)) bash code/translate.sh --check
}
wide() {
    bash bench/ct/wide/run.sh build "$WORK/ct-wide" x86-64
    bash bench/ct/wide/run.sh taint "$WORK/ct-wide" x86-64
}
guards() {
    bash bench/ct/machine/build.sh "$WORK/ct-machine"
    bash bench/ct/machine/guards.sh "$WORK/ct-machine"
}
timed_crates() {
    bash bench/ct/crates/run.sh build "$WORK/ct-crates"
    bash bench/ct/crates/run.sh time "$WORK/ct-crates"
}
stored() {
    bash code/check.sh mutants
    python3 code/tools/mutants-short.py --check
    bash lean/run/mutants.sh
    python3 code/tools/sanitize.py check
    records vectors-{x86_64,aarch64} mutants-machine-{erasure,findings,quorum-65,quorum-87,chained-65,chained-44,shared,bridge,planted}
}
# in_lean NAME [OPTION...] and in_machine NAME [FOLDER...]: the checks of tools/lean, after the stage build/NAME
in_lean() {
    stage audit/$1 =build/$1 kit "${@:2}" audit built
    stage basis/$1 =build/$1 kit "${@:2}" basis
    stage lock/$1 =build/$1 kit "${@:2}" lock
    stage replay/$1 =build/$1 kit "${@:2}" replay --passed "$WORK/replayed"
    stage kernels/$1 "=build/$1 \$LEAN435" kernels "${@:2}" kernels --slices --split-numerals --passed "$WORK/kernels"
}
in_machine() {
    local name
    stage build/$1 lean machine build "${@:2}"
    for name in audit basis lock replay; do stage $name/$1 =build/$1 machine $name "${@:2}"; done
    stage kernels/$1 "=build/$1 \$LEAN435" machine kernels "${@:2}"
}

quick() {
    stage text python3 text
    stage tests/rime cargo crates rime
    stage vectors/rime python3 crates reference rime
    stage generated/lists python3 lists
    stage records python3 stored
}
one() {
    stage build/digest lake reading --build Digest
    stage audit/digest-reading =build/digest reading Digest
    in_lean digest --part Digest
    in_machine erasure models/erasure
}
full() {
    local run needs tool
    stage text python3 text
    for k in 1 2 3; do stage tests/crates-$k cargo lanes code $k 3; done
    stage tests/commonware 'cargo cmake' lanes commonware
    stage tests/icelake-server 'cargo +avx512_vbmi2 +vaes +vpclmulqdq' built_for icelake-server
    stage tests/cortex-a72 'cargo @aarch64' built_for cortex-a72
    stage tests/patches patch crates patches
    stage vectors/reference 'cargo go' crates reference
    for k in 1 2 3; do stage generated/calc-$k python3 calc --share $k/3; done
    stage generated/lists python3 lists
    stage generated/translations 'charon aeneas' translations
    for k in 1 2 3; do
        stage taint/crates-$k 'cargo valgrind objdump' taint part $k 3 "$JOBS"
        stage taint/altered-$k 'cargo valgrind objdump' taint altered $k 3 $(((JOBS + 2) / 3))
    done
    held=$(python3 code/tools/sanitize.py check) || true
    for run in results/sanitize-*.txt; do  # one stage for each stored run, on a machine that can make it
        run=${run#results/sanitize-} run=${run%.txt}
        case $run in
        miri-long-*) needs= tool=miri-long ;;
        miri-*) needs= tool=miri ;;
        *-generic | *-cortex-a72) needs=@aarch64 tool=${run%%-*} ;;
        *-icelake-server) needs='+avx512_vbmi2 +vaes +vpclmulqdq' tool=${run%%-*} ;;
        *) needs=+avx2 tool=${run%%-*} ;;
        esac
        if [[ -z ${AGAIN:-} ]] && grep -qx "$run holds" <<<"$held"; then
            stage sanitize/$run python3 echo "the stored run was accepted, since the sources of the crates with unsafe code are unchanged"
        else
            stage sanitize/$run "cargo rsync patch llvm-symbolizer $needs" env ${AGAIN:+SANITIZE_DIR=$logs/sanitize} python3 code/tools/sanitize.py $tool ${run#$tool-}
        fi
    done
    stage fuzz/targets cargo-fuzz bash code/fuzz/run.sh targets 600
    stage fuzz/campaigns cargo-fuzz bash code/fuzz/run.sh campaigns 300
    stage fuzz/control cargo-fuzz bash code/fuzz/run.sh control 600
    stage taint/steps 'cargo +avx512f' bash bench/ct/crates/run.sh taint "$WORK/ct-crates"
    stage taint/wide 'cargo +avx512f +vaes +vpclmulqdq' wide
    stage taint/float 'cargo cc' bash code/float.sh

    stage build/lean lake both --build
    stage audit/lean-reading =build/lean reading
    stage audit/ties-reading =build/lean reading --ties
    in_lean lean
    # Each script builds what it imports, so a small folder is named.
    for run in lean/run/*.sh; do stage vectors/${run#*/} 'lake cargo make' played $run --vectors --script ${run##*/} Digest; done
    for run in lean/ties/test/{*-vectors,*run}.sh; do stage vectors/${run#*/*/} 'lake cargo rsync' played $run --ties --vectors --script ${run##*/} Refine/Maps; done
    stage controls/reading lake reading --controls
    stage controls/kit lake kit controls

    in_machine models models/erasure models/findings
    for p in $programs; do
        in_machine $p $p bridge/$p
        stage generated/$p "=build/$p gcc llvm-mc" printed generated $p
        stage tests/signs-$p "=build/$p gcc cargo" printed signs $p
        for part in full calls tools; do stage tests/$part-$p 'gcc clang cargo' tested tests-$part $p; done
    done
    stage generated/statements '=build/quorum-65 =build/quorum-87' machine statements
    stage vectors/standard '$ACVP $WYCHEPROOF $SHA3 cargo lake gcc' bash code/vectors.sh "${ACVP:-}" "${WYCHEPROOF:-}" "${SHA3:-}"
    stage tests/models '=build/quorum-65 gcc llvm-mc rustc lake' printed models
    stage tests/guards 'gcc @x86_64' guards
    stage records python3 stored
}
mutants() {
    stage build/lean lake both --build
    stage mutants/statements =build/lean env -C lean python3 run/mutants.py --jobs "$JOBS"
    stage mutants/proofs '=build/lean charon aeneas' python3 code/tools/mutants-short.py --jobs "$JOBS"
    stage mutants/crates cargo python3 code/tools/test-mutants-all.py run
    stage build/models lean machine build models/erasure models/findings
    stage mutants/models =build/models machine mutants models/erasure models/findings
    for p in $programs; do
        stage build/$p lean machine build $p bridge/$p
        stage mutants/$p =build/$p machine mutants $p bridge/$p
        stage mutants/code-$p 'gcc clang cargo' changed $p
    done
    stage records python3 stored
}
timing() {
    local group
    stage timing/crates cargo timed_crates
    stage build/calls 'gcc @x86_64' bash bench/ct/machine/build.sh "$WORK/ct-machine"
    for group in parts sign sign1 keygen caller batch reshare long; do
        stage timing/machine-$group =build/calls bash bench/ct/machine/run.sh "$WORK/ct-machine" "$WORK/timed/$group" $group
    done
}

check "$@"
