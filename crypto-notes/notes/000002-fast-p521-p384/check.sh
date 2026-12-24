#!/usr/bin/env bash
# ./check.sh quick    without Lean: links and figures of the text, generated formula and layout files, tests of the C implementation
# ./check.sh one      one theorem from source, the doubling in seven multiplications
# ./check.sh full     quick, then the other checks of C and Rust, a comparison with AWS-LC, the Go implementation, the example, the vectors, the experiments, the programs behind the text, the formulas, all proofs and the processor model against this processor
# ./check.sh mutants  after full: faults injected into code, proofs, models, formulas, the example, the experiments on verification and the taint tracker, which have to be refused
# ./check.sh timing   secrets followed instruction by instruction in C and Rust, what calls and signals leave, then the timing test with its controls on C and Rust as detected and one backend of Go, on the CPUs that CPUS names (1,2,3,4)
# The last line is PASS, FAIL or INCOMPLETE (a tool is missing, a part was skipped on this processor, a limit was hit, or a timing verdict is open).
# REQUIREMENTS.md lists the tools, and SOUNDNESS.md (Running the checks) the costs. JOBS sets the number of processes.
cd "$(dirname "$0")" || exit 1
sh code/parts/join.sh || exit 1
export JOBS=${JOBS:-$(nproc)} PYTHONDONTWRITEBYTECODE=1
failed=0 open=0
other='SKIPPED, for AArch64| a64 SKIPPED|no aarch64'      # tests of the other architecture's code do not count as skipped
[ "$(uname -m)" = x86_64 ] || other='SKIPPED, for x86-64| x86 SKIPPED|SKIPPED: PACE|no (x86_64|avx|bmi|gfni|fma)'
step() {      # step FOLDER COMMAND..
    local log status left; log=$(mktemp) || exit 1
    (cd "$1" && shift && "$@") > "$log" 2>&1; status=$?
    left=$(grep -E 'SKIPPED|^ *skipped[,:] needs|left out, no |^open: ' "$log" | grep -vE "$other" | sort -u)
    [ $status = 0 ] || ! tail -n 5 "$log" | grep -qE 'Error 127|not found$|no such command|is not installed|^INCOMPLETE' || status=127
    case $status in
    0) if [ -n "$left" ]; then echo "partly  $1: ${*:2}"; head -n 20 <<< "$left"; open=1; else echo "ok      $1: ${*:2}"; fi;;
    77|124|127|137) echo "no end  $1: ${*:2}"; tail -n 5 "$log"; open=1;;
    *) echo "FAILED  $1: ${*:2}"; tail -n 20 "$log"; failed=1;;
    esac
    rm -f "$log"
}
on() {      # on FEATURES FOLDER COMMAND..: a step that needs one of these words of /proc/cpuinfo
    if grep -qwE "$1" /proc/cpuinfo; then shift; step "$@"; else step "$2" echo "skipped, needs $1: ${*:3}"; fi
}
quick() {
    step map python3 check.py
    step map python3 links.py
    step bench python3 appendix_tables.py
    step formulas python3 tools/gen_all.py --check
    step proofs python3 tools-schedule/regen.py --check
    step code/small make check
}
experiments() {      # in bench/ablations: the tests of all forms, with one short timing run where a script has no step for tests alone; nothing stored is written
    local t; t=$(mktemp -d) || exit 1; export RESULTS=$t/results PROCESSES=1 ROUNDS=2 RUNS=1 WINDOW=0
    try() { on "$1" bench/ablations env OUT="$t/$2" WORK="$t/$2" sh "$2/run.sh" "${@:3}"; }
    any='lm|asimd' ifma=avx512ifma
    try $any catalogue test
    try $any methods
    try $any double-base here test steps
    try $any multiples here test
    try $any orders here build
    try $any eight here
    try $any verification here further chosen chains roots schnorr
    if [ "$(uname -m)" = x86_64 ]; then
        try $any programs here
        try $any layouts here check
        try $any layouts here
        try $ifma tables here
        try $ifma shapes here build
        try $ifma divsteps ice-lake
        try $ifma routines here
        try adx scalar here test
        ONLY=mul SEEDS=1 SCALE=0.004 try adx scalar here write search whole
        on $ifma bench/ablations/vector python3 run.py here --work "$t/vector" --steps write
        on $ifma bench/ablations/search python3 test.py
        step bench/uarch sh lint_small.sh
    else
        step bench/tuning/arm sh run.sh here 0
    fi
    unset RESULTS PROCESSES ROUNDS RUNS WINDOW; rm -r "$t"
}
timed() {      # in bench/ct: no row may differ; controls that do not behave as expected leave the verdict open on this host
    local out rows last; out=$(mktemp -d) || exit 1; rows=$(bash narrow.sh "$out" "${CPUS:-1,2,3,4}" none "$1" 2>&1); last=$(tail -n 1 "$out/none.$1.log"); rm -r "$out"; echo "$rows"
    grep -qE ',"?(pass|open|noisy|differs)' <<< "$rows" && ! grep -qE 'failed|Traceback' <<< "$rows" || return 1
    case $1:$last in control:PASS) return;; control:*) echo "open: $last"; return;; esac
    if [ "$1" = go:control ]; then sed -n 's/^controls that/open: &/p' <<< "$rows"; return; fi
    grep -E ',"?(open|noisy|no classes)|finer test flagged' <<< "$rows" | sed 's/^/open: /'
    ! grep -qE ',"?differs' <<< "$rows" && [ "${last%% *}" != FAIL ]
}
case ${1:-} in
quick) quick;;
one)
    step proofs bash tools-aeneas/library.sh
    step proofs lake exe cache get
    step proofs lake build NistP.Formulas.Doubling.DblTangent4m3s;;
full)
    quick
    for t in gen combs layouts methods taint trapv options stacks sanitize switches arm cpus macho targets bytes rust rust-{combs,taint,bti,apple,targets,long} miri miri-long kani; do
        step code/small make check-$t; done
    [ "$(uname -m)" != x86_64 ] || step code/small make check-rust-cpus
    on 'avx512ifma|asimd' code/small make check-plain
    on 'avx512ifma|0xd4f' code/small make check-coverage      # 0xd4f is Neoverse V2
    on 'avx512ifma|sve2' code/small make check-rust-cover
    step code/small make fuzz
    step bench sh -c 'make -s aws-lc.so && bash differential/run.sh 60'
    step go go test -timeout 30m ./...
    step go sh testdata/modes.sh
    step examples/schnorr make check taint
    step vectors python3 gen_edge.py --check
    experiments
    step writeup/arguments sh check.sh
    step proofs bash tools-aeneas/library.sh
    step proofs lake exe cache get
    on avx512ifma proofs bash tools-machine/verify.sh
    grep -qw avx512ifma /proc/cpuinfo || for s in build replay aeneas audit vectors; do step proofs bash tools-machine/verify.sh $s; done
    on avx512f code/small make check-cosim
    step formulas bash tools/verify.sh
    step proofs python3 tools-schedule/selftest.py
    step ../000015-processor-model bash check.sh quick
    step proofs/tools-linked bash -c 'keep=$(< results.txt); J=$JOBS bash all.sh here 5; s=$?; echo "$keep" > results.txt; exit $s'      # the model beside linked code, a twentieth of the stored run
    [ "$(uname -m)" != x86_64 ] || on avx512ifma proofs/tools-machine/fuzz bash -c 'w=$(mktemp -d); RECORD=$w/record bash all.sh $w/work; s=$?; rm -rf "$w"; exit $s'
    step ../000015-processor-model env JOBS=2 bash lean/sail/check.sh models build
    step proofs env JOBS=2 bash sail/check.sh build report replay;;
mutants)
    step proofs bash tools-machine/controls.sh
    step proofs env JOBS=2 bash sail/check.sh mutants
    step formulas python3 tools/test_tools.py
    step formulas python3 tools/test_compare.py
    step examples/schnorr make faults
    step bench/ablations/verification sh faults.sh
    if grep -qw avx512ifma /proc/cpuinfo; then
        step bench/ct/steptaint env WORKERS="$JOBS" sh run.sh build
        step bench/ct/steptaint env WORKERS="$JOBS" bash small.sh build
        step bench/ct/steptaint sh -c 'python3 mutants.py build && python3 mutants.py build run'
    else
        step bench/ct/steptaint echo 'skipped, needs AVX-512 IFMA'
    fi;;
timing)
    case $(grep -m1 -owE 'avx512ifma|asimd' /proc/cpuinfo) in
    avx512ifma) backend=ifma;;
    asimd) backend=neon;;
    *) backend=avx2;;
    esac
    step code/small make check-steps check-trace check-rust-steps
    step bench/ct/scan env -u CPUS bash signals.sh build "$JOBS"
    step bench/ct/scan bash scan.sh build 2 "$JOBS"
    step ../../tools/ct sh -c 'python3 simulate.py && python3 simulate.py coarse'
    step bench/ct sh -c 'python3 comb.py && python3 routines.py && python3 solved.py'
    step bench/ct make -s all go-links
    step bench/ct python3 controls.py "${CPUS:-1,2,3,4}" build/0/ctgo
    for b in control go:control gcc:selected rustc:selected go:$backend; do step bench/ct timed $b; done;;
*) sed -n '2,8s/^# //p' "$0"; exit 2;;
esac
[ $failed = 0 ] || { echo FAIL; exit 1; }
[ $open = 0 ] || { echo INCOMPLETE; exit 3; }
echo PASS
