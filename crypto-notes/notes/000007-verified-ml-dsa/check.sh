#!/usr/bin/env bash
# ./check.sh quick      the short tests of the code, vectors and stored records
# ./check.sh one        a signature under a generated key verifies (ML-DSA-65), from source
# ./check.sh full       quick, then all tests of the code, all proofs, generated files, calls on the processor model and reductions
# ./check.sh mutants    changes of the code, the definitions and the models against the tests and proofs
# ./check.sh timing     timing tests on this processor
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release, NIST the files of NIST
# and Wycheproof, OSSL and BC_JAR the libraries to compare with (code/tests/README.md). REQUIREMENTS.md lists what each level needs. Lean builds go to lean/build.
# PASSED names a folder in which the stage kernels keeps what has passed.
for path in LEAN435 NIST BC_JAR PASSED; do [[ -z ${!path:-} ]] || export $path="$(realpath "${!path}")"; done
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
three=../000003-fast-mlkem-mldsa/vectors

at() { (cd "$1" && shift && "$@"); }
counted() { "$@" | sed 's/^/COUNT /'; }
# sets COMMAND...: the command for the three parameter sets side by side, with the set for @.
sets() {
    local s failed=0 jobs=()
    for s in 44 65 87; do JOBS=$(((JOBS + 2) / 3)) "${@//@/$s}" > "$logs/set-$s" & jobs+=($!); done
    for s in "${jobs[@]}"; do wait "$s" || failed=1; done
    cat "$logs"/set-{44,65,87}
    return $failed
}
code() { env -u ONLY bash code/tests/run.sh "$logs/tests" "$@"; }
build() { at lean python3 tools/build.py build "$@"; }
transcription() { counted sets sh lean/tools/vectors.sh @ lean/build/vectors-@ "$@"; }
odd() { SET=$1 python3 code/tests/oracles.py lines > lean/build/odd-$1.txt; }
vectors() {
    mkdir -p lean/build && sets odd @
    transcription $three/{edge,cavp}_sha3.txt $three/{acvp,edge,rare}_dsa.txt code/tests/ct0.txt $three/wycheproof_dsa.txt lean/build/odd-@.txt
}
nist() {
    python3 $three/convert.py "$NIST" "$logs/nist"
    for file in acvp_dsa wycheproof_dsa; do transcription "$logs/nist/$file.txt"; done
    counted sh lean/tools/vectors.sh 65 lean/build/vectors-65 "$logs/nist/cavp_sha3.txt"
}
others() {
    code stock ct0 many
    [[ -x $logs/tests/stock/go ]] || echo 'SKIP needs Go 1.27'
}
leaks() {
    bash bench/ct/build.sh "$logs/ct"
    python3 bench/ct/same.py "$logs/ct"
    bash bench/ct/taint.sh "$logs/ct" valgrind scan $([[ $(uname -m) != x86_64 ]] || echo steptaint)
}
models() { RESULTS=$logs/models.txt counted bash lean/models/run.sh lean/build/models "$@"; }

# changed NAME OPTION...: changes of Lean definitions. KEPT names a folder that keeps the verdicts between runs.
changed() { proofs "${@:2}" --memory 6 ${KEPT:+--keep-limits --resume "$KEPT/$1"} ${RECORD:+--record results/mutants-lean-$1.txt}; }
each() { printf -- "$1 %s " "${@:2}"; }
fips() {
    LEAN_BACKTRACE=0 changed fips-$1 --claims fips.txt --part $1 mutate --lists fips $(each --only Fips.{Keccak,Parts,Expand,Verify,Sign} OnLists.{Base,Dsa} Keccak.Bytes) --only '*:MlDsa.xof' --only '*:MlDsa.Chunk.bytes' \
        "${@:2}" --strict --time 2 --vectors "sh tools/vectors.sh $1 build/vectors-$1" \
        $(each --reads lean/tools/vectors.sh code/tests/oracles.py code/tests/ct0.txt code/ref $three/{{edge,cavp}_sha3,{acvp,edge,rare,wycheproof}_dsa}.txt)
}
language() {
    changed language --claims lang.txt --part language mutate --lists language --sample 300 --vectors 'CCS=clang sh tools/exprs.sh' $(each --reads lean/tools/{Exprs.lean,Stmts.lean,exprs.sh}) \
        $(each --only Lang.{Sem,Syntax,Base,EraseDef,EraseTree,Eval,Trace,StepsDef,StepsErasedDef,CDef,CStmt,CTo,CToStmt,HeapDef,LinkDef,OverDef,Wf})
}
specification() {
    changed specification --part 65 mutate --sample 100 $(each --only Signer.Spec Leaky.{Spec,View} Fips.{Poly,Use,Keys,Ball} \
        Ring.{Base,Bounds,Fp,Negacyclic,Primes,Slots} Statement Reveals)
}
games() {
    changed games --part 65 mutate --sample 200 --only 'Basic.*' --only 'Game.*' --only 'Orc.*' $(each --only Challenge Params Rejected.Statement Ring.Real \
        Base.{Dist,Prog} Prob.{ROM,Reads,ReadsFacts} Problems.{Cut,Defs,Env,Laws,Solve.StmOf,Types} Complete.{Stmt,PermStmt} \
        Quant.{CallsDef,CellsDef,Complex,Count.Base,Count.Stmt,Model,PolyDef,Q.Closed,Real.Cplx,Real.Defs,Real.Link,SimDef,Stmt,SubstDef,Tower,Usual,Wise} \
        Signer.{AloneDef,ComplexDef,CoreDef,Game,LazyDef,LazyLevel,Mid,OnceDef,RedDef,StandardDef,Stmt,TableLevel,TablesDef} Sponge.{Def,Machine,SignerStmt} \
        Target.{ComplexDef,Counted,DirectDef,DirectStmt,PlantDef,RedDef,ShuffleLevel,SignerStmt,Std,Still,Swap})
}
written() { changed written --part 65 mutate --sample 0 | tee "$logs/written"; grep -q "^PASS mutate: $(grep -v '^#' lean/mutants.txt | cut -f2 | sort -u | grep -c .) of .*: [0-9]* vector, [0-9]* witness;" "$logs/written"; }
stored() { records mutants-{shell,validator,{c,x64,a64}-{44,65,87},lean-{fips-{44,65,87},specification,games,language,written}}; }

quick() {
    stage text python3 text
    stage generated/terms python3 same code/tools/terms.txt python3 code/tools/terms.py
    stage generated/sizes python3 python3 code/tests/sizes.py
    stage tests/code 'gcc make python3' code same clean shell
    stage vectors/code 'gcc make python3' code vectors
    stage generated/tables python3 same bench/tables.txt at bench python3 tables.py
    stage generated/timing python3 same bench/ct/results/table.md python3 ../../tools/ct/table.py bench/ct/results/cells.csv
    stage records python3 stored
}
one() {
    stage build 'lean python3' counted build --sets 65 --only OnProgram.Refine
    stage audit =build proofs --claims one.txt --part one audit
    stage replay =build proofs --claims one.txt replay
}
full() {
    quick
    stage tests/reference python3 code ref oracles api
    stage tests/others 'python3 go $OSSL $BC_JAR' others
    stage tests/landing 'gcc clang' bash code/tests/guards.sh "$logs/tests"
    stage vectors/code-nist '$NIST' code nist
    stage sanitize clang code builds
    stage fuzz 'clang $OSSL' code fuzz
    stage taint 'valgrind clang' leaks
    stage build 'lean python3' counted build
    stage build/bridge =build sets sh lean/bridge/build.sh lean/build @
    for name in audit basis lock; do stage $name =build/bridge proofs $name; done
    stage audit/built =build/bridge proofs built
    stage audit/reductions =build counted build reduce
    stage generated/code '=build cc llvm-mc' counted build images
    stage generated/text '=generated/code clang' python3 lean/tools/parse.py lean/build
    stage generated/probes llvm-mc python3 lean/tools/probes.py
    stage generated/lines =build same lean/lines.txt at lean python3 tools/lines.py
    stage vectors/lean lean vectors
    stage tests/expressions '=build gcc clang' counted sh lean/tools/exprs.sh lean/build
    stage vectors/lean-nist 'lean $NIST' nist
    stage tests/models 'lean cc llvm-mc' models calls forms
    stage tests/leakage =build counted sets sh lean/tools/cost.sh lean/build @
    stage tests/reductions =build counted sets sh lean/tools/reduce.sh @ lean/build leaky x64 a64
    stage controls =build proofs controls
    stage controls/note '=build/bridge cc llvm-mc' python3 lean/tools/controls.py lean/build
    stage replay =build/bridge counted proofs replay
    stage kernels '=build/bridge $LEAN435' counted proofs kernels ${PASSED:+--passed "$PASSED"}
}
mutants() {
    local binary=x64
    [[ $(uname -m) == x86_64 ]] || binary=a64
    for set in shell c-{44,65,87} $binary-{44,65,87}; do stage mutants/$set 'gcc make python3' mutate $set; done
    stage build 'lean python3' counted build
    stage build/bridge =build sets sh lean/bridge/build.sh lean/build @
    stage vectors/lean lean vectors
    stage mutants/validator =build bash -c 'ulimit -s 1000000 && python3 code/tests/refuse.py'
    stage mutants/fips-65 '=build/bridge =vectors/lean' fips 65
    for s in 44 87; do stage mutants/fips-$s '=build/bridge =vectors/lean' fips $s --sample 200; done
    stage mutants/specification =build/bridge specification
    stage mutants/games =build/bridge games
    stage mutants/language '=build clang' language
    stage mutants/written =build/bridge written
    stage mutants/models 'lean cc llvm-mc' models plants shows
    stage records python3 stored
}
timing() {
    stage build/timing 'gcc clang' bash bench/ct/build.sh "$logs/ct"
    for group in short long sets entries gcc clang compiled; do stage timing/$group =build/timing counted bash bench/ct/time.sh "$logs/ct" "$logs/times" $group; done
}

covers=(. '!*results*.txt' '!*survivors*.txt' '!lean/claims.lock' '!lean/lines.txt' '!lean/mutants.txt' '!lean/tools/*.txt' '!code/tools/*.txt')      # outputs and lists of mutants
check "$@"
