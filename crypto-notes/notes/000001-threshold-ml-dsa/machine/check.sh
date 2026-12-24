#!/bin/bash
# check.sh STAGE WORK [FOLDER...]: one stage of ../check.sh on the named folders, or on all. WORK is a folder outside this tree, which the stages share.
#   build                            the proofs, from source
#   audit basis lock replay kernels  tools/lean on this build; kernels needs LEAN435
#   mutants                          changed definitions and statements, against the proofs of this build
#   generated                        printed code and binaries against the programs and theorems
#   signs                            printed code and binaries sign, and a stock verifier judges
#   statements                       the texts in statements/ against the builds of quorum-65 and quorum-87, and the counts that the pages quote
#   models                           the instructions of the binaries on the model and on this processor, and a whole call on the build of quorum-65
#   tests-quick                      the short tests of the programs, on printed code and on the binaries for this processor
#   tests-full tests-calls tests-tools  the three parts of the full tests
# JOBS: processes (all cores). The exit code is 0 if the stage passed.
H=$(dirname "$(realpath "$0")"); (($# > 1)) && mkdir -p "$2" || { sed -n '2,12p' "$0"; exit 2; }
stage=$1 W=$(realpath "$2") bad=0; shift 2; cd "$H/.." && set -f || exit 2
export MATHLIB=$(set +f; printf %s: $H/../lean/.lake/packages/*/.lake/build/lib/lean) WORK=$W JOBS=${JOBS:-$(nproc)} LEANROOT=${LEANROOT:-$(cd "$H" && lean --print-prefix)}
FOLDERS=${*:-$(sed -n 's/^part \([^ ]*\) .*/\1/p' $H/claims.txt)}
PARTS=$(for f; do echo --part $f; done)
build() { for f in $FOLDERS; do python3 -B $H/build.py $H/$f $W --jobs $JOBS "$@" || bad=1; done; }
kit() { SCANS=$W/scans SIZE=5000 HEAVY=${HEAVY:-$((JOBS / 2))} PATH=$LEANROOT/bin:$PATH python3 -B $H/../../../tools/lean/check.py -C $H $PARTS "$@"; }   # SIZE: each program loads whole
# mutate NAME PARTS OPTION...: with RECORD set, the verdicts are stored as results/mutants-machine-NAME.txt
mutate() { PARTS=$(printf -- '--part %s ' $2); kit mutate "${@:3}" --resume $W/mutants-$1.txt ${RECORD:+--record results/mutants-machine-$1.txt} || bad=1; }
STATED='Moulin.Game Moulin.*Stmt Moulin.Clock* Moulin.Hidden Moulin.Heard Moulin.Aligned Moulin.Kem Adaptive*.*Stmt MoulinBinary.*Stmt MoulinBinary.Keep MoulinBinary.Shown
  MoulinBinary.Binaries Steps*.Play Steps*.*Stmt Steps.Kept Steps.KeptAll Sponge.Machine Sponge.Def Sponge.OKemFips203 SpongeEnd.Keep Fips.*
  Model.Sign.Encode Caller.Base Caller.Stmt Caller.Served Caller.Fronts Caller.Binds'
SHARED='Machine.* Processor.Events Processor.Call Processor.Stmt Processor.Game Processor.Feed Processor.Tr Processor.Image MoulinBinary.Time Kem.Fips203 OnLists.* Keccak.Bytes'
# stated FOLDER: the patterns of STATED that name a module of the folder
stated() { for p in $STATED; do for d in $1 shared/all shared/${1%-*}; do ! compgen -G "$H/$d/lean/${p//.//}.lean" > /dev/null || { echo --only $p; break; }; done; done; }
new() { rm -rf "${W:?}/$1" && echo $W/$1 || kill $$; }
case $stage in
  build) build;;
  generated) build --generated;;
  signs) build --run;;
  audit) kit audit built; exit;;
  basis|lock) kit $stage; exit;;
  replay) kit replay --passed $W/replayed; exit;;
  kernels) LEAN_PATH=$MATHLIB THREADS=1 SLICE=${SLICE:-40e6} kit kernels --slices --split-numerals --passed $W/passed; exit;;
  mutants) for f in $FOLDERS; do case $f in
      bridge/quorum-65) mutate bridge $f --sample 60 --only 'Bridge.*'; mutate planted $f --sample 0;;
      bridge/*) ;;
      *) mutate ${f#models/} $f --sample 100 $([ $f != ${f#models/} ] || stated $f)
        [ $f != chained-65 ] || mutate shared $f --sample 40 $(printf -- '--only %s ' $SHARED);;
    esac; done;;
  statements) cp -r $H/statements $(new statements) && bash $W/statements/all.sh $W/quorum-65 $W/quorum-87 && diff -r $H/statements $W/statements || bad=1
    python3 -B $H/statements/quoted.py || bad=1;;
  models) python3 -B $H/model-tests/run.py $H $(new model-tests) || bad=1
    bash $H/model-tests/whole.sh $W/quorum-65 $(new whole) | diff - $H/model-tests/whole.out || bad=1;;
  tests-*) mode=full groups=
    case $stage in
      tests-quick) mode=quick;;
      tests-full) groups='runs reference changed units parties coordinator ports rates holes leakage';;
      tests-calls) groups=calls;;
      tests-tools) groups='tools times';;
      *) exit 2;;
    esac
    for f in $FOLDERS; do [ ! -d $H/$f/moulin ] || bash $H/$f/moulin/tests/all.sh $(new $stage-$f) $mode $groups || bad=1; done;;
  *) exit 2;;
esac
exit $bad
