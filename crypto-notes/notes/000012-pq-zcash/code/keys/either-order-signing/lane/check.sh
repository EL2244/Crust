#!/bin/bash
# check.sh WORK MATHLIB OUT : runs okM on both circuit files, and on altered ones. Run run.sh first. Output: check.out
# MATHLIB is a Lake project with Mathlib built, and OUT a folder for the compiled Lean. A check takes up to eight minutes and 35 GB, and two run at a time.
set -eo pipefail; F=$(realpath $1/files); M=$(realpath $2); O=$(realpath $3); cd "$(dirname "$0")"; H=$PWD; ulimit -s 1000000
python3 ../../../systems/proof-tower-machine-checks/build.py $M $O --unit systems/proof-tower-machine-checks,recursion/graded-proof-towers $SKIP_PROOFS Check.lean > /dev/null
run() { # scheme, name, alteration
  local d=$H/work/check/$1.${3%=*}${3#*=}; mkdir -p $d; env $3 python3 files.py $F work/$1/slot $d > /dev/null
  echo "$1, $2: $(cd "$d"; $O/bin/check image . 2> /dev/null)" > $d/verdict; rm -f "$d/image"; }
run one "as built" A=1 & run many "as built" A=1 & wait
run one "the lane's check on its rounds left out" SKIP=round & run many "the lane's check on the instances left out" SKIP=instances & wait
run one "a check of the batch's verifier left out" DEL=22 & run many "two lanes swapped in the verifier" SKIP=map & wait
run one "too few grinding bits for the point" SKIP=grinding & run one "the even half cut to one constraint" CUT=1 & wait
cat work/check/{one.A1,many.A1,one.SKIPround,many.SKIPinstances,one.DEL22,many.SKIPmap,one.SKIPgrinding,one.CUT1}/verdict | tee check.out
