#!/bin/bash
# build.sh MATHLIB OUT : checks and compiles the Lean modules under the test, and links the drivers into OUT/bin
H=$(cd "$(dirname "$0")"; pwd)
python3 $H/build.py $1 $2 $3 $H/{Test,Verify,Rounds,Circuits,History,Shapes}.lean
