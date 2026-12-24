#!/bin/sh
# usage: sh run.sh   writes out/; needs sympy and Singular
. "$(dirname "$0")/../../keep.sh"
degrees() {
    for p in p384 p521; do echo "\$ degrees.py $p"; python3 ../../programs/degrees.py $p; done
    for p in 32003 31991; do echo "\$ degrees.sing $p"; Singular -q --random=1 -u $p ../../programs/degrees.sing | sed 's/  \[.*//'; done
}
keep degrees.txt degrees
! grep '^ *? ' out/degrees.txt || exit 1   # Singular reports an error on such a line and goes on
