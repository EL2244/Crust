#!/bin/sh
# usage: sh run.sh   writes out/; needs sympy and g++
. "$(dirname "$0")/../keep.sh"
python3 curves.py > /dev/null
for p in curve_models doubling_counts homogeneous_facts isogeny_five plane_facts squares step_cases triangle_round; do keep $p.txt python3 $p.py; done
if python3 isogeny_five.py wrong > /dev/null; then echo "isogeny_five.py accepts a wrong constant" >&2; exit 1; fi
keep no_four_squares.txt python3 no_four_squares.py 5 7
g++ -O3 -o $B/homog homogeneous_search.cpp
searches() {
    for a in "5 free 7" "5 a -3 7" "5 ab -3 1 7" "5 free 8 first" "5 a -3 8 first" "5 ab -3 1 8 first" "5 a 0 7 first" "11 a 0 6 first"; do echo "\$ ./homog $a"; $B/homog $a; done
}
keep homogeneous_search.txt searches
