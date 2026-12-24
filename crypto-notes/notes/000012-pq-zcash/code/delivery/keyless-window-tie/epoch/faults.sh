#!/bin/bash
# faults.sh : honest proofs of K on two small shapes and several sizes, one fault at a time, flipped bits, and faults
# in the clear data. DEL deletes a check.
cd "$(dirname "$0")" || exit 1
[ -x bin/epoch ] && [ -x bin/box-check ] || { echo "run build.sh first" >&2; exit 1; }
T=$(mktemp -d) || exit 1
run() { bin/epoch "$@" 2> /dev/null | tail -1; }
for n in 770 3071 3072 5000 6143; do run test $n "$T"; bin/box-check "$T" 1 4 2048; done
for n in 3500 9000 12287; do run test2 $n "$T"; bin/box-check "$T" 2 4 3584; done
try() { printf '%s: %s\n' "$2" "$(run test 5000 "$T" $1 | cut -d: -f2)"; }
try word 'a word changed in a leaf'
try node 'a node changed in its parent'
try padding 'padding changed in a leaf past the end'
try dead-node 'a node past the end that is not 0'
try unused 'an unused place in the numbering that is not 0'
try size 'the size lowered by three'
try other-tree 'another tree under the true cap'
DEL=30 try other-tree '  without the test of a round'
try values 'the same, made up for in the sums of values'
DEL=33 try values '  without the claims on these sums'
try carried 'the same, carried down the rounds to the inputs'
DEL=22 try carried '  without the last test of the opening'
try shifted-top 'the same, made up for in the input of node 0'
try share 'a false share'
DEL=31 try share '  without the claims on shares'
try prefix 'a false sum of prefixes'
DEL=22 try prefix '  without the last test of the opening'
run test 5000 "$T" flips
bin/epoch test 5001 "$T" clear 2> /dev/null | tail -7
rm -rf "$T"
