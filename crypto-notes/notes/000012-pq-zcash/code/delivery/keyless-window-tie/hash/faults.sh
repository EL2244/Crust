#!/bin/bash
# faults.sh : plants one fault at a time in a small window, and runs the circuits on it. Where a single constraint stands
# in the way, the run is repeated with that constraint deleted.
cd "$(dirname "$0")/.."; K=$PWD; S=$K/hash/shapes.txt; T=$(mktemp -d) || exit; cd "$T" || exit; printf 'net 1\nbranch 1\n' > reg.txt
[ -x $K/bin/compile-hooks ] || { echo "run build.sh first" >&2; exit 1; }
programs() { mkdir -p p$1; for p in B O X TW TN; do DEL=$1 $K/bin/compile-hooks $S test $p p$1/$p.pg > /dev/null || exit 1; done; }
programs -1
try() { # fault, deleted check, what it is
  FAULT=$1 $K/bin/window $S test . 0.05 0.1 > /dev/null 2>&1
  printf '%s: %s' "$3" "$($K/bin/seal $S test . p-1 check)"
  [ $2 = - ] || { programs $2; printf '; without check %s %s' $2 "$($K/bin/seal $S test . p$2 check)"; }
  echo
}
READ=1 $K/bin/window $S test . 0.05 0.1 2> /dev/null | grep '^read'
try none - 'honest window'
try omit - 'a bundle left out'
try reorder - 'two bundles swapped'
try invent - 'a spare unit that is not zero'
try invent-flagged - 'the same, flagged as used'
try byte - 'one bit of a body changed'
try path - 'a false path to the cap'
try lost-word - 'a word missing from Words'
try extra-surplus - 'an entry in the surplus that no action has'
try boundary - 'a boundary named at the next place'
try other-word - 'the word of the other epoch'
try first-word 14 'the first word in every action'
try tag - 'a false tag in Tags'
try false-tag 22 'a false tag in Tags and in the filter'
try overlap-run - 'rows of two runs that do not overlap'
try overlap 21 'rows of one run that do not overlap'
try skip-memo 6 'half of a memo left out'
try skip-root 10 'a whole memo left out'
try chunk 17 'two words of a memo out of place'
try ghost 4 'a stamp that the block does not have'
try foreign 1 'a memo of another version listed'
try count 11 'a memo filed with two groups too few'
try carry 2 'the same, with false carries'
try unfiled 12 'a memo of the right length not filed'
try untagged 15 'a memo of the right version not listed'
try entries 16 'the last entries of a memo left out'
try root 19 'a false leaf path, under a root with counter 0'
try leaf-index 18 'the path of another leaf'
try first-row 20 'first boundary not at row 0'
try wide-open 9 'a bundle with wide actions that shares its row'
try wide-shared 8 'the same, behind another bundle'
rm -rf "$T"
