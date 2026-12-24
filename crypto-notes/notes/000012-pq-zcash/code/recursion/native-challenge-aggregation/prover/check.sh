#!/bin/sh
# Sizes, counts and verdicts of the five programs.
run() { p=$1; shift; cargo run -q --release --bin "$p" -- "$@" 2>/dev/null; }
LEAF=11,50,1,1,6,12,50,0,4,12,30,0; GRIND=20,0,0,0,0,0,0,20,0,20
run capacity
run single $LEAF $GRIND
run aggregate $LEAF $GRIND 15,50,1,0,6,13,88,20,4,13,41,20,4,12,28,20 16 negative
run view_rank 8,50,1,1,6,10,8,0,2,9,8,0
run spec_check $LEAF $GRIND
