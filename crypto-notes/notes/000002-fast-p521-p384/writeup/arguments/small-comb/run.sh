#!/bin/sh
# usage: sh run.sh   writes out/
. "$(dirname "$0")/../../keep.sh"
S=../../../code/small
${CC:-cc} -O1 -std=c99 -D_DEFAULT_SOURCE -DFASTP_NO_ASM -DFIXED= -I$S/c -o $B/programs $S/tests/programs.c $(ls $S/c/*.c | grep -v curve.c)
$B/programs 0 list > $B/listing
keep counts.txt python3 counts.py $B/listing
keep steps.txt python3 steps.py
