#!/bin/bash
# tapes.sh MOULIN OUT MODE ROWS GROUP...: runs the rows of tests/all.sh that match ROWS on a marked copy of the printed C.
# It leaves in OUT/calls one tape for each printed program, NAME.tape, with the lines of the binary in NAME.lines, and calls of procedures with the answers of Rust in procedures.
# OUT is the folder of all.sh, whose other builds and traces are used.
set -e; K=$(dirname "$(realpath "$0")"); M=$1; O=$2; C=${O:?}/calls; rm -rf "$C"; mkdir -p "$C/raw" "$C/run/log"; cd "$C"; ulimit -S -s 1000000
for g in $M/gen*; do n=${g##*/}; [ -d $g/c ] && python3 $K/mark.py $g/c marked/$n/c && cp -r $g/rust marked/$n || python3 $K/mark.py $g marked/$n; done
CORE=marked/gen-phase BATCHCOORD=marked/gen-batch bash $M/tests/build.sh run/c marked/gen; touch run/log/c.done
for f in b t c-rust c-asan c-clang3 other traces log/{b,t,rust,clang,other}.done; do [ ! -e $O/$f ] || ln -s $O/$f run/$f; done
cd run; [ -d traces ] || ROWS=selftest bash $M/tests/all.sh . $3 reference; TAPE=../raw/first TAPE_TO=../known python3 $M/tests/replay.py c $(bash $K/short.sh); cd ..
TAPE=$C/raw/checks PRINT=$C/marked/gen-caller python3 $K/../caller/checks.py $M run/checks 12000 gcc
export TAPE_FROM=$C/known; [ -d marked/gen-phase ] || TAPE=raw/judge KAP=2 STEP=8 RACE=1 python3 $M/tests/judge.py run/c > run/judge &      # for chained Moulin, at its short size
judge=$!; TAPE=$C/raw/lengths python3 $K/../lengths.py $M run/c > run/lengths &
PRINTS=$C/marked TAPES=$C/raw ROWS=$4 bash $M/tests/all.sh run $3 "${@:5}"; wait $judge; wait $!; unset TAPE_FROM
# thin NAME PRINT LETTER: short tapes in turn, then what long ones add, then changed calls
sorted() { cksum "$@" | sort -k2n -k1n | cut -d' ' -f3; }
thin() { mkdir -p $1/long; bash $K/build.sh c $2 $1/marked; bash $K/build.sh binary $M/binary/$1/$A $1/binary
  TAPE=$1/1 TAPE_TO=$1/known $1/marked $(sorted $(find raw -name "*-$3-*" -size -30M -o -name first-$3-0)); export TAPE_FROM=$1/known
  find raw -name "*-$3-*" -size +29M ! -name 'first*' | xargs -P ${JOBS:-8} -I{} sh -c 'TAPE=$0/long/$(basename {}) $0/marked {}' $1
  export TAPE_TO=$1/known; TAPE=$1/2 $1/marked $(sorted $1/long/*); LIST=$1/list CHANGE=40 TAPE=$1/3 $1/marked $1/[12]-*; CHANGE=200 TAPE=$1/4 $1/marked $1/3-*
  cat $1/[1-4]-* > $1.tape; $1/binary $1.tape > $1.lines; }
for x in gen/c:j gen-phase:r gen-batch:l gen-caller:c; do p=${x%:*}; [ ! -d marked/$p ] || { thin ${p%/c} marked/$p ${x#*:} > /dev/null & all="$all $!"; }; done; for x in $all; do wait $x; done
gcc -O2 -w -fno-stack-protector -Imarked/gen/c $K/vary.c -o vary; bash $K/../build.sh $M/gen drivers rust-checked; { cat */list | ./vary; python3 $K/borders.py $M; } | python3 $K/answers.py keep drivers/rust-checked > procedures
rm -r known-* vary */; wc -l *.lines procedures
