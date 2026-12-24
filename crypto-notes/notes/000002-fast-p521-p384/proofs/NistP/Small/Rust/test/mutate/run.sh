#!/bin/bash
# run.sh WORK CORPUS: mutants of Check/Llvm and Edge/Core against the tests here and the corpus of ../differ.sh.
# It writes mutants.txt and fails if a mutant is alive without a class in judged.txt.  About an hour with JOBS=56; lean, leanc, gcc and clang on PATH.
set -e; t=$(dirname $(realpath $0)); w=$1; mkdir -p $w; cp $t/../../../../../lean-toolchain $w; python3 $t/mutate.py $w base; SAMPLE=40 python3 $t/corpus.py $w $2
for x in Core means; do python3 $t/mutate.py $w $x; done
rm -f $w/Llvm.txt; ALIVE=1 python3 $t/mutate.py $w Llvm; SAMPLE=4 python3 $t/corpus.py $w $2; ALIVE=1 python3 $t/mutate.py $w Llvm
python3 $t/record.py $w/{Llvm,Core,means}.txt > $t/mutants.txt
