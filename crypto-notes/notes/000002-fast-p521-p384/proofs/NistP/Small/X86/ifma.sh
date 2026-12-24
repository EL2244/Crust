#!/bin/bash
# ifma.sh: in the Lake directory, after Dump/dump.sh and text.py: cuts the bases of the IFMA fields out of machine.S, finds the ranges, and writes stages, certificates and lanes
[ -d $(dirname $0)/../../../.lake/packages ] || { echo "no .lake/packages: not a Lake directory with its packages" >&2; exit 1; }
set -e; export PATH=$PWD/.lake/build/bin:$PATH; d=NistP/Small; t=$(mktemp -d); all="ifma384 ifma521 ifma128384 ifma128521"
python3 $d/X86/turns.py $t; lake build smallx stagex > /dev/null      # first without the straight pieces
for k in 1 2; do
  for f in $all; do for v in 1 2; do for r in "0 1 2 3" "4 5 6 7 8" "9 10 11 12 13 14" "100 101 102" "200 201 400 401"; do echo $v ${f/rows/ifma} $f $r; done; done; done |
    xargs -P ${J:-8} -L1 sh -c 'v=$0; f=$1; g=$2; shift 2; TURNS='$t' PACE=$v smallx '$d'/X86/machine.S $f '$d'/Dump/$g.txt /dev/null "$@"' > $t.log
  for f in $all; do for v in 1 2; do for m in 6 8 9; do echo $v $f $m; done; done; done |      # the methods of fastp_init_with
    xargs -P ${J:-8} -L1 sh -c 'METHOD='$d'/Methods/$1-$2.txt TURNS='$t' PACE=$0 smallx '$d'/X86/machine.S $1 '$d'/Dump/$1.txt /dev/null 1 17' >> $t.log; ! grep ': step ' $t.log
  python3 $d/X86/turns.py $t $all && k=done || [ $? = 3 ]; lake build smallx > /dev/null; [ $k != done ] || break
done
for f in $all; do PACE=1 bash $d/X86/cut.sh $f 1 2 101; done
python3 $d/X86/ifma.py spans; cd $d/X86; python3 ifma.py; rm *.fn.pieces *.fn.links *.links.json
bash stages.sh ifma*.stages
