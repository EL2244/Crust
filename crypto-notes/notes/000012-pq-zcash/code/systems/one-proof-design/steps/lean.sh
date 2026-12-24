#!/bin/bash
# lean.sh DIR : runs Lean's own tests of the formats on the folder that ../run.sh has filled. It also prints the table of shapes again and compares it with LevelTable.lean. Needs the set-up of lean/README.md.
set -e; W=$(realpath "$1"); cd "$(dirname "$0")"; H=$PWD; ulimit -s 65536
T=$(mktemp -d); cp $W/*.pg $W/*.fm $W/*.kf $W/*.check $W/*.pads $W/reg.txt $W/prog $W/prog.cov $T
(cd "$T"; PYTHONPATH=$H python3 -c "from history import setup; setup('(1,128,21,13)(4,7,21,13)')")
cd ../../../../lean; D=systems/one-proof-design
N="cut4 cut16 product merge16 merge256 list join class1 class2 class3 class4 universal block cover link history"
python3 build.py --exe $D/Run.lean $T $N > $H/lean.out
# the first batch, over a wallet verifier that names one call more than a slot holds (64 * 9)
mkdir $T/m; cp $T/prog $T/prog.cov $T/*.kf $T/m; printf '\x41\x02' | dd of=$T/m/prog conv=notrunc status=none
echo "mutant of the wallet verifier, 577 calls: $(python3 build.py --exe $D/Run.lean $T/m 2> /dev/null | head -1 | cut -d';' -f1)" >> $H/lean.out
python3 build.py --exe $D/Run.lean table $T $N > $T/table; cmp $T/table $D/LevelTable.lean; rm -r "$T"
