#!/bin/sh
# writes every .out file of this folder
cd "$(dirname "$0")" || exit 1
export PYTHONHASHSEED=0
(for s in 1 2 3 4; do python3 stateful.py none $s 60 4000; done; for m in low nodrop small; do python3 stateful.py $m 9 60 1500; done) > stateful.out
(for s in 11 12 13 14; do python3 no_key_cycle.py none 150 $s; done; for m in nodrop nomask norule noweight usedonly; do python3 no_key_cycle.py $m 150 9; done) > no_key_cycle.out
(python3 anchors.py 1 40; for m in nocopy low; do echo "control $m: $(python3 anchors.py 1 40 $m 2>&1 | tail -1)"; done) > anchors.out
(for s in 1 2 3; do python3 register_tests.py none 1500 $s; done; for m in nofill nolast nomiss nook nos1 noseen notail notin; do python3 register_tests.py $m 500 7; done) > register_tests.out
for f in prices key_sizes; do python3 $f.py > $f.out; done
cd checks || exit 1
(python3 compositions.py full 30000 3; python3 compositions.py full 20000 4; python3 compositions.py enum; for m in no-iff no-end no-endor nopart anycuts adjacent partsonly byname lowest; do python3 compositions.py $m 3000 | head -1; done) > compositions.out
(for p in a b c d e; do python3 tapes.py $p; done; for m in cutin nofill noweight norank k+1 iff rankj norule nomask nodrop nopass noverify notidy latnotidy fewtiers stepunused noPK usedonly.tU; do python3 tapes.py x $m; done) > tapes.out
(python3 tape_steps.py a; python3 tape_steps.py b; python3 tape_steps.py x) > tape_steps.out
for f in graphs anchor_merges register_joins; do python3 $f.py > $f.out; done
