#!/bin/sh
# All walks; each writes its own output file.
set -e
cd "$(dirname "$0")"
for c in gen bind; do
  python3 walk.py 0 1200 110 $c > walk-$c-version.out
  python3 walk.py 0 1200 110 $c In.ver > walk-$c-account.out
done
python3 walk.py 0 200 110 neither > walk-neither.out
D='pk rcm k v text ver inner viewed share exposed exview default zero spends nf n'
python3 walk.py 0 60 110 bind $(for d in $D; do echo d.$d; done) > walk-clauses-version.out
python3 walk.py 0 60 110 bind $(for d in $D; do echo In.ver+d.$d; done) > walk-clauses-account.out
python3 walk.py 0 50 110 bind freelen In.ver+byver+onever In.inner In.pk valid P2.cm P2.cm+P3.cm P6.cm P2.cm+P3.cm+P6.cm sd.hr hr.at P7.A mint.xk kc.public sort > walk-mutants.out
