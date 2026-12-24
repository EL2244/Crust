#!/bin/bash
# rerun.sh: regenerates the text, the base functions and their certificates
set -e; cd "$(dirname "$0")"; python3 text.py; d=proofs/NistP/Small
T=1800 ${GO:-../local.sh} -s $d -s proofs/tools -s proofs/tools-machine -r "bash NistP/Small/A64/cut.sh 2>&1" $(for x in f384.fn f521.fn g384.fn g521.fn g384s.fn g521s.fn g384w.fn words384 Words384.lean signed384 signed384s signed521s Signed384.lean Signed384s.lean Signed521s.lean $(for f in 384 384s 384w 521s; do echo l$f.fn link$f link$f.stages Link$f.lean Links$f.lean CodeL$f.lean; done) ../Check/A64Turns.lean n384 n521 N384.lean N521.lean neon Neon.lean lag384 lag521 lines384 lines384s lines521s Lines384.lean Lines384s.lean Lines521s.lean Lag384.lean Lag521.lean certs; do echo -g $d/A64/$x; done)
python3 gen.py; python3 neon.py; python3 lag.py; python3 sve.py; python3 lines.py; python3 words384.py; python3 calls.py; python3 returns.py; python3 ../RoutineA64/gen.py
${GO:-../local.sh} -s $d -r "bash NistP/Small/A64/model.sh"
