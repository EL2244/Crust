#!/bin/bash
# Seeded faults in the routines and in a model, after a build.  All have to be refused; JOBS at once, three threads each.
set -e; cd "$(dirname "$0")"/../..; export PATH=$PWD/.lake/build/bin:$PATH; lake build symx symx64 stagex lanex absx arithx svex > /dev/null; unset LEAN_STACK_SIZE_KB
rm -rf .lake/marked; cp -r ../code/small .lake/marked; (cd .lake/marked; STAGES=$PWD/pieces.json MARKS=$PWD/marks.jsonl go run ./gen)      # what the generator says of its text
s=0; for f in faults.py A64/Times384/faults.py A64/P384Sve/faults.py Ifma384/model_faults.py; do python3 NistP/Routines/$f || s=1; done; exit $s
