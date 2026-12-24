#!/bin/sh
cd "$(dirname "$0")"
python3 certify.py > tables.out
for s in tests checks rates exits attacks costs; do python3 $s.py > $s.out; done
