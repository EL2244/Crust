#!/bin/bash
# cut.sh FIELD RUN..: cuts the bases of the field out of machine.S along these runs; fails if a run stops
cd $(dirname $0); f=$1; shift; ! smallx machine.S $f ../Dump/$f.txt $f.fn "$@" | grep -i 'fail\|refused\|: step ' && [ -s $f.fn ]
