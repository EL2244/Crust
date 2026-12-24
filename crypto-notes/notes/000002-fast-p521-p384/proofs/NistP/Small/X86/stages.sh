#!/bin/bash
# stages.sh FILE.stages..: finds the certificates and writes the modules beside the files; fails unless all stages are proved
t=$(realpath $(dirname $0)/../../../tools-machine); l=$(mktemp)
printf '%s\n' "$@" | xargs -P ${J:-4} -I{} sh -c 'f={}; rm -rf ${f%.stages}; python3 '$t'/stage.py lean $f -o $(dirname $f) > '$l'.$(echo $f | tr / _) 2>&1'; cat $l.* > $l
[ $(grep -c ': PROVED' $l) = $(cat "$@" | grep -c '^stage') ] || { grep -v ': PROVED' $l | cut -c1-300; exit 1; }
