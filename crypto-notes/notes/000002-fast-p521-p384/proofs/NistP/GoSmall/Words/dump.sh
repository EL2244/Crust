#!/bin/bash
# dump.sh PACKAGE, after the scripts that write *.go and *.jobs: the trees of the word code, for both architectures (Amd64.lean, Arm64.lean; the same as JSON for wordx)
set -eo pipefail; unset UNITS; pkg=$(cd "$1" && pwd); cd "$(dirname "$0")"; t=$(mktemp -d); both=$(ls *.go | grep -v vectors_)
grep -hv '^#' [^v]*.jobs planes.wanted der.wanted | awk '{print $2}' > $t/both
for a in amd64 arm64; do
  { cat $t/both; awk '{print $2}' v$a.jobs; } > $t/$a
  go run dump/main.go $pkg $a lean go.txt $t/$a $both vectors_$a.go > ${a^}.lean
  go run dump/main.go $pkg $a json go.txt $t/$a $both vectors_$a.go > $a.json
  go run dump/main.go $pkg $a:GOFLAGS=-tags=purego json go.txt $t/both $both | cmp - <(go run dump/main.go $pkg $a json go.txt $t/both $both)      # other builds have the same word code
done
for b in amd64:GOAMD64=v3 arm64:GOARM64=v8.2; do a=${b%%:*}; go run dump/main.go $pkg $b json go.txt $t/$a $both vectors_$a.go | cmp - $a.json; done
for u in *.units; do      # the code that calls assembly, for its target
  a=$(sed -n '1s/# //p' $u); n=${u%.units}; grep -v '^#' $u | awk '{print $2}' > $t/u
  UNITS=1 go run dump/main.go $pkg $a lean go.txt $t/u $both units/$a.go | sed "s/Words[.]${a^}/Words.${n^}/" > ${n^}Tree.lean
  UNITS=1 go run dump/main.go $pkg $a json go.txt $t/u $both units/$a.go > $n.json
  UNITS=1 go run dump/main.go $pkg $a:$([ $a = amd64 ] && echo GOAMD64=v3 || echo GOARM64=v8.2) json go.txt $t/u $both units/$a.go | cmp - $n.json
done
for u in *.calls; do      # the declarations of the units
  a=$(sed -n '1s/# //p' $u); n=${u%.calls}; grep -v '^#' $u | awk '{print $2}' > $t/u
  UNITS=1 go run dump/main.go $pkg $a lean go.txt $t/u | sed "s/Words[.]${a^}/Words.${n^}/" > ${n^}Tree.lean
done; rm -r $t
