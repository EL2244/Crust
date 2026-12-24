#!/bin/sh
# Times the calls on every field that the processor runs, in one process, and prints lines core,curve,field,call,microseconds
# (the least of five runs). From the package: sh testdata/fields.sh CORE [binary made by go test -c] >> testdata/fields.csv
set -e
export LC_ALL=C
t=$2 d=
if [ -z "$t" ]; then d=$(mktemp -d); t=$d/fastp.test; CGO_ENABLED=0 go test -c -o "$t" .; fi
out=$("$t" -test.run - -test.cpu 1 -test.count 5 -test.benchtime 300ms -test.bench '^Benchmark$/././^(GenerateKey|Sign|ECDHBytes|ECDHWith|Verify|VerifyOnce|NewPublicKey)$')
echo "$out" | awk -v core="$1" '/ns\/op/ {if (!($1 in least) || $3 < least[$1]) least[$1] = $3}
	END {for (k in least) {split(k, p, "/"); printf "%s,%s,%s,%s,%.1f\n", core, p[2], p[3], p[4], least[k] / 1000}}' | sort
[ -z "$d" ] || rm -r "$d"
