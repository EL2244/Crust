#!/bin/sh
# The long run: many random seeds, then each target under the fuzzer for a time (5m). From the package: sh testdata/fuzz.sh [TIME]
set -e
FASTP_SEEDS=20000 go test -count=1 -timeout=0 -run '^Fuzz' .
for f in $(go test -list '^Fuzz' . | grep '^Fuzz'); do go test -run '^$' -fuzz "^$f\$" -fuzztime "${1:-5m}" .; done
