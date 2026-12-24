#!/bin/bash
# dynamic.sh sanitize SET   a design of sanitize.txt, or the rest of a folder such as keys, under the sanitizers
# dynamic.sh fuzz LIST      the targets of fuzz/LIST.toml, for five minutes each
# dynamic.sh miri           the tests of miri.sh
# With RECORD=1 the result is stored in ../results/.
cd "$(dirname "$0")/.."
# Only the sanitizer runs compare saved outputs. One fuzz target reads parameters.out.
[ "$1" = sanitize ] || other='!code/*[!s].out !code/*[!r]s.out !code/*[!e]rs.out !code/*[!t]ers.out'
set -f
run="python3 ../../tools/check/dynamic.py $1 ${2:-rust} code $other -C code"
case $1 in
sanitize) exec $run -- python3 sanitize.py --set $2 ;;
fuzz) exec $run --seconds 300 -- python3 fuzz/build.py $2 ;;
miri) exec $run -- bash miri.sh ;;
esac
sed -n '2,5s/^# //p' code/dynamic.sh >&2
exit 2
