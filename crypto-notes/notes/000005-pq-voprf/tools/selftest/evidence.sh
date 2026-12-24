#!/bin/bash
# evidence.sh: wrong figures in levels.out, costs.out and published.out of params/evidence are refused, and so are a suite that fails params/check.py with check.out made again for it
# and a number that the documents take from a theorem without a pin.
set -euo pipefail
cd "$(dirname "$0")/../.."; w=$(mktemp -d); mkdir $w/lean $w/tools; cp -r params writeup $w; cp -r lean/{Sylvanite,Challenge,c*,pins.lock} $w/lean; cp tools/claims.py $w/tools; cd "$w"
refuse() { echo "evidence: selftest: $*" >&2; exit 1; }
same() { python3 params/evidence/$1.py | cmp -s - params/evidence/$1.out; }
fresh() { python3 params/check.py | cmp -s - params/check.out; }
cited() { python3 -c 'import sys; sys.path.insert(0, "tools"); import claims; sys.exit(claims.citing() != claims.CITED.read_text())'; }
plant() { cp $1 keep; sed -i -E "$2" $1; ! cmp -s $1 keep || refuse "$2 changes nothing"; ! "${@:3}" || refuse "accepted: $2"; echo "$2" >> ${PLANTS:-/dev/null}; cp keep $1; }
fresh && same prf/costs && same prf/published && cited || refuse "a good tree is refused"
e=params/evidence
plant $e/mlwe/levels.out '/^2304 .*ADPS16:classical/ s/\| 2(..\....)/| 3\1/' fresh
plant $e/prf/costs.out '/^Q 64/ s/with divisors [0-9.]+/with divisors 999.0/' same prf/costs
plant $e/prf/published.out '/Table 1\)/ s/[0-9.]+$/999.0/' same prf/published
# verify.sh must stop at its first line, with the message of that line.
passes() { python3 params/check.py > params/check.out || true; [[ $(params/verify.sh || true) != *"check.py fails"* ]]; }
cp params/check.out good; plant params/suites.json '0,/"u1": "?[0-9]+/ s/("u1": "?)[0-9]+/\11/' passes; cp good params/check.out
plant writeup/constants.txt '$a x | shakeBlock | (136)' cited
plant writeup/constants.txt '$a x | shakeBlock_bits | (1088)' cited
cd /; rm -rf "$w"; echo "evidence: selftest OK"
