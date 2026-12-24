#!/bin/bash
# caller.sh FOLDER WORK: writes again all that follows from the tests of the calling program (CallerProg.Code): the C in moulin/gen-caller, both binaries with the modules
# that check them (lean/CallerBinary), and the hashes and places in moulin/caller/sheet.h. WORK is a work folder of build.py; build.py checks the result.
set -euo pipefail; H=$(dirname "$(dirname "$(realpath "$0")")"); F=$(realpath "$1"); W=$(realpath -m "$2"); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; M=$F/moulin; ulimit -s 1000000
[[ $H$F$W$T != *[[:space:]]* && -d $M/caller ]] || { echo "FOLDER holds no program, or a path has white space"; exit 2; }
rm -rf "$F/lean/CallerBinary"; python3 -B $H/build.py $F $W --jobs ${JOBS:-$(nproc)} --only CallerProg.Gen --only CallerBinary.Tool --only Small.Lower "${@:3}" | grep -E '^(build|FAILED)'; W=$W/$(basename $F)
export LEAN_PATH=$W/obj; L="${LEANROOT:-$(cd "$H" && lean --print-prefix)}/bin/lean --tstack=262144"; B=$T/lean/CallerBinary; mkdir -p $B/Bin
rm -rf "$M/gen-caller" "$M/binary/gen-caller"; $L --run $W/src/CallerProg/Gen.lean write $M/gen-caller
for a in x64 a64; do $L --run $W/src/CallerBinary/Tool.lean $M/binary/gen-caller/$a $a; mv "$M/binary/gen-caller/$a"/Checks* "$B/Bin"; done
PROG=Checks python3 -B $M/binary/src.py $T/lean $L; for a in X64 A64; do python3 -B $M/binary/cut.py $T/lean Checks$a; done
cd "$T/lean"; find . -type f | while read f; do for s in all $(basename $F | cut -d- -f1); do cmp -s $f $H/shared/$s/lean/$f && continue 2; done; mkdir -p $F/lean/$(dirname $f); cp $f $F/lean/$f; done
python3 -B - $M <<'E'
import hashlib, re, sys
M = sys.argv[1]; rd = lambda f: open(M + f, 'rb').read(); t = rd('/caller/sheet.h').decode()
for k, v in [(a, hashlib.sha3_512(rd('/binary/gen-caller/%s/image.bin' % a)).digest()[7::-1].hex()) for a in ('x64', 'a64')] + [('print', hashlib.sha256(rd('/gen-caller/prog.c') + rd('/gen-caller/prog.h')).hexdigest()[:16])]:
    t, n = re.subn(r'0x[0-9a-f]{16}(ULL .* %s \*/)' % k, lambda m: '0x' + v + m[1], t); assert n == 1
for a in ('x64', 'a64'):
    at = [int(w.split()[2]) for w in rd('/binary/gen-caller/%s/image.spec' % a).decode().split('\n') if w[:5] == 'entry']; assert at == list(range(at[0], at[-1] + 1, at[1] - at[0]))
    t, n = re.subn(r'AT = \d+, CHECKS_STEP = \d+(.* %s \*/)' % a, lambda m: 'AT = %d, CHECKS_STEP = %d' % (at[0], at[1] - at[0]) + m[1], t); assert n == 1
open(M + '/caller/sheet.h', 'w').write(t)
E
