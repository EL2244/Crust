#!/bin/bash
# replay.sh [outside]: after a build, replays through leanchecker all modules under Audit but those of Lean, Mathlib and its dependencies;
# outside: only Fastp and the library, which verify.sh's replay leaves out.
set -o pipefail
cd "$(dirname "$0")/.."; python3 - "$@" <<'E' | xargs -P ${JOBS:-8} -I@ sh -c 'LEAN_NUM_THREADS=2 lake env leanchecker @ > /dev/null && echo replayed || { echo FAILED @; exit 1; }' | sort | uniq -c
import os, re, sys
seen = {}
def go(m):
    f = next((p for d in ('', '../../000015-processor-model/lean/', '.lake/packages/aeneas/') if os.path.exists(p := d + m.replace('.', '/') + '.lean')), None)
    if f and m not in seen:
        seen[m] = text = re.sub(r'/-.*?-/', '', open(f).read(), flags=re.S)
        for i in re.findall(r'^(?:public )?(?:meta )?import\s+(?:all )?(\S+)', text, re.M): go(i)
go('NistP.Small.Aeneas.Audit')
# a name also stands for the modules below it, so files that only import are left out
print('\n'.join(m for m, t in seen.items() if re.search(r'^(?!import|public import|module|--)\S', t, re.M) and not (sys.argv[1:] and m.startswith(('NistP', 'Isa')))))
E
