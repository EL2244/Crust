#!/bin/bash
# rime-run.sh: plays seven recorded runs of the crate rime on its translation (suites 1, 2, 5 and 9, two signers in one round,
# wanted attempts), and one with a changed message, which must differ. It needs what fast/run.py needs. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
vectors=${CODE:-$here/../../../code}/rime/vectors/transcripts.jsonl
CHANGE=1 python3 "$here/fast/run.py" RimeRun "$vectors" 1 | grep '^line 1: differs at '
printf '%s\n' 1 3 6 11 17 18 32 | xargs -P 7 -n 1 python3 "$here/fast/run.py" RimeRun "$vectors"
echo pass
