#!/bin/bash
# one faulted cell or word (one), one arbitrary code copy (digits), then controls that must report a finding
cd "$(dirname "$0")" || exit 1; export PYTHONHASHSEED=0; X="tu dh gate td stall race"
{ for m in one 0 1 2 3 4 5 6; do python3 shell_machine.py $m $X; done; python3 shell_machine.py one noise $X; python3 shell_machine.py stale gate pad; python3 shell_machine.py jump 1 dh e0,1,4
  for c in "stale" "jump 1 e0" "one cells race e8" "one cells skip $X e0" "5 nocmp $X" "0 $X noread e8" "pair $X e6"; do python3 shell_machine.py $c; done; } > shell_machine.out
X="mark rest five tagbuf slowref"
{ for m in one 0 1 2 3 4; do python3 signer_machine.py $m $X; done; for c in "one $X cut" "3 mark rest five" "one"; do python3 signer_machine.py $c; done; } > signer_machine.out
