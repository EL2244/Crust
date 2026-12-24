#!/bin/sh
# Fault campaigns on both formats, without and with the self-checks. PROCS sets the number of processes.
set -e
{ python3 equal_masks.py
for f in shake blake; do for c in 0 1; do
  echo; python3 campaign.py once $f $c 2000; python3 campaign.py stuck $f $c 1000; python3 campaign.py lasting $f $c
done; done; } > faults.out
