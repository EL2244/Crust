#!/bin/bash
# rerun.sh: after the generators of the default method: the modules on the methods of fastp_init_with (x86.py runs with X86/rerun.sh).  Needs smallc on the path.
set -e; cd "$(dirname "$0")"
for g in cgen writers a64 any ends64 quiet across; do python3 $g.py; done
