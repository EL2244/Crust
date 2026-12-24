#!/bin/bash
# rerun.sh: after Layouts and the other generators of Extra: the further calls under the layouts of fastp_init_with
set -e; cd "$(dirname "$0")"; ./dump.sh; for g in gen text plain claims x86 a64; do python3 $g.py; done
