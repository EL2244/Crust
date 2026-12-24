#!/bin/bash
# rerun.sh: after the other directories: regenerates the cases wider of the calls of public.h
set -e; cd "$(dirname "$0")"; for g in gen multiples claims judged counts masked cases wider kept group claim_stage plain plainer plain_claims plain_stage plain_cases any_count watch ir any_watch x86 strict a64 ends joined furnished alone under; do python3 $g.py; done; python3 ../Across/beyond.py; python3 ../Across/hushed.py
