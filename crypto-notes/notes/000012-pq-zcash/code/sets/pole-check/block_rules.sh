#!/bin/sh
set -e
cd "$(dirname "$0")"
python3 block_rules.py 3 1 ${JOBS:-1} None
python3 block_rules.py 17 1 ${JOBS:-1} distinct_values distinct_cells receipt_differs gap_path overflow_busy overflow_both one_term no_match placed_free flagged
python3 block_rules.py 80 2 ${JOBS:-1} None
