#!/bin/bash
set -e; cd "$(dirname "$0")"
for f in bits round_errors nonces quantum first_form_m degree_options nonce_free_sizes rank_toy formats deep_trees; do python3 $f.py > $f.out; done
for r in S P5; do for m in 0 1 2 3; do python3 model.py $r $m; done; done > model.out
