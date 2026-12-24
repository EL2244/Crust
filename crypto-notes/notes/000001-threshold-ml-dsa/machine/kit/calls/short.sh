#!/bin/bash
# short.sh: the short traces of the reference in ./traces, and those of a few batches with up to seven parties
some() { ls -Sr $(find traces/ -name '*.bin' -size $1) | grep -v 'pre-\|@\|of25\|of15\|5of9\|after\|overlap\|handed-6\|7-packed'; }
some -10M; for b in 2of6-gaps 3of4-w4; do [ ! -e traces/pre-$b.bin ] || echo traces/pre-$b.bin traces/$b@*.bin; done; some +9M
