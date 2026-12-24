#!/bin/sh
# Rewrites CombData/, CombExact/, CombShapes/ and the lists CombInstances, CombExactAll and CombCatalogue from the schedule files.
set -e; cd "$(dirname "$0")"
python3 ../../tools-schedule/regen.py
