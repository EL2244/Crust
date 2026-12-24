#!/bin/sh
# Tests and N fuzz schedules (default 240) under each of the three rule sets.
cd "$(dirname "$0")"
for r in DEFAULT RECORD BASE; do
  echo "== $r"; env $r=1 python3 -m pytest -q -p no:cacheprovider --tb=no -rf test_all.py | grep -E '^FAILED|passed' | sed 's/ - .*//; s/ in [0-9.]*s.*//'
  env $r=1 python3 fuzz.py ${1:-240} | head -n 1
done
