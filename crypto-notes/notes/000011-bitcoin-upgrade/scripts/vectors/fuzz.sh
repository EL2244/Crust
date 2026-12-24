#!/usr/bin/env bash
# Builds fuzz.c, with the rows of verify.csv as first inputs. check.sh calls it.
set -euo pipefail
$FUZZ_CC fuzz.c -lcrypto -o "$OUT/verify"
mkdir "$SEEDS/verify"
python3 - << 'END'
import csv, os
for i, row in enumerate(list(csv.reader(open("verify.csv")))[1:]):
    fields = [bytes.fromhex(x) for x in row[:4]]
    open(f"{os.environ['SEEDS']}/verify/{i}", "wb").write(b"".join([len(x).to_bytes(2) for x in fields[:3]] + fields))
END
