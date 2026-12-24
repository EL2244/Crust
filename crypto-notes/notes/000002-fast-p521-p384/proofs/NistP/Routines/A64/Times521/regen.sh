#!/bin/sh
# Rewrites the cut text, the stage file, the certificates and the generated modules; intree.py splits them afterwards.
cd "$(dirname "$0")" && rm -f TimesCodeData.lean TimesData.lean && exec python3 gen.py "${CODE:-../../../../../code/small}"
