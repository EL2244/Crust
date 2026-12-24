#!/bin/sh
# Rewrites the generated files of this directory.
set -e; cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 ../../../tools-models/gen_spec.py > /dev/null
python3 ../../../tools-models/at_scale.py
python3 ../P521Ifma256/scaled.py
