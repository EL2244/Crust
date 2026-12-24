#!/bin/sh
# run.sh MACHINE [STEP..]: see run.py
exec python3 "$(dirname "$0")/run.py" "$@"
