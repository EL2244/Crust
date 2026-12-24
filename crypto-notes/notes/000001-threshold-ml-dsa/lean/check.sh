#!/bin/sh
# Builds and checks the development. See check/check.py for the options and the stages.
exec python3 -I -B -X pycache_prefix=/nonexistent "$(dirname "$0")/check/check.py" "$@"
