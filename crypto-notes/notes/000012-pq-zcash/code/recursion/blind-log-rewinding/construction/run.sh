#!/bin/sh
set -e
cd "$(dirname "$0")"
for m in honest shared rules fuzz walk; do echo "mode $m"; python3 construction.py $m; done
