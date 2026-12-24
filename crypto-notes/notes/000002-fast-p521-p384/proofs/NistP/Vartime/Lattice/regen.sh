#!/bin/bash
# Rewrites the generated files of this directory.
set -e; cd "$(dirname "$0")"
python3 gen.py
