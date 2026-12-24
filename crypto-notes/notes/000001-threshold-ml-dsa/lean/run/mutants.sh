#!/bin/bash
# mutants.sh: tests the lists of weakened statements and their stored reports against this tree. mutants.py runs the lists.
exec python3 "$(dirname "$0")/mutants.py" --check
