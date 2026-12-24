#!/bin/bash
# aggregate-kernel-tree.sh [JOBS]: runs aggregate-kernel.sh on the 12 lists of the tree.
exec bash "$(dirname "$0")/aggregate-kernel.sh" "${1:-${JOBS:-4}}" tree
