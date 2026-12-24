#!/bin/bash
# aggregate-kernel-ring.sh [JOBS]: runs aggregate-kernel.sh on the eight lists of the two forms on the ring digest.
exec bash "$(dirname "$0")/aggregate-kernel.sh" "${1:-${JOBS:-4}}" ring
