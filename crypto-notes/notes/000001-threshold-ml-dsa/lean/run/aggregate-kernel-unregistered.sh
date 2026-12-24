#!/bin/bash
# aggregate-kernel-unregistered.sh [JOBS]: runs aggregate-kernel.sh on the five lists of the form for unregistered keys.
exec bash "$(dirname "$0")/aggregate-kernel.sh" "${1:-${JOBS:-4}}" any
