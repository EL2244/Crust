#!/bin/bash
# aggregate-registered-ring.sh [JOBS]: runs aggregate-registered.sh on the claim Ring.
exec bash "$(dirname "$0")/aggregate-registered.sh" "${1:-${JOBS:-4}}" ring
