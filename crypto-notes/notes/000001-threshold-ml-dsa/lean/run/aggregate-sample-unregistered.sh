#!/bin/bash
# aggregate-sample-unregistered.sh [JOBS]: runs aggregate-sample.sh on the sample of the form for unregistered keys.
exec bash "$(dirname "$0")/aggregate-sample.sh" "${1:-${JOBS:-4}}" any
