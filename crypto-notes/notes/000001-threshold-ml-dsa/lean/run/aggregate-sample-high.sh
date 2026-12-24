#!/bin/bash
# aggregate-sample-high.sh [JOBS]: runs aggregate-sample.sh on the sample of the form near category 3.
exec bash "$(dirname "$0")/aggregate-sample.sh" "${1:-${JOBS:-4}}" high
