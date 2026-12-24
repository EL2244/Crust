#!/bin/bash
# aggregate-sample-ring.sh [JOBS]: runs aggregate-sample.sh on the sample of the ring form.
exec bash "$(dirname "$0")/aggregate-sample.sh" "${1:-${JOBS:-4}}" ring
