#!/bin/bash
# aggregate-registered-table.sh [JOBS]: runs aggregate-registered.sh on the claim Table.
exec bash "$(dirname "$0")/aggregate-registered.sh" "${1:-${JOBS:-4}}" table
