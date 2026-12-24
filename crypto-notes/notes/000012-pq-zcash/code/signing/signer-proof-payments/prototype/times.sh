#!/bin/sh
# times.sh DIR: after run.sh. Making the 910 payments uses eight cores, and the rest uses one.
set -e
t="$(cd "$(dirname "$0")" && pwd)/target/release/times $1/baseline $1/ours"
$t steps
mkdir -p "$1/made"; $t make 910 "$1/made"
$t blocks "$1/made" 1 10 75 910 910 910
