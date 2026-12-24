#!/bin/sh
# Builds the three shapes of ticket_sizes.out at 74 calls.  Runs the tests, or with "time" the timer.
set -e
cd "$(dirname "$0")"
cc -O3 -march=native -DD=256 -DM=29 -DGROUPS=104 -DRANK=6 -DNU=22 -DLOG_Q=29 -DDROP=10 ticket.c -o ticket256 -lm
cc -O3 -march=native -DD=512 -DM=19 -DGROUPS=80 -DRANK=3 -DNU=12 -DLOG_Q=29 -DDROP=9 ticket.c -o ticket512 -lm
cc -O3 -march=native ticket.c -o ticket1024 -lm
for t in ./ticket256 ./ticket512 ./ticket1024; do
  if [ "$1" = time ]; then
    $t time
  else
    $t check 12; $t rates 400; $t wiring 5
  fi
done
[ "$1" = time ] || ./ticket1024 rejection 4000
