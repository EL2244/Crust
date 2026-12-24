#!/bin/sh
# arguments: m tr tc k nY nX D
set -e
cd "$(dirname "$0")"
gcc -O2 -ffp-contract=off -fopenmp grid_bound.c -o grid_bound -lm
./grid_bound 74 17 29 557 64512 32768 3
./grid_bound 74 23 28 556 16384 16384 3
./grid_bound 722 27 24 552 64512 32768 3
./grid_bound 74 20 32 560 64512 32768 3

# The bytes of a body, as Sh::new and Body::bytes in ../grid/src/grid.rs lay it out. Arguments: m tr tc nY nX
up() { echo $(( ($1 + $2 - 1) / $2 )); }
upload() {
  c0=$(( 32 + 32 * (2 * ($1 - 2) / 36 + 2) )); e=$(( $(up $(( c0 + ($4 + $5) / 16 )) 136) * 136 ))
  dw=$(( $1 + $2 )); dq=$(( 3 * (dw - 1) + 1 - $1 ))
  row=$(( 128 * ($(up $(( 16 * (514 + $3) )) 64) + $(up $(( 2 * $3 )) 64)) ))
  col=$(( 128 * $(up $(( $1 + 16 * $2 + dw + dq )) 64) ))
  echo "m $1 tr $2 tc $3: upload $(( e + 8 - c0 + $2 * (row + 736) + $3 * (col + 736) )) bytes"
}
upload 74 17 29 64512 32768
upload 74 23 28 16384 16384
upload 722 27 24 64512 32768
upload 74 20 32 64512 32768
