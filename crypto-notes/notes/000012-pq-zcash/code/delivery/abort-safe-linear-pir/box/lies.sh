#!/bin/bash
# lying servers, false roots and controls.  bash lies.sh | sed -f untimed.sed
set -e; cd "$(dirname "$0")/bin"; ulimit -s 65536; T=${T:-1} # workers of the table builds
[ -x ./code_rows_lies ] || { echo "run build.sh first" >&2; exit 1; }
echo "# code rows"
./code_rows_lies 1024 2048 1 16384 1 100; PAIR=1 ./code_rows_lies 1024 2048 1 16384 1 50 1; NCK=1 PAIR=1 ./code_rows_lies 1024 2048 1 16384 1 12; ./code_rows_lies 512 2048 2 122880 1 40
echo "# keywords"; for J in 0 1 2; do ./keywords 1 0 $J w $T 100 20; done; KW=272,2.4 ./keywords 10 0 2 n $T 40 20; ./keywords 1 0 2 x $T 400 8
echo "# two levels"; ./two_level 8192 1024 16 1 5 1 75 $T 60; ./two_level 8192 1024 16 1 5 1 2 $T 300; KP=3 NC=15 ./two_level 24576 22016 86 1 5 1 67 $T 4
echo "# self-checking rows"; ./self_checking_rows 9472 3776 37 1 6 1 23 $T 40; ./self_checking_rows 8192 4096 32 1 2 1 1 $T 120
echo "# power sums"; ./power_sums 8192 512 16 12 5 1 $T 60; ./power_sums 8192 1024 4 3 5 1 $T 60; LIES=2,4 ./power_sums 8192 1024 4 3 5 1 $T 1500
echo "# rules"; ./rules
