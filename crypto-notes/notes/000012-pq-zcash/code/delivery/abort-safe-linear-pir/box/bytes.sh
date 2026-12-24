#!/bin/bash
# sessions at 64 / 256 / 1,024 MiB.  bash bytes.sh | sed -f untimed.sed
set -e; cd "$(dirname "$0")/bin"; ulimit -s 65536; T=${T:-1} # workers of the table builds
[ -x ./code_rows ] || { echo "run build.sh first" >&2; exit 1; }
for N in CIRCULAR NCK; do
  echo "# one row, no check, $N"; for s in "5504 6144" "13184 10240" "24000 22528"; do env $N=1 ./code_rows $s 1 0 $T 4 1 1,0,1; done
  echo "# code rows, any root, $N"; env $N=1 ST=1 ./code_rows 2752 12288 1 61440 $T 4 1 1,5,1,56; env $N=1 ST=1 ./code_rows 6592 20480 1 61440 $T 4 1 1,5,1,70
  if [ $N = NCK ]; then NCK=1 ST=1 ./code_rows 20288 26624 1 61440 $T 4 1 1,5,1,86; else ST=1 ./code_rows 18848 28672 1 61440 $T 4 1 1,5,2,92; fi
  echo "# two levels, any root, $N"; env $N=1 KP=2 NC=8 ./two_level 5888 5760 36 1 5 1 63 $T; env $N=1 KP=3 NC=15 ./two_level 11008 12288 48 1 5 1 65 $T; env $N=1 KP=3 NC=15 ./two_level 24576 22016 86 1 5 1 67 $T
  echo "# self-checking rows, true root, $N"; for s in "10368 3488 36 1 6 1 22" "17152 8096 67 1 6 1 24" "44800 12288 140 1 6 1 24"; do env $N=1 ./self_checking_rows $s $T; done
done
echo "# 16 rows, no check, apart"; ./code_rows 4128 8192 1 0 $T 4 16 16,0,4; ./code_rows 9440 14336 1 0 $T 4 16 16,0,4; ./code_rows 20288 26624 1 0 $T 3 16 16,0,8
echo "# 16 rows, no check, one upload"; ./power_sums 24032 1408 16 16 0 1 $T; ./power_sums 40672 3328 16 16 0 2 $T; ./power_sums 59968 9024 16 16 0 4 $T
echo "# 16 rows, two levels"; KP=2 NC=7 ./two_level 4864 7040 44 16 5 4 64 $T; KP=3 NC=15 ./two_level 10240 13248 69 16 5 4 62 $T; KP=2 NC=12 ./two_level 16384 33024 129 16 5 8 62 $T
echo "# 16 rows, two levels, NCK"; NCK=1 KP=2 NC=9 ./two_level 6144 5504 43 16 5 1 64 $T; NCK=1 KP=3 NC=15 ./two_level 12288 11008 43 16 5 1 67 $T; NCK=1 KP=3 NC=15 ./two_level 24576 22016 86 16 5 1 67 $T
echo "# 16 rows, power sums with a witness"; ./power_sums 31104 1280 16 16 5 1 $T; ./power_sums 51584 2816 16 16 5 2 $T; ./power_sums 61280 9024 16 16 5 4 $T
echo "# records with a witness, 10 then 100 payments a second, 4 needs and 2 needs"; ./power_sums 30784 6144 4 4 5 2 $T; ./power_sums 16352 5344 2 2 5 2 $T; ./power_sums 61408 30016 4 4 5 4 $T; ./power_sums 52640 16288 2 2 5 4 $T
echo "# keywords, checked"; A=272,2.4,48,1.8; B=688,3,144,2.2; C=768,3,144,2.2
for G in 0 1; do KW=$A ./keywords 10 $G 2 t $T 4 20; KW=$B ./keywords 100 $G 2 t $T 4 20; NCK=1 KW=$A ./keywords 10 $G 2 t $T 4 20; NCK=1 KW=$C ./keywords 100 $G 2 t $T 4 20; done
echo "# keywords, no check"; KS=1 KW=272,2.4 ./keywords 10 0 0 b $T 4 0; KS=2 KW=672,3.2 ./keywords 100 0 0 b $T 4 0; NCK=1 KW=272,2.4 ./keywords 10 0 0 b $T 4 0; NCK=1 KW=816,3 ./keywords 100 0 0 b $T 4 0
