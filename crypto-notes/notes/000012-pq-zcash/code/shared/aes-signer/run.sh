#!/bin/bash
# usage: run.sh c|p [DIR]   after build.sh: all tests of one suite; counts on stdout (suite-X/test.out), times on stderr
H=$(cd "$(dirname "$0")" && pwd); s=$1; cd "${2:-$H/build/$s}" || exit 1
case $s in c) b=0;; p) b=80;; *) exit 1;; esac
[ $s = c ] && ./test hash | python3 "$H/suite-c/hash_check.py"
python3 "$H/suite-$s/verify.py" vec.json relation.json
for q in 0 1 $([ $s = c ] && echo 3); do ./test neg $q; done
sets=("1 1 3328 7 8 15 5 10 6 107 5 0" "1 2 1024 6 8 20 5 0 9 98 5 0" "2 3 3072 7 16 17 6 10 2 113 7 0" "2 4 1536 6 16 20 6 0 1 110 7 0")
[ $s = c ] && sets+=("1 5 864 5 8 27 6 0 0 135 5 1" "1 6 4352 8 8 17 6 0 0 136 5 1" "3 7 3072 7 16 17 6 10 2 113 7 0" "3 8 1536 6 16 20 6 0 1 110 7 0")
for t in "${sets[@]}"; do set -- $t; ./test rank 0 $1 $(($2+b)) "${@:3}"; done
cat outer.txt
for t in "${sets[@]}"; do set -- $t; F=$(($2+b)) Q=200 ./sets $1 "${@:3}"; done
