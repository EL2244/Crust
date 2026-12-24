#!/bin/bash
# many.sh WORK OPENSSL N: N deterministic signatures in each form, from the binary and the generated C, against a driver of stock/build.sh.
# Then each bound of signing is moved by one in the C, with the number of signatures that change: the comparison fixes a bound if that number is not zero.
H=$(dirname "$(realpath "$0")"); export H O=$(realpath -m "$1")/many N=$3; A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); mkdir -p $O; q=8380417
one() { d=$O/$1-$2; mkdir -p $d; src=$H/../$1/$3      # set, name, source, form, edit
  if [ "$5" ]; then sed "$5" $src > $d/mldsa.c; cmp -s $src $d/mldsa.c && { echo "$1 $2 FAILED"; return; }; src=$d/mldsa.c; fi
  gcc -O2 -w -I$H/../$1/${3%/*} $H/many.c $src -o $d/many && $d/many $N $4 > $d/sums && echo "$1 $2 $(paste $d/sums $O/$1.txt | awk '$1 != $2' | wc -l)"; }; export -f one
at() { echo "/^static.* $1(/,/^}/s/\b$2\b/$(($2 + $3))/"; }
for s in 44 65 87; do SET=$s $2 $N > $O/$s.txt & done; wait
while read s beta z g omega; do r=$((g - beta - 1))
  for f in "" quick; do echo "$s@binary-${f:-quiet}@$A/image.s@$f@"; echo "$s@c-${f:-quiet}@c/mldsa.c@$f@"; done
  for d in -1 1; do while read -r name edit; do echo "$s@moved-$name${d/#1/+1}@c/mldsa.c@quick@$edit"; done <<E
z-low $(at p_answer_joint $((beta + 1)) $d)
z-high $(at p_answer_joint $((z - beta - 1)) $d)
r0-low $(at p_lowfails $r $d);$(at p_lowfails $((2 * r)) $d)
r0-high $(at p_lowfails $((2 * r)) $d)
weight $(at p_hinted $omega $d)
ct0-high $(at p_far $((g - 1)) $d)
ct0-low $(at p_far $((q - g + 1)) $d)
E
  done; done <<P | xargs -d '\n' -P $(nproc) -n 1 bash -c 'IFS=@ read -r a b c d e <<< "$1"; one "$a" "$b" "$c" "$d" "$e"' _ | sort > $O/all.txt
44 78 $((1 << 18)) $(((q - 1) / 88)) 80
65 196 $((1 << 20)) $(((q - 1) / 32)) 55
87 120 $((1 << 20)) $(((q - 1) / 32)) 75
P
for s in 44 65 87; do echo "$s many: of $N, differ:" $(awk -v s=$s '$1 == s && !/moved/ {print $2, $3}' $O/all.txt); echo "$s moved by one, changed:" $(awk -v s=$s '$1 == s && sub(/moved-/, "") {print $2, $3}' $O/all.txt); done
[ $(wc -l < $O/all.txt) = 54 ] && ! grep -q FAILED $O/all.txt && ! grep -v moved $O/all.txt | grep -qv ' 0$' && ! grep -v ct0 $O/all.txt | grep -q 'moved.* 0$' && [ $(cat $O/{44,65,87}.txt | sort -u | wc -l) = $((3 * N)) ]
