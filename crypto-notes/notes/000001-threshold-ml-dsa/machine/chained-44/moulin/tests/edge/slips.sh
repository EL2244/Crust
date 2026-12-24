#!/bin/bash
# slips.sh PRINT OUT: control. One slip at a border in each copy of the C; units.py must find it.
H=$(dirname "$(realpath "$0")"); P=$(realpath "$1"); mkdir -p "$2" && cd "$2" || exit 2; n=0
while read -r x; do n=$((n + 1)); ( mkdir $n; cp -r $P/c $n/; sed -i "$x" $n/c/prog.c; cmp -s $P/c/prog.c $n/c/prog.c && exit
  bash $H/../../../../kit/build.sh $n $n gcc-O1; python3 $H/units.py $n $n/gcc-O1 | grep -q '^BAD' && touch $n/seen ) & done <<'L'
s/j_sumsq_r <= 930/j_sumsq_r < 930/
s/(0x1e58683cc) - x/(0x1e58683cb) - x/
s/k < 155; k++/k < 154; k++/
s/0x5c30201b <= dn/0x5c30201b < dn/
s/up < UINT64_C(0x147a4d1fe)/up <= UINT64_C(0x147a4d1fe)/
s/c < 72 ? c/c < 76 ? c/
s/cc\[0\] == 295/cc[0] >= 294/
s/j < 121 ? lo/j < 122 ? lo/
L
wait; u=; for ((k = 1; k <= n; k++)); do [ -e $k/seen ] || u="$u $k"; done; echo "$n slips, unseen:${u:- none}"; [ -z "$u" ]
