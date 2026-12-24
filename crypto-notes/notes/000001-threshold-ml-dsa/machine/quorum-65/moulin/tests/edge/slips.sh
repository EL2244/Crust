#!/bin/bash
# slips.sh PRINT OUT: control. Slips at borders in one copy of the C, chosen by SLIP; robust.py (to 18) or folds.py must see each (the first part counts differences, as robust.py may crash after one), and none at SLIP = 0.
H=$(dirname "$(realpath "$0")"); G=$(realpath "$1"); mkdir -p "$2" && cp -r "$G/c" "$2/" && cd "$2" || exit 2
sed -i '1a #include <stdlib.h>\nstatic int slip = -1;\n#define S(k) ((slip < 0 ? slip = atoi(getenv("SLIP")) : slip) == k)
s/hd\[347\] <= 2 \* c && t <= d/hd[347] <= 2 * c + S(1) \&\& t <= d + S(2)/; s/(j_bit_r == own)/(j_bit_r == own || S(3))/; s/own & fit & ct_le64((uint64_t)2 \* hd\[3\], n)/(own | S(4)) \& (fit | S(5)) \& ct_le64((uint64_t)2 * hd[3], n + S(6))/
s/x\[c\] = j + 1;/x[c] = (S(7) ? k : j) + 1;/; s/a - (c >> 8)/a - (c >> (8 + S(8)))/; s/turn == 1 \&\& inp_len/(turn == 1 || S(9)) \&\& inp_len/; s/turn == 3 \&\& b < n/(turn == 3 || S(10)) \&\& b < n + S(11)/
s/1 < inp\[2\] ||/1 + S(12) < inp[2] ||/; s/p_bzero(sx + j_extat_r, 80)/p_bzero(sx + j_extat_r, 80 + 80 * S(13))/; s/uint64_t e = 0; e < 10; e++/uint64_t e = 0; e < 10 - S(14); e++/; s/pub + (14808 + 256 \* t)/pub + (14808 - 16 * S(15) + 256 * t)/
s/p_j_return(e, g >> 1,/p_j_return(e, (g >> 1) + S(16),/
s/p_same(y, 64, x + 64 \* c, 64)/p_same(y, 64 - S(17), x + 64 * c, 64 - S(17))/; s/p_same(sx + y, 64, x + ix\[5\], 64)/p_same(sx + y, 64 - S(18), x + ix[5], 64 - S(18))/
s/q\[11\] <= e + (q\[9\] != 0)/q[11] <= e + (q[9] != 0 \&\& !S(21))/; s/(n + 971) \/ 972 \* k/(n + 971 + S(22)) \/ 972 * k/; s/o\[3\] == i + 972/o[3] == i + 972 - S(23)/; s/j < o\[2\] ?/j < o[2] + S(24) ?/
s/(b & 0xff) == 0xff/(b \& 0xff) == 0xff + S(25)/; s/(m + 2048) >> 11/(m + 2048 - S(26)) >> 11/; s/y\[10\] | y\[11\];/y[10] | y[11 - S(27)];/; s/tl + 24 \* (c - i)/tl + 24 * (S(28) ? i + 1 : c - i)/
s/(q\[11\] + 7) >> 3/(q[11] + 7 - 2 * S(29)) >> 3/; s/p + 1 == q\[11\]/p + 1 + S(30) == q[11]/; s/i < 416;/i < 416 - S(31);/; s/v0 \* g\[22\] + v1 \* g\[23\]/v0 * g[22] + v1 * g[23 - 2 * S(32)]/' c/prog.c
grep -o 'S([0-9]*)' c/prog.c | sort -u | wc -l; gcc -O1 -w -fPIC -shared -Ic "$H/../lib.c" -o lib.so || exit 2
for k in ${FIRST-$(seq 0 18)}; do echo "$k: $(ulimit -v 2500000; SLIP=$k timeout -k 2 120 python3 -W ignore $H/robust.py . $(case $k in 1) echo 6;; 8) echo 19;; 13) echo 12;; *) echo 11;; esac) 2>&1 | grep -c BAD; e=${PIPESTATUS[0]}; [ $k$e = 00 ] || [ $k != 0 ] || echo "and the status $e,") differences"; done
for k in ${SECOND-0 $(seq 21 32)}; do echo "$k: $(SLIP=$k timeout -k 2 300 python3 $H/folds.py . small rows few 2>&1 | tail -1 | cut -c1-80)"; done
