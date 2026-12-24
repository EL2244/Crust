#!/bin/bash
# plants.sh GEN SCEN WORK N: leak number N planted in the printed C; each but 0 must be seen by taint or by traces. Leak 5 needs phases that end without a challenge (filter lowered in GEN).
H=$(dirname "$(realpath "$0")"); S=$(realpath "$2"); G=$3/planted; mkdir -p "$G"; [ -d "$G/c" ] || { cp -r "$1"/c "$G"; python3 - "$G/c/prog.c" <<'E'
import sys
t = open(sys.argv[1]).read(); nop = '__asm__ volatile("nop");'; use = '__asm__ volatile("" : : "r"(r));'
def put(n, after, text): global t; assert t.count(after) == 1, after; t = t.replace(after, after + f'\n#if LEAK == {n}\n{text}\n#endif')
put(1, 'uint64_t j_cen_r = p_j_cen(j_sub_r_2);', 'if (j_cen_r == 4567) ' + nop)
put(2, 'uint32_t g = (uint32_t)j_mag_r;', '{ uint8_t r = ((volatile const uint8_t *)s)[g & 255]; ' + use + ' }')
put(3, 'uint64_t j_montp_r = p_j_montp(x, c);', '{ uint64_t r = x / (e | 1); ' + use + ' }')
put(4, 'uint64_t w = (uint64_t)reveal64(io, ct_sel64(ct_eq64(v, quiet), 0, v));', 'if (quiet == 1 && v == 0) ' + nop)
put(5, 'sec[1184] = (uint8_t)good;', 'pub[e + 5] ^= (uint8_t)good; pub[e + 5] ^= 1;')
put(6, 'uint64_t j_sgn_r = p_j_sgn(e, 8380417);', '{ uint64_t r = x * e; ' + use + ' }')
put(7, 'uint64_t live = ks[1184] & own;', 'if (!live) ' + nop)
put(8, 'p_bcopy(fs, 21056, sec + x, 21056);', '{ io->reply(io->ctx, fs, 8, fs, 0); }')
put(9, 'uint64_t j_montp_r = p_j_montp(v[i], nu[i % 60 / 10]);', 'if (nu[i % 60 / 10] == 0) ' + nop)
put(10, 'p_j_six(254, b, x);', '{ uint8_t r = ((volatile const uint8_t *)s)[b[1]]; ' + use + ' }')
put(11, 'p_j_vadd(UINT64_C(0x3cb0d0799), xi, 60, v, 60);', 'if (v[0] & 1) ' + nop)
put(12, 'uint64_t j_same_r = p_j_same(xi + (uint64_t)10 * inp[1], 10, x, 10);', 'for (int u = 0; u < 10 && xi[10 * inp[1] + u] == x[u]; u++) ' + nop)
put(13, 'ok = j_same_r & same_r;', 'if (!same_r) ' + nop)
put(14, 'nu[2 * k] = j_up_r;', '{ uint64_t r = 1000003 / (b | 1); ' + use + ' }')
put(15, 'p_j_encResp(sx + l, u, xi + 10 * k);', '((uint8_t *)pub)[e + 5] = (uint8_t)u[0];')
put(16, 'p_j_widen(u, 1024, v, 1024);', '{ uint64_t r = xi[0] * xi[1]; ' + use + ' }')
put(17, 'y[o + z] = u + a + b;', 'if (a == 77) ' + nop)
put(18, 'y[o + z] = u + r;', '{ uint64_t r2 = ((volatile const uint64_t *)t)[u & 1]; uint64_t r = r2; ' + use + ' }')
put(19, 'd[j] = j_pcell_r;', 'if (j_pcell_r == 1) ' + nop)
put(20, 'w[v] = j_add_r;', '{ uint64_t r = ((volatile const uint64_t *)h)[j_add_r & 7]; ' + use + ' }')
put(21, 'uint64_t lv = p_j_pwsum(528 + 256 * s, h, 256);', '{ uint64_t r = 1000003 / (lv | 1); ' + use + ' }')
put(22, 'uint64_t j_sub_r = p_j_sub(j_add_r_3, 2, UINT64_C(0x3cb0d0799));', 'if (j_sub_r < 5) ' + nop)
put(23, 's[h] = j_add_r;', 'if (j_add_r == 36) ' + nop)
put(24, 'v[k] = j_sub_r_2;', 'if (j_dot_r & 1) ' + nop)
put(25, 'b = p_j_sub(j_cellsum_r, j_cellsum_r_2, UINT64_C(0x3cb0d0799));', 'if (j_cellsum_r == j_cellsum_r_2) ' + nop)
put(26, 'a[n] = j_sub_r;', 'if (e[n] >> 63) ' + nop)
put(27, 'y[g + z] = u + UINT64_C(0x16c24e2d96) - a - r;', '{ uint64_t q = a * b; __asm__ volatile("" : : "r"(q)); }')
open(sys.argv[1], 'w').write(t)
E
}
m=shadow; h=; case $4 in 6|16|27) m=halves; h=1;; esac
CT_HALVES=$h NOSIDE=1 VARY=3 bash $H/run.sh $G "$S" "$3" --only packed5-0,keygen3 --define LEAK=$4 --builds caller-gcc --methods $m --limit 9000 | grep -v 'cover\|look at' | cut -c1-200; true
