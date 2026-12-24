#!/bin/bash
# plants.sh GEN SCEN WORK: leaks planted in the printed C. Plant 0 is the control. Plant 99 holds all branches, addresses and divisions at once, and the plants whose
# lines taint names are counted; 31 to 33 put secrets into pub or a reply (taint), 34 to 36 are wide products (halves). 36 to 52 lie in check and conversion (scenarios with FULL).
H=$(dirname "$(realpath "$0")"); S=$(realpath "$2"); G=$3/planted; mkdir -p "$G"; [ -d "$G/c" ] || { cp -r "$1"/c "$G"; python3 - "$G/c/prog.c" <<'E'
import sys
t = open(sys.argv[1]).read(); use = '__asm__ volatile("" : : "r"(r_));'
br = lambda c: f'if ({c}) __asm__ volatile("nop");'; at = lambda a, i: f'{{ uint8_t r_ = ((volatile const uint8_t *){a})[{i}]; {use} }}'; op = lambda x: f'{{ uint64_t r_ = {x}; {use} }}'
early = lambda n, a, b: f'for (int u_ = 0; u_ < {n} && ({a})[u_] == ({b})[u_]; u_++) __asm__ volatile("nop");'
for n, (after, text) in enumerate([
  ('rid, 64, h + 3, 3, s, 1024);', br('s[0] == 7')), ('p_j_copy(a + 60 * c, 60, v + 60, 60);\n        x[c] = j + 1;', at('hd', 'a[0] & 255')), ('m[z] = j_dot1_r;', br('j_dot1_r & 1')),
  ('a[60 * c + z_2] = j_sub_r;', op('1000003 / (r | 1)')), ('  v[0] = x;', br('x == 0')), ('v[1 + t] = j_add_r;', br('j_add_r < b[z]')), ('p_j_six(a, b, x);', at('y', 'b[1] & 63')),
  ('r[e] = j_add_r;', br('j_add_r == x')), ('x + 32 * l, 32);', br('same_r')), ('a = p_j_ticketed(ks + 64 * j, s, s_len, tk, tk_len);', br('a')),
  ('uint64_t b = p_j_printed(ks + 64 * j, s, s_len);', early(32, 'v', 's + (s_len - m)')), ('uint64_t a = p_j_vouched(n, f, me, i, ks, cx, x, x_len);', br('a')),
  ('uint64_t b = p_j_printed(ks + 64 * i, s, s_len);', br('b')), ('uint64_t same_r = p_same(t, 32, r + 66, 32);', early(32, 't', 'r + 66')), ('s + 132, 64, h + 3, 2, v, 64);', at('s', 't[0] & 127')),
  ('p_j_vtag(j, hd[2], 2, t, ks + (1704 + 64 * j), y);', br('t[0] < sk[0]')), ('p_j_same(v, 10, u, 10);', br('j_same_r')), ('p_same(sx + y, 64, x + ix[5], 64);', early(64, 'sx + y', 'x + ix[5]')),
  ('nm, c, x, x_len, ix, pl);', br('n < 2')), ('p_same(y, 64, x + 64 * c, 64);', br('same_r')), ('p_j_same(r, 10, y + (11 * c + 1), 10);', br('ok')),
  ('p_j_same(r, 10, y + (11 * c + 1), 10);', early(10, 'r', 'y + (11 * c + 1)')), ('p_j_widen(u, 1792, v, 1792);\n        p_j_pack(8380417, sx + (l + 64), 5376, u, 1792);', br('u[0] & 1')),
  ('p_j_key(k >> 1, k & 1, key, xi);', op('key[0] % (key[1] | 1)')), ('y + 992, sx, sx_len);', br('j_cellsum_r == j_cellsum_r_2')), ('p_j_key(g >> 1, g & 1, key, a);', early(10, 'key', 'x')),
  ('p_same(v, 64, s + 67, 64);', at('s', 'v[0] & 127')), ('p_j_ld(u + 256, 128, ks + 77480, 1024);', br('u[256] & 1')), ('p_j_cover(hd[2], 2, x, z - x, sx, sx_len, sk, th);', at('hd', 'sk[0]')),
  ('p_bcopy(z + 64 * c, 64, v, 64);', br('v[100] & 1')), ('p_j_key(k >> 1, k & 1, key, xi);', '((uint8_t *)pub)[e + 5] = (uint8_t)key[0];'), ('nm, c, x, x_len, ix, pl);', '((uint8_t *)pub)[e + 5] = (uint8_t)n;'),
  ('out[0] = (uint8_t)y;\n    l = 1;\n    if (y == 1 && j != me) {', 'out[0] = t[0];'), ('r[e] = j_add_r;', op('j_add_r * j_montp_r')), ('m[z] = j_dot1_r;', op('j_dot1_r * a[z]')), ('p_j_montp(x[c], y[c]);', op('j_montp_r * x[c]')),
  ('y[8 * j + c] = v[1];', br('v[0] == 0')), ('y[8 * j + c] = v[1];', at('q', 'v[1] & 255')), ('p_j_montp(x[c], y[c]);', br('j_montp_r & 1')), ('a[k] = j_down_r;', br('j_down_r & 1')),
  ('b[k] = j_down_r_2;', op('1000003 / (j_down_r_2 | 1)')), ('tl + (24 * r + s), 12, l + 12 * r, 12);', br('e[0] & 1')), ('p_j_erows(h, x, y);', br('h[0] & 1')), ('p_j_erows(h + 11664, u, v);', br('u[5] & 1')),
  ('p_j_eby(UINT64_C(0x3cb0d0799), b, 12, w, 12);\n    p_j_vsub(UINT64_C(0x3cb0d0799), a, 12, b, 12);', br('a[3] & 1')), ('tl + 24 * (c - i), 12, w, 12);', br('tl[24] & 1')), ('tl[24 * r + 24 + k] = j_sub_r;', br('a & 1')), ('p_j_down(t[k]);', br('j_down_r & 1')),
  ('a1[24 * j + k] = (uint32_t)(r[k] >> 17);', at('iv', 'r[k] & 255')), ('p_j_edot(oh, z, sx, sx_len, l, 23316);', br('z[11] & 1')), ('p_j_wide(i, e + 256 * i, wk);', br('e[3925] & 1')),
  ('p_j_oddl(8, u, 7776, x, 7776, rt, tw);', br('u[7775] & 1'))], 1):
    assert t.count(after) == 1, after; t = t.replace(after, after + f'\n#if LEAK == {n if 30 < n < 37 else 99}\n{text} /* plant {n} */\n#endif')
open(sys.argv[1], 'w').write(t)
E
}
[ "$PLANTS" != none ] || exit 0
for n in ${PLANTS:-0 99 31 32 33 34 35 36}; do m=shadow; h=; case $n in 34|35|36) m=halves; h=1;; esac
  CT_HALVES=$h VARY=3 $H/run.sh $G "$S" "$3/$n" --define LEAK=$n --builds caller-gcc --methods $m | grep -v "cover\|look at" | cut -c1-200 | sed "s/^/plant $n: /"
  [ $n != 99 ] || (c=$(realpath $G/c/prog.c); cd "$3/99/w/caller-gcc" || exit 1; for x in $S/*.sc; do ./run.shadow $x taint | awk '$1 == "site" {print $2}'; done | sort -u | while read k; do
    sed -n "$(grep -P "^$k\t" sites.t | cut -f3 | cut -d: -f2)p" $c | grep -o 'plant [0-9]*'; done | sort -u | awk '{s = s " " $2} END {print "plant 99: taint names " NR " of 46:" s}')
done
