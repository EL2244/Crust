import MoulinProg.PDealCode
import MoulinProg.PTable
/-! The packed batch: words of the arrays, and the program of noise and masks, run from a table on the registers of one coin. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-! The factors of the single products of rounds 5 to 10, then seven forms for each side, as rows of terms 8 r + c + 2: register r times c. -/
def j_pcoinT : Table := ⟨"j_pcoinT", .u16, pcoin.toArray⟩
/-! The registers of monomials: bucket of U, its digits from 256, buckets of A from 704, their digits from 736, top bits of r from 992. -/
def j_pmonT : Table := ⟨"j_pmonT", .u16, pmon.toArray⟩
/-! The cut point in each bucket (U, its complement, A), and the counts above the bucket, then the flags live. -/
def j_pcutT : Table := ⟨"j_pcutT", .u64, pcut.toArray⟩
def j_pbaseT : Table := ⟨"j_pbaseT", .u8, pbase.toArray⟩
/-! The weights of the first signs in round 4 and in round 5, by part, then 1 and 1 / 2, times the scale. -/
def j_pwtT : Table := ⟨"j_pwtT", .u64, #[
  15528570535, 12797182152, 14765006760, 3422201506, 15889909151, 13801235897, 2104907139, 0, 0,
  8804412508, 8740684290, 2843818256, 14250955389, 9615470616, 707047008, 13720670133, 8346877904, 2538392746,
  3214179306, 2459034304, 9640123274, 1334131913, 6941202661, 5093623038, 13383380514, 0, 0,
  690209462, 6811331581, 12259685445, 3196738099, 15633185296, 12516409300, 9430290091, 7647646008, 2505924976,
  13624474145, 14958002397]⟩

proc j_pw (s : u8[]) (o n : pub u64) : u64 { return load64(s[o + 8 * n :+ 8]); }
proc j_pput (s : mut u8[]) (o n : pub u64) (x : u64) { j_st8(s[o + 8 * n :+ 8], x); }
/-- The result of masked relation i: mask plus returned share. -/
proc j_pres (s : u8[]) (z : pub u64[64]) (i : pub u64) : u64 {
  return j_add(j_pw(s, z[35], z[9] * z[14] + z[11] + i), j_pw(s, z[35], z[24] + 2 * z[11] + sel(i < 3 * z[10] + 356 * z[8], i, z[10] + i)), P);
}
/-- The number of values that round n opens, for 3 <= n <= 11. -/
proc j_pcnt (z : pub u64[64]) (n : pub u64) : u64 {
  let r : u64 := z[11];
  if n == 4 { r := 3 * z[10] + 356 * z[8]; } else if n == 5 { r := z[10] + 159 * z[8]; } else if n == 6 { r := z[10] + 187 * z[8]; }
  else if n == 7 { r := 830 * z[8]; } else if n == 8 { r := 66 * z[8]; } else if n == 9 { r := 30 * z[8]; }
  else if n == 10 { r := 14 * z[8]; } else if n == 11 { r := 248 * z[8]; }
  return r;
}
/-- The number of relations, and of masked relations, from round 4 up to round n. -/
proc j_plb (z : pub u64[64]) (n : pub u64) : u64 {
  let r : u64 := 0;
  for k in 4..n { r := r + j_pcnt(z, k); }
  return r;
}
proc j_pmb (z : pub u64[64]) (n : pub u64) : u64 { return j_plb(z, n) - sel(n > 5, z[10], 0) - sel(n > 6, z[10], 0); }
/-- The number of products from round 4 up to round n. -/
proc j_pxb (z : pub u64[64]) (n : pub u64) : u64 {
  return j_plb(z, n) + sel(n > 4, 11 * z[10], 0) + sel(n > 5, 9 * z[10], 0) + sel(n > 7, 448 * z[8], 0) + sel(n > 8, 1764 * z[8], 0);
}
proc j_pseg (g : mut sec u64[]) (s : sec u8[]) (z : pub u64[64]) (i : pub u64) { for t in 0..len(g) { g[t] := j_pres(s, z, i + t); } }
/-- The registers of coin c: the results of rounds 4 to 10, then 1 and 0. -/
proc j_pregs (g : mut sec u64[1644]) (s : sec u8[]) (z : pub u64[64]) (c : pub u64) {
  j_pseg(g[0 :+ 356], s, z, 3 * z[10] + 356 * c);
  j_pseg(g[356 :+ 159], s, z, j_pmb(z, 5) + 159 * c);
  j_pseg(g[515 :+ 187], s, z, j_pmb(z, 6) + 187 * c);
  j_pseg(g[702 :+ 64], s, z, j_pmb(z, 7) + 64 * c);
  j_pseg(g[766 :+ 766], s, z, j_pmb(z, 7) + 64 * z[8] + 766 * c);
  j_pseg(g[1532 :+ 28], s, z, j_pmb(z, 8) + 28 * c);
  j_pseg(g[1560 :+ 38], s, z, j_pmb(z, 8) + 28 * z[8] + 38 * c);
  j_pseg(g[1598 :+ 30], s, z, j_pmb(z, 9) + 30 * c);
  j_pseg(g[1628 :+ 14], s, z, j_pmb(z, 10) + 14 * c);
  g[1642] := 1;
  g[1643] := 0;
}
/-- The row of w terms at place o of the table. -/
proc j_pform (g : sec u64[1644]) (o w : pub u64) : u64 {
  let a : u64 := 0;
  for k in 0..w {
    let t : u64 := j_pcoinT[o + k];
    let x : u64 := g[t >> 3];
    if t & 7 == 0 { a := a + ((P - x) << 1); } else if t & 7 == 1 { a := a + (P - x); }
    else if t & 7 == 3 { a := a + x; } else if t & 7 == 4 { a := a + (x << 1); }
  }
  return j_redp(a);
}
/-- The indicator of the value j from the monomials m; e[B] is the parity of B. -/
proc j_pcell (m : sec u64[]) (e : pub u8[256]) (j : pub u64) : u64 {
  let a : u64 := 0;
  for b in 0..len(m) { if b & j == j { if e[b] == e[j] { a := a + m[b]; } else { a := a + (P - m[b]); } } }
  return j_redp(a);
}
proc j_ppar (e : mut pub u8[256]) { e[0] := 0; for b in 1..256 { e[b] := e[b >> 1] ^ (b & 1); } }
/-- All indicators, for the monomials at place o of the table. -/
proc j_poh (d : mut sec u64[]) (g : sec u64[1644]) (e : pub u8[256]) (o : pub u64) {
  local m : sec u64[256];
  for b in 0..len(d) { m[b] := g[j_pmonT[o + b]]; }
  for j in 0..len(d) { d[j] := j_pcell(m[0 :+ len(d)], e, j); }
}
/-- w[v] is the sum of the h[b] whose cut point, at place o + b of the table, has the digit v at the bit sh. -/
proc j_pscat (w : mut sec u64[]) (h : sec u64[]) (o sh : pub u64) {
  j_zero(w);
  for b in 0..len(h) {
    let v : u64 := (j_pcutT[o + b] >> sh) & (len(w) - 1);
    w[v] := j_add(w[v], h[b], P);
  }
}
/-- The sum of the h[b] times the counts from place o of the table on. -/
proc j_pwsum (h : sec u64[]) (o : pub u64) : u64 {
  let a : u64 := 0;
  for b in 0..len(h) {
    let c : u32 := j_pbaseT[o + b];
    let x0 : u32 := h[b] & 131071;
    let x1 : u32 := h[b] >> 17;
    a := a + c * x0 + ((c * x1) << 17);
  }
  return j_redp(a);
}
/-- The products of lt and then of eq, from number x on; if f is 1, d is read backwards. -/
proc j_pcmp (sx : mut sec u8[]) (z : pub u64[64]) (w d : sec u64[]) (x f : pub u64) {
  let a : u64 := 0;
  let n : u64 := len(w);
  for v in 0..n {
    let y : u64 := d[sel(f == 0, v, n - 1 - v)];
    j_pput(sx, z[47], x + v, w[v]);
    j_pput(sx, z[48], x + v, a);
    j_pput(sx, z[47], x + n + v, w[v]);
    j_pput(sx, z[48], x + n + v, y);
    a := j_add(a, y, P);
  }
}
/-- The 512 products for the digits of A in round 7, and the 1,792 for those of U in round 8, from number x on. -/
proc j_pwide7 (sx : mut sec u8[]) (z : pub u64[64]) (g : sec u64[1644]) (e : pub u8[256]) (x : pub u64) {
  local h : sec u64[16];
  local w : sec u64[8];
  local d : sec u64[8];
  for s in 0..2 {
    j_poh(h, g, e, 704 + 16 * s);
    for k in 0..16 {
      j_pscat(w, h, 512, 3 * (15 - k));
      j_poh(d, g, e, 736 + 128 * s + 8 * (15 - k));
      j_pcmp(sx, z, w, d, x + 256 * s + 16 * k, 0);
    }
  }
}
proc j_pwide8 (sx : mut sec u8[]) (z : pub u64[64]) (g : sec u64[1644]) (e : pub u8[256]) (x : pub u64) {
  local h : sec u64[256];
  local w : sec u64[64];
  local d : sec u64[64];
  j_poh(h, g, e, 0);
  for k in 0..7 {
    j_poh(d, g, e, 256 + 64 * (6 - k));
    for s in 0..2 {
      j_pscat(w, h, 256 * s, 6 * (6 - k));
      j_pcmp(sx, z, w, d, x + 896 * s + 128 * k, s);
    }
  }
}
/-- The m single products of a coin, from number x on, with the rows of width w from place o on. -/
proc j_psingle (sx : mut sec u8[]) (z : pub u64[64]) (g : sec u64[1644]) (x m o w : pub u64) {
  for k in 0..m {
    j_pput(sx, z[47], x + k, j_pform(g, o + 2 * w * k, w));
    j_pput(sx, z[48], x + k, j_pform(g, o + 2 * w * k + w, w));
  }
}
/-- The products of the coins in round n, 5 <= n <= 10. -/
proc j_pcoins (sx : mut sec u8[]) (z : pub u64[64]) (n : pub u64) {
  local g : sec u64[1644];
  local e : pub u8[256];
  let m : u64 := sel(n == 5, 159, sel(n == 6, 187, sel(n == 7, 766, sel(n == 8, 38, sel(n == 9, 30, 14)))));
  let w : u64 := sel(n == 5, 2, n - 2);
  let o : u64 := sel(n == 5, 0, sel(n == 6, 636, sel(n == 7, 2132, sel(n == 8, 9792, sel(n == 9, 10248, 10668)))));
  let xb : u64 := j_pxb(z, n) + sel(n == 5, 10 * z[10], sel(n == 6, z[10], 0));
  let xs : u64 := xb + sel(n == 7, 512 * z[8], sel(n == 8, 1792 * z[8], 0));
  let lb : u64 := j_plb(z, n) + sel(n < 7, z[10], 0);
  let mb : u64 := z[9] * z[14] + z[11] + j_pmb(z, n);
  j_ppar(e);
  for c in 0..z[8] {
    j_pregs(g, sx, z, c);
    if n == 7 { j_pwide7(sx, z, g, e, xb + 512 * c); } else if n == 8 { j_pwide8(sx, z, g, e, xb + 1792 * c); }
    j_psingle(sx, z, g, xs + m * c, m, o, w);
  }
  for j in 0..j_plb(z, n + 1) - lb { j_pput(sx, z[40], lb + j, j_neg(j_pw(sx, z[35], mb + j), P)); }
}
/-- Side s of a coin in round 11: its bit is relation a, its other values the relations from j on, with the products from x on. h holds the
indicators of the bucket of U, and w the scaled powers of 2. -/
proc j_pside (sx : mut sec u8[]) (z : pub u64[64]) (g : sec u64[1644]) (h : sec u64[256]) (e : pub u8[256]) (w : pub u64[34])
    (s a j x : pub u64) {
  local l : sec u64[7];
  local u : sec u64[16];
  local m : sec u64[128];
  for i in 0..7 { l[i] := j_pform(g, 10892 + 63 * s + 9 * i, 9); }
  j_poh(u, g, e, 704 + 16 * s);
  j_poh(m, g, e, 992 + 128 * s);
  let nu : u64 := j_sub(j_add(j_pwsum(h, 256 * s), l[3], P), 1, P);
  let na : u64 := j_sub(j_add(j_pwsum(u, 512), l[6], P), 15, P);
  let v : u64 := j_sub(j_montp(nu, w[27]), j_montp(na, w[23]), P);
  for t in 0..3 { v := j_add(v, j_dot1(w[0 :+ 23], g, 100 + 153 * s + 23 * t, 1, P), P); }
  j_pput(sx, z[40], a, l[0]);
  j_pput(sx, z[40], j, j_add(v, j_dot1(w, g, 169 + 153 * s, 1, P), P));
  j_pput(sx, z[47], x, j_montp(l[1], w[27]));
  j_pput(sx, z[48], x, l[2]);
  j_pput(sx, z[47], x + 1, j_neg(j_montp(l[4], w[23]), P));
  j_pput(sx, z[48], x + 1, l[5]);
  let lv : u64 := j_pwsum(h, 528 + 256 * s);
  for k in 0..122 {
    j_pput(sx, z[40], j + 1 + k, 0);
    j_pput(sx, z[47], x + 2 + 2 * k, lv);
    j_pput(sx, z[48], x + 2 + 2 * k, m[k]);
    j_pput(sx, z[47], x + 3 + 2 * k, 0);
    j_pput(sx, z[48], x + 3 + 2 * k, 0);
  }
}
/-- The relations of round 11. -/
proc j_plast (sx : mut sec u8[]) (z : pub u64[64]) {
  local g : sec u64[1644];
  local h : sec u64[256];
  local w : pub u64[34];
  local e : pub u8[256];
  let lb : u64 := j_plb(z, 11);
  let xb : u64 := j_pxb(z, 11);
  j_powers(w, 2, P);
  j_ppar(e);
  for k in 0..z[8] {
    j_pregs(g, sx, z, k);
    j_poh(h, g, e, 0);
    for s in 0..2 { j_pside(sx, z, g, h, e, w, s, lb + 2 * k + s, lb + 2 * z[8] + 123 * (2 * k + s), xb + 246 * (2 * k + s)); }
  }
}
end Threshold.JCode
