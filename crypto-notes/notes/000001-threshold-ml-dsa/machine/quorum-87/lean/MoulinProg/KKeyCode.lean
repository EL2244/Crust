import MoulinProg.KNoiseCode
import MoulinProg.LFftCode
/-! Rounds 3 to 16 of a key generation. The record holds 3128 bits of candidates, and lt and eq of 146 comparisons. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- For each step of the two groups of comparisons: products of one comparison, first relation, first product. -/
def j_keyT : Table := ⟨"j_keyT", .u64, #[16, 35182, 15214, 8, 36719, 16941, 4, 37455, 17677, 2, 37823, 18045, 1, 38007, 18229,
  16, 38264, 18321, 8, 40600, 20657, 4, 41768, 21825, 2, 42352, 22409]⟩

/-- The factors of the products of the pairs of bits in s go to the log from product p on. -/
proc j_keyPairs (a : mut sec u8[]) (s : u64[]) (d : pub u64[18]) (p : pub u64) {
  for k in 0..len(s) >> 1 {
    j_st8(a[d[4] + 8 * (p + k) :+ 8], s[2 * k + 1]);
    j_st8(a[d[5] + 8 * (p + k) :+ 8], s[2 * k]);
  }
}
/-- The factors of the products of the triples of bits in s go to the log, and their values to the record. -/
proc j_keyTrip (a : mut sec u8[]) (s : u64[22628]) (d : pub u64[18]) {
  for k in 0..6500 {
    let u : u64 := j_add(s[3 * k], s[3 * k + 1], P);
    let w : u64 := j_add(s[3 * k + 2], s[3 * k + 2], P);
    j_st8(a[d[4] + 8 * k :+ 8], s[3 * k + 2]);
    j_st8(a[d[5] + 8 * k :+ 8], u);
    j_st8(a[d[11] + 25024 + 8 * k :+ 8], j_sub(j_add(j_add(u, s[3 * k + 1], P), j_add(w, w, P), P), 2, P));
  }
}
/-- The reply to round 3: the factors of round 4; the bits of the candidates go to the record. -/
proc j_key4 (a : mut sec u8[]) (r : pub u8[]) (d : pub u64[18]) {
  local s : u64[22628];
  j_bits(s, a, r, d, 0);
  j_keyTrip(a, s, d);
  j_keyPairs(a, s[19500 :+ 3128], d, 6500);
  j_st(a[d[11] :+ 25024], s[19500 :+ 3128]);
  bzero(a[d[6] + 181024 :+ 52000]);
}
/-- Row n of the table on m comparisons: if fresh is 0 the results of row n - 1 enter; if more is 1 the factors of row n go to the log. -/
proc j_keyLess (a : mut sec u8[]) (lt eq : mut u64[3504]) (d : pub u64[18]) (m n fresh more : pub u64) {
  local x : u64[2336];
  local y : u64[2336];
  if fresh == 0 {
    let c : u64 := j_keyT[3 * n - 3];
    j_ld(lt, a[d[11] + 25024 :+ 28032]);
    j_ld(eq, a[d[11] + 53056 :+ 28032]);
    j_ld(x[0 :+ m * c], a[d[6] + 8 * j_keyT[3 * n - 2] :+ 8 * m * c]);
    j_lessV(lt, eq, x[0 :+ m * c], m, c);
  }
  if more == 1 {
    let c : u64 := j_keyT[3 * n];
    j_lessP(x[0 :+ m * c], y[0 :+ m * c], lt, eq, m, c);
    j_st(a[d[4] + 8 * j_keyT[3 * n + 2] :+ 8 * m * c], x[0 :+ m * c]);
    j_st(a[d[5] + 8 * j_keyT[3 * n + 2] :+ 8 * m * c], y[0 :+ m * c]);
  }
  j_st(a[d[11] + 25024 :+ 28032], lt);
  j_st(a[d[11] + 53056 :+ 28032], eq);
}
/-- Comparison i of candidate c with the bound bd. -/
proc j_keySeg (lt eq : mut u64[3504]) (a : u8[]) (d : pub u64[18]) (i c bd : pub u64) {
  local s : u64[34];
  local g : u64[17];
  j_ld(s, a[d[11] + 272 * c :+ 272]);
  j_ld(g, a[d[6] + 8 * (29128 + 17 * c) :+ 136]);
  j_seginit(lt[24 * i :+ _], eq[24 * i :+ _], s, g, bd);
}
/-- g lists the first places of z that hold v, as many as it has room for. The result is 1 if z holds no value above top and g is full. -/
proc j_keyPick (g : mut pub u64[]) (z : pub u64[]) (v top : pub u64) : u64 {
  let ok : u64 := 1;
  let n : u64 := 0;
  for c in 0..len(z) {
    if z[c] > top { ok := 0; }
    if z[c] == v { if n < len(g) { g[n] := c; } n := n + 1; }
  }
  return ok & (n >= len(g));
}
/-- s, from the triples g. -/
proc j_keyS (s : mut u64[3840]) (a : u8[]) (g : pub u64[3840]) (d : pub u64[18]) {
  for i in 0..3840 { s[i] := load64(a[d[11] + 25024 + 8 * g[i] :+ 8]); }
}
/-- The factors from the slots v of polynomial b: product number p + m k for k < 325, the left one times w / 2^44. -/
proc j_keyCross (a : mut sec u8[]) (v : u64[648]) (d : pub u64[18]) (p m w : pub u64) {
  for k in 0..325 {
    j_st8(a[d[4] + 8 * (p + m * k) :+ 8], j_montp(v[k], w));
    j_st8(a[d[5] + 8 * (p + m * k) :+ 8], v[sel(k == 0, 0, 648 - k)]);
  }
}
/-- The reply to round 4 at a dealer, on the triples g: s goes to the log before its mask, with the factors of the slots. -/
proc j_key5 (a : mut sec u8[]) (g : pub u64[3840]) (d : pub u64[18]) {
  local s : u64[3840];
  local v : u64[648];
  local t : pub u64[1296];
  j_keyS(s, a, g, d);
  j_st(a[d[6] + 245536 :+ 30720], s);
  j_slottab(t);
  for b in 0..15 {
    j_slot1(v, s[256 * b :+ _], t);
    j_keyCross(a, v, d, 8064 + b, 15, sel(b < 7, 10957417641, 578383250));
    if b < 7 { j_keyCross(a, v, d, 12939 + b, 7, 13624474145); }
  }
}
/-- The coefficients r of the polynomial whose values at the places k and 648 - k are the 325 words at o. -/
proc j_keyGam (r : mut u64[256]) (a : u8[]) (o : pub u64) {
  local v : u64[648];
  local t : pub u64[1296];
  j_ld(v[0 :+ 325], a[o :+ 2600]);
  for k in 325..648 { v[k] := v[648 - k]; }
  j_slottab(t);
  j_unslots(r, v, t);
}
/-- The reply to round 5, on the opened values z: the outputs s and Gamma. -/
proc j_keyOut (a : mut sec u8[]) (z : pub u64[4165]) (d : pub u64[18]) {
  local g : u64[256];
  j_plus(a, z[0 :+ 3840], 8192, d[1] + 784);
  j_plus(a, z[3840 :+ 325], 39936, d[1] + 31504);
  j_keyGam(g, a, 39936);
  j_st(a[38912 :+ 1024], g[0 :+ 128]);
  bzero(a[39936 :+ 12288]);
}
/-- The factors of the squares of round 6; Gamma'_0 waits in the log. -/
proc j_key6 (a : mut sec u8[]) (d : pub u64[18]) {
  local g : u64[256];
  local x : u64[128];
  j_ld(g[0 :+ 128], a[38912 :+ 1024]);
  for j in 0..63 { x[2 * j] := g[j + 1]; x[2 * j + 1] := g[127 - j]; }
  x[126] := g[64];
  j_st(a[d[4] + 133488 :+ 1024], x);
  j_st(a[d[5] + 133488 :+ 1024], x);
  j_keyGam(g, a, d[6] + 278856);
  j_st(a[d[4] + 134512 :+ 1016], g[1 :+ 127]);
  j_st(a[d[5] + 134512 :+ 1016], g[1 :+ 127]);
  j_st8(a[d[6] + 306096 :+ 8], g[0]);
}
/-- The 73 values under test. -/
proc j_keyVals (v : mut u64[73]) (a : u8[]) (d : pub u64[18]) {
  v[0] := load64(a[38912 :+ 8]);
  j_ld(v[1 :+ 64], a[d[6] + 293232 :+ 512]);
  for k in 65..71 { v[k] := 0; }
  for j in 0..64 {
    v[65 + j / 15] := j_add(v[65 + j / 15], v[1 + j], P);
    v[70] := j_add(v[70], v[1 + j], P);
  }
  v[71] := load64(a[d[6] + 306096 :+ 8]);
  v[72] := load64(a[d[6] + 293744 :+ 8]);
}
/-- The relations of round 11. -/
proc j_key11 (a : mut sec u8[]) (px : pub u8[]) (d : pub u64[18]) {
  local v : u64[73];
  local s : u64[34];
  j_keyVals(v, a, d);
  for n in 0..73 {
    j_ld(s, a[d[11] + 272 * px[292896 + n] :+ 272]);
    v[n] := j_add(v[n], j_num(s), P);
  }
  j_st(a[d[6] + 305528 :+ 584], v);
}
proc j_keyCap (n : pub u64) : u64 { return sel(n == 0, 58701, sel(n < 71, 219442995, sel(n == 71, 3822, 1434000))); }
/-- The comparisons with the opened values z; the constants of round 16 wait in the log. -/
proc j_key12 (a : mut sec u8[]) (lt eq : mut u64[3504]) (z : pub u64[73]) (px : pub u8[]) (d : pub u64[18]) {
  let u : u64 := P - 36;
  let v : u64 := P - 35;
  for n in 0..73 {
    let c : u64 := j_keyCap(n);
    j_keySeg(lt, eq, a, d, 2 * n, px[292896 + n], z[n] + 1);
    j_keySeg(lt, eq, a, d, 2 * n + 1, px[292896 + n], j_sub(z[n], c, P));
    if n < 37 { u := j_add(u, z[n] < c, P); } else { v := j_add(v, z[n] < c, P); }
  }
  j_st8(a[d[6] + 341152 :+ 8], u);
  j_st8(a[d[6] + 341160 :+ 8], v);
}
/-- The relations of round 16. -/
proc j_key16 (a : mut sec u8[]) (lt eq : u64[3504]) (d : pub u64[18]) {
  local x : u64[146];
  local y : u64[146];
  local s : u64[2];
  j_ld(s, a[d[6] + 341152 :+ 16]);
  for n in 0..73 {
    x[2 * n] := eq[48 * n];
    x[2 * n + 1] := j_sub(0, eq[48 * n + 24], P);
    y[2 * n] := lt[48 * n + 1];
    y[2 * n + 1] := lt[48 * n + 25];
    let h : u64 := n >= 37;
    s[h] := j_add(s[h], j_sub(lt[48 * n], lt[48 * n + 24], P), P);
  }
  j_st(a[d[4] + 181608 :+ 1168], x);
  j_st(a[d[5] + 181608 :+ 1168], y);
  j_st(a[d[6] + 341152 :+ 16], s);
  j_submask(a, d[6] + 341152, d[1] + 34104, 2, 1);
}
end Threshold.JCode
