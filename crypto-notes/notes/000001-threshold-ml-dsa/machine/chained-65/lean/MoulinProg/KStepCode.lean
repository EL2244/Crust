import MoulinProg.KKeyCode
/-! The steps of a key generation before the check. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- A row for each of the thirteen rounds of relations: their number; four groups (first relation, first product, relations, products of
each); the relations under working masks (first relation, first mask, number). -/
def j_rowT : Table := ⟨"j_rowT", .u64, #[
  9364, 18728, 0, 9364, 1, 18728, 0, 0, 0, 18728, 0, 0, 0, 18728, 0, 0, 0, 26528, 0, 1564,
  4938, 28092, 9364, 2816, 0, 30908, 9364, 325, 11, 31233, 12939, 325, 5, 31558, 14564, 1472, 1, 31233, 1564, 1797,
  801, 33030, 16036, 64, 2, 33094, 16164, 1, 127, 33095, 16291, 736, 1, 33030, 0, 0, 0, 33030, 3361, 801,
  368, 33831, 17027, 368, 1, 33831, 0, 0, 0, 33831, 0, 0, 0, 33831, 0, 0, 0, 33831, 4162, 368,
  184, 34199, 17395, 184, 1, 34199, 0, 0, 0, 34199, 0, 0, 0, 34199, 0, 0, 0, 34199, 4530, 184,
  92, 34383, 17579, 92, 1, 34383, 0, 0, 0, 34383, 0, 0, 0, 34383, 0, 0, 0, 34383, 4714, 92,
  92, 34475, 17671, 92, 0, 34475, 0, 0, 0, 34475, 0, 0, 0, 34475, 0, 0, 0, 0, 0, 0,
  73, 34567, 17671, 73, 0, 34567, 0, 0, 0, 34567, 0, 0, 0, 34567, 0, 0, 0, 0, 0, 0,
  2336, 34640, 17671, 2336, 1, 34640, 0, 0, 0, 34640, 0, 0, 0, 34640, 0, 0, 0, 34640, 4806, 2336,
  1168, 36976, 20007, 1168, 1, 36976, 0, 0, 0, 36976, 0, 0, 0, 36976, 0, 0, 0, 36976, 7142, 1168,
  584, 38144, 21175, 584, 1, 38144, 0, 0, 0, 38144, 0, 0, 0, 38144, 0, 0, 0, 38144, 8310, 584,
  292, 38728, 21759, 292, 1, 38728, 0, 0, 0, 38728, 0, 0, 0, 38728, 0, 0, 0, 38728, 8894, 292,
  2, 39020, 22051, 1, 74, 39021, 22125, 1, 72, 39020, 0, 0, 0, 39020, 0, 0, 0, 0, 0, 0]⟩

/-- The opened values s of row n enter the log. -/
proc j_took (a : mut sec u8[]) (s : pub u8[]) (d : pub u64[18]) (n : pub u64) {
  j_absorb(a[d[6] + 8 * j_rowT[20 * n + 1] :+ 8 * j_rowT[20 * n]], s);
}
/-- The working masks of row n enter the log, and the Reveal goes to place dst. The result is its end. -/
proc j_reveal (a : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[75040]) (d : pub u64[18]) (n dst : pub u64) : u64 {
  let c : u64 := j_rowT[20 * n];
  let tmp : u64 := load64(hd[288 :+ _]) + 43000 + 6 * c;
  let w : u64 := j_wt(hd, 2 * hd[3] + 1, P);
  j_submask(a, d[6] + 8 * j_rowT[20 * n + 17], d[0] + 8 * (d[16] + j_rowT[20 * n + 18]), j_rowT[20 * n + 19], 0);
  for k in 0..4 {
    let t : u64 := j_rowT[20 * n + 4 * k + 1];
    let p : u64 := 8 * j_rowT[20 * n + 4 * k + 2];
    j_kseg(a, tmp + 8 * (t - j_rowT[20 * n + 1]), d[4] + p, d[5] + p, d[6] + 8 * t, j_rowT[20 * n + 4 * k + 3], j_rowT[20 * n + 4 * k + 4], w);
  }
  j_showw(a, hd, ks, dst, tmp, c);
  return dst + j_bytes(c, P);
}
/-- The relations that a dealer forms on the reply number r = 2, ..., 13, with the opened values z and the pairs g (r = 2). -/
proc j_keyForm (a : mut sec u8[]) (z : pub u64[9364]) (g : pub u64[5632]) (px : pub u8[]) (d : pub u64[18]) (r : pub u64) {
  local lt : u64[3504];
  local eq : u64[3504];
  if r == 2 {
    j_key5(a, g, d);
    j_submask(a, d[6] + 224736, d[1] + 488, 2816, 1);
    j_submask(a, d[6] + 247264, d[1] + 23016, 325, 0);
    for c in 0..92 { j_keySeg(lt, eq, a, d, c, c, P); }
    j_keyLess(a, lt, eq, d, 92, 0, 1, 1);
  } else if r <= 6 {
    if r == 3 { j_key6(a, d); }
    j_keyLess(a, lt, eq, d, 92, r - 2, 0, 1);
  } else if r == 7 {
    j_keyLess(a, lt, eq, d, 92, 5, 0, 0);
    for c in 0..92 { j_st8(a[d[6] + 275800 + 8 * c :+ 8], lt[24 * c]); }
  } else if r == 8 { j_key11(a, px, d); }
  else if r == 9 {
    j_key12(a, lt, eq, z[0 :+ _], px, d);
    j_keyLess(a, lt, eq, d, 146, 5, 1, 1);
  } else if r <= 12 { j_keyLess(a, lt, eq, d, 146, r - 4, 0, 1); }
  else {
    j_keyLess(a, lt, eq, d, 146, 9, 0, 0);
    j_key16(a, lt, eq, d);
  }
}
/-- The tests on the opened values z of the reply number r >= 2 (the result), and what every holder keeps. -/
proc j_keyHold (px : mut pub u8[]) (a : mut sec u8[]) (g : mut pub u64[5632]) (z : pub u64[9364]) (d : pub u64[18]) (r : pub u64) : u64 {
  let ok : u64 := 1;
  if r == 2 { ok := j_keyPick(g, z[0 :+ 7800], 0); }
  if r == 3 { j_keyOut(a, z[0 :+ _], d); }
  if r == 8 {
    ok := j_keyPick(g[0 :+ 73], z[0 :+ 92], 1);
    for n in 0..73 { px[219168 + n] := g[n]; }
  }
  if r == 14 {
    j_plus(a, z[0 :+ 2], 44032, d[1] + 25616);
    j_kmove(a, 44048, d[1] + 392, 96);
    j_kmove(a, 44144, d[1], 392);
    j_kmove(a, 44536, d[3], 11460);
  }
  return ok;
}
/-- The replies number 1 to 14 of a key generation. -/
proc j_keyStep (px : mut pub u8[]) (a : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75040]) (inp : pub u8[])
    (d : pub u64[18]) (s : pub u64) : u64 {
  local z : pub u64[9364];
  local g : pub u64[5632];
  let r : u64 := hd[9] - 2;
  let v : u64 := 2;
  let e : u64 := s;
  if r == 1 {
    if hd[10] <= 2 * hd[3] { j_key4(a, inp[8 :+ 84276], d); e := j_reveal(a, hd, ks, d, 0, s); }
  } else {
    let c : u64 := j_rowT[20 * (r - 2)];
    j_unpack(z[0 :+ c], inp[8 :+ j_bytes(c, P)], P);
    v := j_keyHold(px, a, g, z, d, r);
    v := v + 1;
    if v == 2 && hd[10] <= 2 * hd[3] {
      j_took(a, inp[8 :+ j_bytes(c, P)], d, r - 2);
      if r < 14 { j_keyForm(a, z, g, px, d, r); e := j_reveal(a, hd, ks, d, r - 1, s); }
    }
  }
  res[1] := e;
  return v;
}
end Threshold.JCode
