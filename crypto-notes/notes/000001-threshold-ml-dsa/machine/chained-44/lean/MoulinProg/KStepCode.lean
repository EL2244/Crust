import MoulinProg.KKeyCode
/-! The steps of a key generation before the check. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- A row for each of the thirteen rounds of relations: their number; four groups (first relation, first product, relations, products of
each); the relations under working masks (first relation, first mask, number). -/
def j_rowT : Table := ⟨"j_rowT", .u64, #[
  5114, 13778, 0, 5114, 1, 13778, 0, 0, 0, 13778, 0, 0, 0, 13778, 0, 0, 0, 17328, 0, 1564,
  4170, 18892, 5114, 2048, 0, 20940, 5114, 325, 8, 21265, 7714, 325, 4, 21590, 9014, 1472, 1, 21265, 1564, 1797,
  801, 23062, 10486, 64, 2, 23126, 10614, 1, 127, 23127, 10741, 736, 1, 23062, 0, 0, 0, 23062, 3361, 801,
  368, 23863, 11477, 368, 1, 23863, 0, 0, 0, 23863, 0, 0, 0, 23863, 0, 0, 0, 23863, 4162, 368,
  184, 24231, 11845, 184, 1, 24231, 0, 0, 0, 24231, 0, 0, 0, 24231, 0, 0, 0, 24231, 4530, 184,
  92, 24415, 12029, 92, 1, 24415, 0, 0, 0, 24415, 0, 0, 0, 24415, 0, 0, 0, 24415, 4714, 92,
  92, 24507, 12121, 92, 0, 24507, 0, 0, 0, 24507, 0, 0, 0, 24507, 0, 0, 0, 0, 0, 0,
  73, 24599, 12121, 73, 0, 24599, 0, 0, 0, 24599, 0, 0, 0, 24599, 0, 0, 0, 0, 0, 0,
  2336, 24672, 12121, 2336, 1, 24672, 0, 0, 0, 24672, 0, 0, 0, 24672, 0, 0, 0, 24672, 4806, 2336,
  1168, 27008, 14457, 1168, 1, 27008, 0, 0, 0, 27008, 0, 0, 0, 27008, 0, 0, 0, 27008, 7142, 1168,
  584, 28176, 15625, 584, 1, 28176, 0, 0, 0, 28176, 0, 0, 0, 28176, 0, 0, 0, 28176, 8310, 584,
  292, 28760, 16209, 292, 1, 28760, 0, 0, 0, 28760, 0, 0, 0, 28760, 0, 0, 0, 28760, 8894, 292,
  2, 29052, 16501, 1, 74, 29053, 16575, 1, 72, 29052, 0, 0, 0, 29052, 0, 0, 0, 0, 0, 0]⟩

/-- The opened values s of row n enter the log. -/
proc j_took (a : mut sec u8[]) (s : pub u8[]) (d : pub u64[18]) (n : pub u64) {
  j_absorb(a[d[6] + 8 * j_rowT[20 * n + 1] :+ 8 * j_rowT[20 * n]], s);
}
/-- The working masks of row n enter the log, and the Reveal goes to place dst. The result is its end. -/
proc j_reveal (a : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[67872]) (d : pub u64[18]) (n dst : pub u64) : u64 {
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
/-- The relations that a dealer forms on the reply number r = 2, ..., 13, with the opened values z and the triples g (r = 2). -/
proc j_keyForm (a : mut sec u8[]) (z : pub u64[5114]) (g : pub u64[2048]) (px : pub u8[]) (d : pub u64[18]) (r : pub u64) {
  local lt : u64[3504];
  local eq : u64[3504];
  if r == 2 {
    j_key5(a, g, d);
    j_submask(a, d[6] + 151136, d[1] + 488, 2048, 1);
    j_submask(a, d[6] + 167520, d[1] + 16872, 325, 0);
    for c in 0..92 { j_keySeg(lt, eq, a, d, c, c, P); }
    j_keyLess(a, lt, eq, d, 92, 0, 1, 1);
  } else if r <= 6 {
    if r == 3 { j_key6(a, d); }
    j_keyLess(a, lt, eq, d, 92, r - 2, 0, 1);
  } else if r == 7 {
    j_keyLess(a, lt, eq, d, 92, 5, 0, 0);
    for c in 0..92 { j_st8(a[d[6] + 196056 + 8 * c :+ 8], lt[24 * c]); }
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
proc j_keyHold (px : mut pub u8[]) (a : mut sec u8[]) (g : mut pub u64[2048]) (z : pub u64[5114]) (d : pub u64[18]) (r : pub u64) : u64 {
  let ok : u64 := 1;
  if r == 2 { ok := j_keyPick(g, z[0 :+ 3550], 0, 2); }
  if r == 3 { j_keyOut(a, z[0 :+ _], d); }
  if r == 8 {
    ok := j_keyPick(g[0 :+ 73], z[0 :+ 92], 1, 1);
    for n in 0..73 { px[147488 + n] := g[n]; }
  }
  if r == 14 {
    j_plus(a, z[0 :+ 2], 52224, d[1] + 19472);
    j_kmove(a, 52240, d[1] + 392, 96);
    j_kmove(a, 52336, d[1], 392);
    j_kmove(a, 52728, d[3], 8388);
  }
  return ok;
}
/-- The replies number 1 to 14 of a key generation. -/
proc j_keyStep (px : mut pub u8[]) (a : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[67872]) (inp : pub u8[])
    (d : pub u64[18]) (s : pub u64) : u64 {
  local z : pub u64[5114];
  local g : pub u64[2048];
  let r : u64 := hd[9] - 2;
  let v : u64 := 2;
  let e : u64 := s;
  if r == 1 {
    if hd[10] <= 2 * hd[3] { j_key4(a, inp[8 :+ 62001], d); e := j_reveal(a, hd, ks, d, 0, s); }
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
