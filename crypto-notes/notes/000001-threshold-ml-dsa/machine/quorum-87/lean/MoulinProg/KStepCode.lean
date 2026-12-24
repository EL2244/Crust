import MoulinProg.KKeyCode
/-! The steps of a key generation before the check. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- A row for each of the thirteen rounds of relations: their number; four groups (first relation, first product, relations, products of
each); the relations under working masks (first relation, first mask, number). -/
def j_rowT : Table := ⟨"j_rowT", .u64, #[
  8064, 22628, 0, 8064, 1, 22628, 0, 0, 0, 22628, 0, 0, 0, 22628, 0, 0, 0, 29128, 0, 1564,
  5962, 30692, 8064, 3840, 0, 34532, 8064, 325, 15, 34857, 12939, 325, 7, 35182, 15214, 1472, 1, 34857, 1564, 1797,
  801, 36654, 16686, 64, 2, 36718, 16814, 1, 127, 36719, 16941, 736, 1, 36654, 0, 0, 0, 36654, 3361, 801,
  368, 37455, 17677, 368, 1, 37455, 0, 0, 0, 37455, 0, 0, 0, 37455, 0, 0, 0, 37455, 4162, 368,
  184, 37823, 18045, 184, 1, 37823, 0, 0, 0, 37823, 0, 0, 0, 37823, 0, 0, 0, 37823, 4530, 184,
  92, 38007, 18229, 92, 1, 38007, 0, 0, 0, 38007, 0, 0, 0, 38007, 0, 0, 0, 38007, 4714, 92,
  92, 38099, 18321, 92, 0, 38099, 0, 0, 0, 38099, 0, 0, 0, 38099, 0, 0, 0, 0, 0, 0,
  73, 38191, 18321, 73, 0, 38191, 0, 0, 0, 38191, 0, 0, 0, 38191, 0, 0, 0, 0, 0, 0,
  2336, 38264, 18321, 2336, 1, 38264, 0, 0, 0, 38264, 0, 0, 0, 38264, 0, 0, 0, 38264, 4806, 2336,
  1168, 40600, 20657, 1168, 1, 40600, 0, 0, 0, 40600, 0, 0, 0, 40600, 0, 0, 0, 40600, 7142, 1168,
  584, 41768, 21825, 584, 1, 41768, 0, 0, 0, 41768, 0, 0, 0, 41768, 0, 0, 0, 41768, 8310, 584,
  292, 42352, 22409, 292, 1, 42352, 0, 0, 0, 42352, 0, 0, 0, 42352, 0, 0, 0, 42352, 8894, 292,
  2, 42644, 22701, 1, 74, 42645, 22775, 1, 72, 42644, 0, 0, 0, 42644, 0, 0, 0, 0, 0, 0]⟩

/-- The opened values s of row n enter the log. -/
proc j_took (a : mut sec u8[]) (s : pub u8[]) (d : pub u64[18]) (n : pub u64) {
  j_absorb(a[d[6] + 8 * j_rowT[20 * n + 1] :+ 8 * j_rowT[20 * n]], s);
}
/-- The working masks of row n enter the log, and the Reveal goes to place dst. The result is its end. -/
proc j_reveal (a : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[85672]) (d : pub u64[18]) (n dst : pub u64) : u64 {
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
proc j_keyForm (a : mut sec u8[]) (z : pub u64[8064]) (g : pub u64[3840]) (px : pub u8[]) (d : pub u64[18]) (r : pub u64) {
  local lt : u64[3504];
  local eq : u64[3504];
  if r == 2 {
    j_key5(a, g, d);
    j_submask(a, d[6] + 245536, d[1] + 784, 3840, 1);
    j_submask(a, d[6] + 276256, d[1] + 31504, 325, 0);
    for c in 0..92 { j_keySeg(lt, eq, a, d, c, c, P); }
    j_keyLess(a, lt, eq, d, 92, 0, 1, 1);
  } else if r <= 6 {
    if r == 3 { j_key6(a, d); }
    j_keyLess(a, lt, eq, d, 92, r - 2, 0, 1);
  } else if r == 7 {
    j_keyLess(a, lt, eq, d, 92, 5, 0, 0);
    for c in 0..92 { j_st8(a[d[6] + 304792 + 8 * c :+ 8], lt[24 * c]); }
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
proc j_keyHold (px : mut pub u8[]) (a : mut sec u8[]) (g : mut pub u64[3840]) (z : pub u64[8064]) (d : pub u64[18]) (r : pub u64) : u64 {
  let ok : u64 := 1;
  if r == 2 { ok := j_keyPick(g, z[0 :+ 6500], 0, 2); }
  if r == 3 { j_keyOut(a, z[0 :+ _], d); }
  if r == 8 {
    ok := j_keyPick(g[0 :+ 73], z[0 :+ 92], 1, 1);
    for n in 0..73 { px[292896 + n] := g[n]; }
  }
  if r == 14 {
    j_plus(a, z[0 :+ 2], 52224, d[1] + 34104);
    j_kmove(a, 52240, d[1] + 688, 96);
    j_kmove(a, 52336, d[1], 688);
    j_kmove(a, 53024, d[3], 15704);
  }
  return ok;
}
/-- The replies number 1 to 14 of a key generation. -/
proc j_keyStep (px : mut pub u8[]) (a : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[85672]) (inp : pub u8[])
    (d : pub u64[18]) (s : pub u64) : u64 {
  local z : pub u64[8064];
  local g : pub u64[3840];
  let r : u64 := hd[9] - 2;
  let v : u64 := 2;
  let e : u64 := s;
  if r == 1 {
    if hd[10] <= 2 * hd[3] { j_key4(a, inp[8 :+ 101826], d); e := j_reveal(a, hd, ks, d, 0, s); }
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
