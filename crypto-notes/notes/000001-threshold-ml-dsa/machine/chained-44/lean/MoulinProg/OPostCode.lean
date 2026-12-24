import MoulinProg.OPartsCode
/-! The steps of a run after its outputs are fixed. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The entry of np and nq values stands at o + 48: zeros before it, tags with the name c after it, and the own entry or symbols at b. -/
proc j_say (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[67872]) (c np nq sym o b : pub u64) {
  local nm : pub u8[1];
  nm[0] := c;
  let l : u64 := j_bytes(np, P) + 3 * nq;
  bzero(sx[o :+ 48]);
  let y : u64 := j_otags(sx, ks, hd, hd[544 :+ _], nm, hd[7], np, nq, sym, o + 48, sel(b == 0, o + 60000, b), o + 48 + l);
  res[1] := y - o;
  if sym == 0 { j_move(sx, b, o + 48, l); res[2] := np; res[3] := nq; }
  else {
    res[2] := (np + hd[3]) / (hd[3] + 1);
    res[3] := (nq + hd[3]) / (hd[3] + 1);
    j_symbols(sx, o + 48, b, np, hd[3], (hd[2] & 127) + 1, P);
    j_symbols(sx, o + 48 + j_bytes(np, P), b + j_bytes(res[2], P), nq, hd[3], (hd[2] & 127) + 1, q);
  }
}
/-- The stored share and the echo stored. -/
proc j_write (sx : mut sec u8[]) (res : mut pub u64[4]) (px : pub u8[]) (hd : pub u8[608]) (ks : sec u8[67872]) {
  local nm : pub u8[1];
  let w : u64 := load64(hd[288 :+ 8]);
  let a : u64 := sel(hd[1] == 3, hd[7], 0);
  let n : u64 := sel(hd[1] == 3, hd[8], hd[7]);
  nm[0] := 8;
  bzero(sx[w + res[0] :+ 48]);
  let y : u64 := j_tags(sx, ks, hd, nm, a, n, 0, 0, w + res[0] + 48);
  j_file(sx, px, hd, ks, a, n, w + 200000);
  bzero(sx[8192 :+ load64(hd[280 :+ 8]) - 8192]);
  res[1] := y - w - res[0];
  res[2] := 0;
  res[3] := 0;
}
/-- The step that passes the commit point. -/
proc j_pass (px : pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[67872]) (rho : pub u8[32]) {
  local v : sec u64[2048];
  local u : sec u64[2048];
  let o : u64 := load64(hd[288 :+ 8]) + res[0];
  if hd[1] == 1 {
    bzero(sx[o :+ 48]);
    j_conv(sx, hd, ks, o + 48);
    res[1] := 15776;
    res[2] := 0;
    res[3] := 0;
  } else if hd[1] == 3 { j_write(sx, res, px, hd, ks); }
  else {
    j_ld(v, ks[46368 :+ 16384]);
    j_ld(u, sx[8192 :+ 16384]);
    j_vsub(v, u, P);
    j_pack(sx[o + 48 :+ 9216], v, P);
    j_formw(sx, rho, hd[5], o + 9264);
    j_say(sx, res, hd, ks, 9, 2048, 1024 * hd[5], 1, o, j_hold(hd));
  }
}
/-- The reply to round 24. -/
proc j_k22 (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[67872]) (inp : pub u8[]) {
  local d : pub u64[2097];
  local v : sec u64[12];
  let o : u64 := load64(hd[288 :+ 8]) + res[0];
  j_unpack(d, inp[8 :+ 9437], P);
  j_st(px[32 :+ 16776], d);
  j_unpack(d, inp[9445 :+ 6291], q);
  j_st4(px[16808 :+ 8388], d);
  j_ld(v, sx[52240 :+ 96]);
  j_pack(sx[o + 48 :+ 54], v, P);
  j_say(sx, res, hd, ks, 5, 12, 0, 0, o, 0);
}
/-- The reply to round 25. -/
proc j_k23 (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[67872]) (inp : pub u8[])
    (ix : pub u64[1288]) : u64 {
  local sd : pub u64[12];
  local no : pub u64[1];
  local rho : pub u8[32];
  local v : sec u64[1024];
  let o : u64 := load64(hd[288 :+ 8]) + res[0];
  let ok : u64 := j_fits(sd, no, inp, ix, hd, 8, 0, hd[7], 0, 0, 0, 0, 0, hd[3], 0, P);
  if ok == 1 {
    j_st(px[25200 :+ 96], sd);
    j_rho(rho, sd);
    j_tz(v, sx, rho);
    j_pack(sx[o + 48 :+ 3072], v, q);
    j_say(sx, res, hd, ks, 6, 0, 1024, 1, o, 0);
  }
  return ok;
}
/-- The reply to round 26. -/
proc j_spread (px : pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[67872]) (inp : pub u8[])
    (ix : pub u64[1288]) : u64 {
  local v : sec u64[561];
  local u : sec u64[512];
  local vp : sec u64[51];
  local sd : pub u64[12];
  local sb : pub u8[54];
  let o : u64 := load64(hd[288 :+ 8]) + res[0];
  let g : u64 := (1024 + hd[3]) / (hd[3] + 1);
  j_unpack(u[0 :+ g], sx[0 :+ 3 * g], q);
  let ok : u64 := j_fits(v[0 :+ g], u[0 :+ g], inp, ix, hd, 776, 0, hd[7], 0, 0, 0, 0, 1, hd[3], 0, q);
  j_ld(sd, px[25200 :+ 96]);
  j_pack(sb, sd, P);
  j_tee(vp, v[g :+ _], sx, hd[480 :+ _], sb);
  j_pack(sx[o + 48 :+ 230], vp, P);
  j_pack(sx[o + 278 :+ 3 * (g + 49)], v[0 :+ g + 49], q);
  j_say(sx, res, hd, ks, 7, 51, g + 49, 0, o, 0);
  return ok;
}
/-- The reply to the Spread load. -/
proc j_unload (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[67872]) (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local v : sec u64[16384];
  local u : sec u64[16384];
  let o : u64 := load64(hd[288 :+ 8]) + res[0];
  let b : u64 := j_hold(hd);
  let g : u64 := (2048 + hd[3]) / (hd[3] + 1);
  let h : u64 := (1024 * hd[5] + hd[3]) / (hd[3] + 1);
  let l : u64 := j_bytes(g, P);
  j_unpack(u[0 :+ g], sx[b :+ l], P);
  let ok : u64 := j_fits(v[0 :+ g], u[0 :+ g], inp, ix, hd, 776, 0, hd[7], 0, 0, 0, 0, 1, hd[3], 0, P);
  j_pack(sx[o + 48 :+ l], v[0 :+ g], P);
  j_unpack(u[0 :+ h], sx[b + l :+ 3 * h], q);
  let okq : u64 := j_fits(v[0 :+ h], u[0 :+ h], inp, ix, hd, 776, 0, hd[7], 0, 0, l, l, 1, hd[3], 0, q);
  j_pack(sx[o + 48 + l :+ 3 * h], v[0 :+ h], q);
  j_say(sx, res, hd, ks, 10, g, h, 0, o, b);
  return ok & okq;
}
/-- The reply to round 27. -/
proc j_k25 (px : pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (kt : mut pub u8[4384]) (hd : pub u8[608]) (ks : sec u8[67872])
    (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local z : pub u64[51];
  local zq : pub u64[561];
  local no : pub u64[1];
  local tt : pub u64[1024];
  local sd : pub u64[12];
  local sb : pub u8[54];
  local rho : pub u8[32];
  local t : pub u8[3072];
  let g : u64 := (1024 + hd[3]) / (hd[3] + 1);
  let ok : u64 := j_fits(z, no, inp, ix, hd, 8, 0, hd[7], 0, 0, 0, 0, 0, hd[3], 0, P);
  let okq : u64 := j_fits(zq[0 :+ g + 49], no, inp, ix, hd, 8, 0, hd[7], 0, 0, 230, 230, 0, hd[3], 0, q);
  ok := ok & okq;
  if ok == 1 {
    j_longq(tt, inp, ix, hd, hd[3], 230);
    j_ld(sd, px[25200 :+ 96]);
    j_pack(sb, sd, P);
    ok := j_keytie(z, zq[g :+ _], px, hd[480 :+ _], sb);
    if ok == 1 {
      j_rho(rho, sd);
      j_movet(tt, px, rho);
      j_pack(t, tt, q);
      j_pkof(kt[0 :+ _], rho, t);
      bcopy(kt[1312 :+ 3072], t);
      j_write(sx, res, px, hd, ks);
    }
  }
  return ok;
}
/-- The opened values z are added to w^pub; j_trim erases the second part of each yh. -/
proc j_addw (px : mut pub u8[]) (z : pub u64[]) (K : pub u64) {
  local u : pub u64[1024];
  for a in 0..K {
    j_ld4(u, px[16416 + 4096 * a :+ 4096]);
    j_vadd(u, z[1024 * a :+ 1024], q);
    j_st4(px[16416 + 4096 * a :+ 4096], u);
  }
}
proc j_trim (sx : mut sec u8[]) (K : pub u64) { for a in 0..K { bzero(sx[28672 + 21568 * K + 8192 * a :+ 4096]); } }
/-- The reply to the echo loaded: u, and the commitments in the place of w^pub. -/
proc j_loaded (px : mut pub u8[]) (sx : mut sec u8[]) (hd : pub u8[608]) (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local z : pub u64[32768];
  local no : pub u64[1];
  local st : pub u64[2048];
  let K : u64 := hd[5];
  let g : u64 := (2048 + hd[3]) / (hd[3] + 1);
  let h : u64 := (1024 * K + hd[3]) / (hd[3] + 1);
  let l : u64 := j_bytes(g, P);
  let ok : u64 := j_fits(z[0 :+ g], no, inp, ix, hd, 8, 0, hd[7], 0, 0, 0, 0, 0, hd[3], 0, P);
  let okq : u64 := j_fits(z[0 :+ h], no, inp, ix, hd, 8, 0, hd[7], 0, 0, l, l, 0, hd[3], 0, q);
  ok := ok & okq;
  if ok == 1 {
    j_long(st, inp, ix, hd, 0, hd[3], P);
    j_keyin(sx, st, K);
    j_longq(z[0 :+ 1024 * K], inp, ix, hd, hd[3], l);
    j_addw(px, z[0 :+ 1024 * K], K);
    j_trim(sx, K);
    bzero(sx[j_hold(hd) :+ 81920]);
  }
  return ok;
}
/-- The tables of items and of kits, when the batch turns ready. -/
proc j_ready (pub : mut pub u8[]) (K : pub u64) {
  let c : u64 := 0;
  for t in 0..80 { if pub[100992 + t] == 1 { pub[10656 + c] := t; c := c + 1; } }
  for a in 0..K { pub[9600 + a] := 1; }
  for p in 0..sel(c < 72, c / 3, 24) { pub[10624 + p] := 1; }
}
/-- A reply in state 3. The result, 1 if the tests after Auth pass, is secret. -/
proc j_post (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (kt : mut pub u8[4384]) (hd : pub u8[608]) (ks : sec u8[67872])
    (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  let ok : u64 := 1;
  if hd[1] == 1 {
    if hd[9] == 24 { j_k22(px, sx, res, hd, ks, inp); }
    else if hd[9] == 25 { ok := j_k23(px, sx, res, hd, ks, inp, ix); }
    else if hd[9] == 26 { ok := j_spread(px, sx, res, hd, ks, inp, ix); }
    else if hd[9] == 27 { ok := j_k25(px, sx, res, kt, hd, ks, inp, ix); }
  } else if hd[1] != 3 {
    if hd[9] == 17 + (hd[1] >> 1) { ok := j_unload(sx, res, hd, ks, inp, ix); }
    else { ok := j_loaded(px, sx, hd, inp, ix); }
  }
  return ok;
}
end Threshold.JCode
