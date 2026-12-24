import CoordinatorProg.LineCode
/-! Message 20, the lists of round 19, and the replay. Its store is laid out as that of a process: 0 the message whose text stands in the
scratch (0: none) | 8 the length of the text | 32 rho | 64 hd | 1024 th by message | 108800 px; ks | sx. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- 1 if the reply leads from th to next, and its list holds the hash of the private part. -/
proc l_tied (hd : pub u8[608]) (th next : pub u8[64]) (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local h : pub u8[4];
  local y : pub u8[64];
  local z : pub u8[64];
  let n : u64 := ix[6] - ix[5];
  h[0] := 85;
  h[3] := n;
  xof cshake y (h, inp[ix[5] :+ n], inp[ix[4] :+ ix[5] - ix[4]]);
  j_view(z, th, inp, inp[0 :+ 0], inp[ix[6] :+ ix[7] - ix[6]], 8, ix[4], 1);
  return same(z, next) & same(y, inp[ix[6] + 64 * hd[10] :+ 64]);
}
/-- 0 if the n symbols from skip on do not fit; else 1 if t holds their values at 0, and 2 if not. -/
proc l_half (t own inp : pub u8[]) (ix : pub u64[1288]) (hd : pub u8[608]) (n skip p : pub u64) : u64 {
  local v : pub u64[32768];
  local u : pub u64[32768];
  local b : pub u8[98304];
  j_unpack(u[0 :+ n], own, p);
  let ok : u64 := j_fits(v[0 :+ n], u[0 :+ n], inp, ix, hd, 776, 0, hd[7], 0, 0, skip, skip, 1, hd[3], 0, p);
  j_pack(b[0 :+ len(t)], v[0 :+ n], p);
  return ok * (2 - same(b[0 :+ len(t)], t));
}
proc l_load (pub : mut pub u8[]) (sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local hd : pub u8[608];
  local pl : pub u64[2320];
  local ix : pub u64[1288];
  local no : pub u8[64];
  if pub[0] != 20 || pub[71] <= msg[0] || len(msg) != 65 { commit(pub, sec); reply(no[0 :+ 1]); stop; }
  l_head(hd, pub, msg[0]);
  let g : u64 := (3840 + hd[3]) / (hd[3] + 1);
  let h : u64 := (65536 + hd[3]) / (hd[3] + 1);
  let l : u64 := j_lenp(g);
  if len(priv) != 96 * hd[7] - 32 + l + 3 * h || len(coins) != l + 3 * h { commit(pub, sec); reply(no[0 :+ 1]); stop; }
  j_form(pl, hd, 0, hd[7], g, h, 1552, 64, hd[7]);
  let ok : u64 := j_read(ix, pl, inp);
  if ok == 0 { commit(pub, sec); reply(no[0 :+ 1]); stop; }
  ok := l_tied(hd, pub[25792 :+ 64], pub[25856 :+ 64], inp, ix);
  bcopy(sec[0 :+ 64 + l + 3 * h], priv[64 * hd[7] - 64 :+ 64 + l + 3 * h]);
  j_cover(sec, msg[1 :+ 64], hd[544 :+ 64], hd[2], 0, 0, 64 + l + 3 * h);
  if ok & same(sec[0 :+ 64], no) & j_okp(coins[0 :+ l], g, 0, P) & j_okq(coins[l :+ 3 * h], h) == 0 { commit(pub, sec); reply(no[0 :+ 1]); stop; }
  let a : u64 := l_half(sec[64 :+ l], coins[0 :+ l], inp, ix, hd, g, 0, P);
  let b : u64 := l_half(sec[64 + l :+ 3 * h], coins[l :+ 3 * h], inp, ix, hd, h, l, q);
  no[0] := 2 <= a * b;
  commit(pub, sec);
  reply(no[0 :+ 1]);
  stop;
}
/-- Row k takes the n values at place u of position k. The result is 1 if all seals open and all values are in range. -/
proc l_cells (a : mut pub u64[384]) (sx : mut pub u8[]) (hd : pub u8[608]) (sums heads cells : pub u8[]) (u n p : pub u64) : u64 {
  let ok : u64 := 1;
  for k in 0..128 {
    if k < hd[7] {
      bzero(sx[0 :+ 64 + u]);
      bcopy(sx[64 + u :+ 9], cells[9 * k :+ 9]);
      j_cover(sx, sums[64 * k :+ 64], hd[544 :+ 64], hd[16 + k], 0, 0, 73 + u);
      let b : u64 := same(sx[0 :+ 64], heads[64 * k :+ 64]) & j_valid(sx[64 + u :+ 9], n, p);
      if b == 1 { j_unpack(a[n * k :+ n], sx[64 + u :+ 9], p); }
      ok := ok & b;
    }
  }
  return ok;
}
proc l_list (pub : mut pub u8[]) (sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local hd : pub u8[608];
  local a : pub u64[384];
  local x : pub u64[128];
  local out : pub u8[128];
  let u : u64 := inp[0] + 256 * inp[1];
  let w : u64 := pub[71];
  if pub[0] != 19 || 23766 <= u || len(msg) != 64 * w || len(priv) != 64 * w || len(coins) != 9 * w { commit(pub, sec); reply(out[0 :+ 0]); stop; }
  l_head(hd, pub, 0);
  let n : u64 := 2 + (1920 <= u);
  let p : u64 := sel(u < 1920, P, q);
  let r : u64 := l_cells(a, sec, hd, msg, priv, coins, 9 * u - 6 * (u / 23765), n, p);
  if r == 1 {
    j_points(x[0 :+ w], hd, 0);
    r := r_sift(a[0 :+ w * n], x[0 :+ w], hd[3], 2 * hd[3] + 1, n, p);
  }
  if r == 0 { commit(pub, sec); reply(out[0 :+ 0]); stop; }
  for k in 0..w { out[k] := r_in(x[0 :+ r], hd[16 + k] + 1) ^ 1; }
  commit(pub, sec); reply(out[0 :+ w]);
  stop;
}
/-- The c seeds and the run keys in t go to their places. -/
proc l_keys (ks : mut pub u8[85672]) (hd : pub u8[608]) (t : pub u8[]) (c : pub u64) {
  bcopy(ks[34472 :+ 64 * c], t[0 :+ 64 * c]);
  let y : u64 := 64 * c;
  for k in 0..hd[7] + hd[8] { if k != hd[10] { bcopy(ks[18088 + 64 * hd[16 + k] :+ 64], t[y :+ 64]); y := y + 64; } }
}
/-- 1 if b holds the hashes of the seeds and run keys in ks. -/
proc l_bound (sx : mut pub u8[]) (ks : pub u8[85672]) (hd : pub u8[608]) (b : pub u8[]) : u64 {
  let o : u64 := load64(hd[288 :+ 8]);
  let y : u64 := j_binds(sx, ks, hd, o);
  return same(sx[o :+ len(b)], b);
}
proc l_tell (pub : mut pub u8[]) (sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local hd : pub u8[608];
  local t : pub u8[10752];
  local ks : pub u8[85672];
  local res : pub u64[4];
  local x : pub u8[64];
  local no : pub u8[64];
  let m : u64 := priv[71] + priv[72];
  if priv[0] < 2 || m <= msg[0] || len(inp) == 0 { commit(pub, sec); reply(no[0 :+ 1]); stop; }
  l_head(hd, priv, msg[0]);
  let fit : u64 := j_room(hd, len(pub), len(sec));
  if fit == 0 { commit(pub, sec); reply(no[0 :+ 1]); stop; }
  let g : u64 := m - 1;
  let c : u64 := j_nseeds(hd);
  let l : u64 := 64 + 64 * (c + g);
  if len(inp) != 128 * g + l { no[0] := 1; commit(pub, sec); reply(no[0 :+ 1]); stop; }
  if len(msg) != 1 + 64 * g || len(coins) != 192 * (c + g) { commit(pub, sec); reply(no[0 :+ 1]); stop; }
  l_xor(x, msg[1 :+ 64 * g], g);
  bcopy(t[0 :+ l], inp[128 * g :+ l]);
  j_cover(t, x, hd[480 :+ 64], hd[2], 1, 0, l);
  if same(t[0 :+ 64], no) == 0 {
    let v : u64 := l_meets(hd, hd[480 :+ 64], msg[1 :+ 64 * g], inp[64 * g :+ 64 * g]);
    no[0] := v;
    commit(pub, sec); reply(no[0 :+ 1]); stop;
  }
  l_keys(ks, hd, t[64 :+ l - 64], c);
  let y : u64 := l_bound(sec[85672 :+ len(sec) - 85672], ks, hd, coins);
  if y == 0 { no[0] := 1; commit(pub, sec); reply(no[0 :+ 1]); stop; }
  j_efirst(pub[108800 :+ len(pub) - 108800], sec[85672 :+ len(sec) - 85672], res, hd, ks);
  bcopy(sec[0 :+ 85672], ks);
  bcopy(pub[32 :+ 32], priv[7552 :+ 32]);
  bcopy(pub[64 :+ 608], hd);
  bcopy(pub[1024 :+ 1408], priv[24576 :+ 1408]);
  j_put64(pub[8 :+ 8], res[1]);
  pub[0] := 2;
  commit(pub, sec);
  reply(no[0 :+ 1]);
  stop;
}
proc l_step (pub : mut pub u8[]) (sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local hd : pub u8[608];
  local rho : pub u8[32];
  local ks : pub u8[85672];
  local pl : pub u64[2320];
  local li : pub u64[9];
  local ix : pub u64[1288];
  local res : pub u64[4];
  let n : u64 := j_used(pub);
  if n == 0 { commit(pub, sec); reply(rho[0 :+ 0]); stop; }
  if 17 <= n { pub[0] := 0; commit(pub, sec); reply(rho[0 :+ 0]); stop; }
  bcopy(hd, pub[64 :+ 608]);
  hd[9] := n;
  j_runform(pl, li, hd);
  let ok : u64 := j_read(ix, pl, inp);
  if ok == 0 { pub[0] := 0; commit(pub, sec); reply(rho[0 :+ 0]); stop; }
  ok := l_tied(hd, pub[1024 + 64 * n :+ 64], pub[1088 + 64 * n :+ 64], inp, ix);
  if ok == 0 { pub[0] := 0; commit(pub, sec); reply(rho[0 :+ 0]); stop; }
  bcopy(ks, sec[0 :+ 85672]);
  bcopy(rho, pub[32 :+ 32]);
  let r : u64 := j_enext(pub[108800 :+ len(pub) - 108800], sec[85672 :+ len(sec) - 85672], res, hd, ks, rho, inp, ix);
  if r != 2 { pub[0] := 0; commit(pub, sec); reply(rho[0 :+ 0]); stop; }
  j_put64(pub[8 :+ 8], res[1]);
  pub[0] := n + 1;
  commit(pub, sec);
  reply(rho[0 :+ 0]);
  stop;
}
proc l_same (pub : mut pub u8[]) (sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local th : pub u8[64];
  local h : pub u8[64];
  local v : pub u8[1];
  let n : u64 := j_used(pub);
  if n == 0 || len(msg) == 0 || len(priv) != 64 { commit(pub, sec); reply(v); stop; }
  let l : u64 := load64(pub[8 :+ 8]);
  let x : u64 := 85672 + load64(pub[352 :+ 8]);
  let o : u64 := 108800 + load64(pub[336 :+ 8]);
  if n == 2 { xof shake256 h (sec[x + 64 :+ l - 64]); v[0] := same(h, priv) ^ 1; commit(pub, sec); reply(v); stop; }
  if len(inp) != 64 || len(msg) != 64 { commit(pub, sec); reply(v); stop; }
  bcopy(th, pub[1024 + 64 * n :+ 64]);
  bcopy(pub[o :+ l], sec[x :+ l]);
  let me : u64 := pub[66];
  j_cover(pub[o :+ l], inp[0 :+ 64], th, me, 0, 0, l);
  xof shake256 h (pub[o :+ l]);
  v[0] := same(pub[o :+ 64], msg) & (same(h, priv) ^ 1);
  commit(pub, sec);
  reply(v);
  stop;
}
end Threshold.JCode
