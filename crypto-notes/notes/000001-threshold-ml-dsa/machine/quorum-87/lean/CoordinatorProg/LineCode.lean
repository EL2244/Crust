import MoulinProg.SStartCode
import CoordinatorProg.SiftCode
/-! The coordinator's code for batches. Its record: 0 round (0: none) | 1 ok | 64 hd of position 0 | 1024 length of the task | 1032 task | 7552 pk, t and
head | 16384 nonces | 24576 th by message | 32768 room that holds w from 30752 on. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc l_open (pub : mut pub u8[]) (sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local hd : pub u8[608];
  local tk : pub u8[6464];
  local pk : pub u8[2592];
  if len(msg) != 8813 { commit(pub, sec); reply(pk[0 :+ 0]); stop; }
  if j_comok(msg, 8800) & j_set(inp, j_quorum(msg, 8800), msg[8810], 0) & j_okq(msg[2656 :+ 6144], 2048) == 0 { commit(pub, sec); reply(pk[0 :+ 0]); stop; }
  let kap : u64 := inp[65];
  let w : u64 := inp[66];
  let m : u64 := inp[67];
  let f : u64 := msg[8809] & 63;
  j_pkof(pk, msg[64 :+ 32], msg[2656 :+ 6144]);
  let ok : u64 := (inp[64] == 32) & same(inp[0 :+ 64], msg[0 :+ 64]) & same(pk, msg[64 :+ 2592]);
  ok := ok & (1 <= kap) & (2 * (f + kap) <= m + 1) & (j_quorum(msg, 8800) <= w) & (w <= m);
  if ok == 0 { commit(pub, sec); reply(pk[0 :+ 0]); stop; }
  let pos : u64 := j_partySlot(hd, inp[68 :+ m], 0, inp[68]);
  j_params(hd, 4, inp[68], f, f, 32, kap, w, m - w, pos);
  let l : u64 := j_task(tk, hd, msg[8800 :+ 8], msg[8800 :+ 8], inp[0 :+ 64], msg[64 :+ 8736], 53, w, m, 1);
  bcopy(pub[64 :+ 608], hd);
  j_put64(pub[1024 :+ 8], l);
  bcopy(pub[1032 :+ l], tk[0 :+ l]);
  bcopy(pub[7552 :+ 8748], msg[64 :+ 8748]);
  pub[0] := 1;
  commit(pub, sec);
  reply(pk[0 :+ 0]);
  stop;
}
/-- The form of the record of the reply to round hd[9]. -/
proc l_bare (pl : mut pub u64[2320]) (hd : pub u8[608]) {
  local li : pub u64[9];
  let f : u64 := hd[3];
  if hd[9] <= 18 { j_runform(pl, li, hd); }
  else { j_form(pl, hd, 0, hd[7], (hd[9] - 19) * ((3840 + f) / (f + 1)), (hd[9] - 19) * ((65536 + f) / (f + 1)), 16, 0, hd[7]); }
  j_zero(pl[5 :+ 4]);
  j_zero(pl[2064 :+ 256]);
}
/-- The opened values are added to w, if they fit. -/
proc l_sum (px : mut pub u8[]) (hd : pub u8[608]) (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local z : pub u64[65536];
  local no : pub u64[1];
  let l : u64 := j_bytes((3840 + hd[3]) / (hd[3] + 1), P);
  let ok : u64 := j_fits(z[0 :+ (65536 + hd[3]) / (hd[3] + 1)], no, inp, ix, hd, 8, 0, hd[7], 0, 0, l, l, 0, hd[3], 0, q);
  if ok == 1 { j_longq(z, inp, ix, hd, hd[3], l); j_addw(px, z, 32); }
  return ok;
}
/-- Takes the reply to round pub[0] into the record. In round 1 only the length is tested, as in Coordinator/Ledger: j_ids forms rid and th,
and its result, a party's test of its own nonce and hash, is dropped, since the coordinator has neither. -/
proc l_note (pub : mut pub u8[]) (sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local hd : pub u8[608];
  local cx : pub u8[65];
  local th : pub u8[64];
  local pl : pub u64[2320];
  local ix : pub u64[1288];
  let n : u64 := pub[0];
  let ok : u64 := 0;
  bcopy(hd, pub[64 :+ 608]);
  let m : u64 := hd[7] + hd[8];
  if n == 1 {
    if len(inp) == 128 * m {
      ok := j_ids(hd, cx, pub[1032 :+ load64(pub[1024 :+ 8])], inp, 0);
      ok := 1;
      bcopy(pub[544 :+ 64], hd[480 :+ 64]);
      bcopy(pub[16384 :+ 64 * m], inp[0 :+ 64 * m]);
    }
  } else if n != 0 && n <= 20 {
    hd[9] := n;
    l_bare(pl, hd);
    ok := j_read(ix, pl, inp);
    if ok == 1 {
      bcopy(th, pub[24576 + 64 * n :+ 64]);
      j_nextth(hd, cx[0 :+ 0], th, inp, ix, pl);
      if n == 7 { j_pwpub(pub[32768 :+ 491520], inp, ix[1], 65536); }
      if n == 20 { let v : u64 := l_sum(pub[32768 :+ 491520], hd, inp, ix); pub[1] := v; }
    }
  }
  if ok == 1 { bcopy(pub[24640 + 64 * n :+ 64], hd[544 :+ 64]); pub[0] := n + 1; } else { pub[0] := 0; }
  commit(pub, sec);
  reply(th[0 :+ 0]);
  stop;
}
proc l_sheet (pub : mut pub u8[]) (sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local out : pub u8[27436];
  if pub[0] == 0 || pub[1] == 0 || 40 < len(inp) { commit(pub, sec); reply(out[0 :+ 0]); stop; }
  let n : u64 := 0;
  if 36 <= len(inp) { n := (len(inp) >> 1) - 17; }
  bcopy(out[0 :+ 2592], pub[7552 :+ 2592]);
  bcopy(out[2592 :+ 12], pub[16288 :+ 12]);
  bcopy(out[2604 :+ 64], pub[544 :+ 64]);
  bcopy(out[2668 :+ 64], pub[25920 :+ 64]);
  for k in 0..n { bcopy(out[2732 + 8192 * k :+ 8192], pub[63520 + 8192 * (inp[32 + 2 * k] & 31) :+ 8192]); }
  bcopy(out[2732 + 8192 * n :+ pub[71]], pub[80 :+ pub[71]]);
  commit(pub, sec); reply(out[0 :+ 2732 + 8192 * n + pub[71]]);
  stop;
}
/-- The head of position k, with round, nonce, rid and th. -/
proc l_head (hd : mut pub u8[608]) (bk : pub u8[]) (k : pub u64) {
  bcopy(hd, bk[64 :+ 608]);
  hd[2] := bk[80 + k];
  hd[9] := bk[0];
  hd[10] := k;
  bcopy(hd[416 :+ 64], bk[16384 + 64 * k :+ 64]);
  bcopy(hd[544 :+ 64], bk[24576 + 64 * bk[0] :+ 64]);
}
/-- 1 if j is one of the first n places, but not the own one. -/
proc l_among (hd : pub u8[608]) (n j : pub u64) : u64 {
  let r : u64 := 0;
  for k in 0..n { r := r | (hd[16 + k] == j); }
  return r & (j != hd[2]);
}
proc l_xor (x : mut pub u8[64]) (tags : pub u8[]) (g : pub u64) {
  bzero(x);
  for u in 0..g { for t in 0..64 { x[t] := x[t] ^ tags[64 * u + t]; } }
}
/-- 1 if the tags of all other places meet the hashes hs. -/
proc l_meets (hd : pub u8[608]) (y : pub u8[64]) (tags hs : pub u8[]) : u64 {
  local h : pub u8[5];
  local v : pub u8[64];
  let ok : u64 := 1;
  let c : u64 := 0;
  h[0] := 83;
  h[4] := hd[2];
  for k in 0..128 {
    if k < hd[7] + hd[8] && k != hd[10] {
      h[3] := hd[16 + k];
      xof cshake v (h[0 :+ 3], tags[64 * c :+ 64], y, h[3 :+ 2]);
      ok := ok & same(v, hs[64 * c :+ 64]);
      c := c + 1;
    }
  }
  return ok;
}
/-- The lengths of the four vectors of message hd[9], and the numbers of seeds and of tags. h0 is the head of position 0. -/
proc l_lens (L : mut pub u64[10]) (hd h0 : pub u8[608]) {
  local pl : pub u64[2320];
  local z : pub u64[64];
  let n : u64 := hd[9];
  let g : u64 := 0;
  l_bare(pl, h0);
  j_pdims(z, hd);
  if 2 < n && n <= 11 { g := j_pcnt(z, n); }
  L[0] := sel(n == 7 && 2 * hd[3] < hd[10], 0, pl[0]);
  L[2] := sel(n == 19, 3840, pl[16 + 2 * hd[2]]);
  L[3] := sel(n == 19, 65536, pl[17 + 2 * hd[2]]);
  L[4] := sel(n == 4 && hd[10] < hd[7], 40, 0);
  L[5] := sel(n == 3 && hd[10] <= 2 * hd[3], 153600, sel(n == 4 && hd[10] < hd[7], 40, 0));
  L[6] := sel(n == 2, z[30] - z[32] - sel(hd[10] < hd[7], z[33], 0), g);
  L[7] := sel(n == 2, z[55] - sel(hd[10] < hd[7], z[34], 0), 0);
  L[8] := sel(n == 4 && hd[10] <= 2 * hd[3], 8, 0);
  L[9] := sel(n == 3 || n == 11 || 17 <= n, hd[7] - sel(hd[10] < hd[7], 1, 0), 0);
}
proc l_size (L : pub u64[10]) : u64 {
  return j_lenp(L[0]) + j_lenp(L[2]) + j_lenp(L[4]) + j_lenp(L[6]) + 3 * (L[1] + L[3] + L[5] + L[7]) + 64 * L[8] + 32 * L[9];
}
/-- 1 if the four vectors stand in s from o on. -/
proc l_vals (s : pub u8[]) (L : pub u64[10]) (o : pub u64) : u64 {
  let ok : u64 := 1;
  let x : u64 := o;
  for k in 0..4 {
    let l : u64 := j_lenp(L[2 * k]);
    ok := ok & j_okp(s[x :+ l], L[2 * k], 0, P) & j_okq(s[x + l :+ 3 * L[2 * k + 1]], L[2 * k + 1]);
    x := x + l + 3 * L[2 * k + 1];
  }
  return ok;
}
/-- 1 if each of the n seeds meets one of the 40 hashes. -/
proc l_seeds (hd : pub u8[608]) (s : pub u8[512]) (hs : pub u8[7680]) (n : pub u64) : u64 {
  local h : pub u8[5];
  local v : pub u8[192];
  let ok : u64 := 1;
  h[0] := 78;
  h[3] := hd[2];
  for t in 0..8 {
    if t < n {
      let hit : u64 := 0;
      for u in 0..40 {
        h[4] := u;
        xof cshake v (h[0 :+ 3], s[64 * t :+ 64], hd[416 :+ 64], h[3 :+ 2]);
        hit := hit | same(v, hs[192 * u :+ 192]);
      }
      ok := ok & hit;
    }
  }
  return ok;
}
/-- The verdict on a message of round 2 to 20. -/
proc l_text (sx : mut pub u8[]) (hd h0 : pub u8[608]) (a tags binds : pub u8[]) : u64 {
  local L : pub u64[10];
  local to : pub u64[4];
  local x : pub u8[64];
  local no : pub u8[64];
  let v : u64 := 1;
  l_lens(L, hd, h0);
  j_peers(to, hd, hd[9]);
  let l : u64 := l_size(L);
  let h : u64 := (64 + 64 * to[3]) * to[2];
  if hd[9] == 2 { if len(a) == l + 192 * (j_nseeds(hd) + to[2]) { v := l_vals(a, L, 0) ^ 1; } }
  else if len(a) == h + 64 + l {
    v := 0;
    if len(tags) == 64 * to[2] {
      l_xor(x, tags, to[2]);
      bcopy(sx[0 :+ 64 + l], a[h :+ 64 + l]);
      j_cover(sx, x, hd[544 :+ 64], hd[2], 0, 0, 64 + l);
      if same(sx[0 :+ 64], no) == 0 { if to[3] == 1 { v := l_meets(hd, hd[544 :+ 64], tags, a[64 * to[2] :+ 64 * to[2]]); } }
      else {
        v := l_vals(sx, L, 64 + 64 * L[8]) ^ 1;
        if 7680 <= len(binds) { let u : u64 := l_seeds(hd, sx[64 :+ 512], binds[0 :+ 7680], L[8]); v := v | (u ^ 1); }
      }
    }
  }
  return v;
}
proc l_form (pub : mut pub u8[]) (sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local hd : pub u8[608];
  local h0 : pub u8[608];
  local v : pub u8[1];
  let n : u64 := pub[0];
  let m : u64 := pub[71] + pub[72];
  if n == 0 || m <= msg[0] || len(inp) == 0 { commit(pub, sec); reply(v); stop; }
  l_head(hd, pub, msg[0]);
  l_head(h0, pub, 0);
  let r : u64 := 1;
  if len(inp) == 1 {
    if msg[1] == 1 { r := l_among(hd, j_listed(hd, n), inp[0]) ^ 1; }
    else if msg[0] < hd[7] && (n == 4 || n == 12 || 18 <= n) { r := l_among(hd, j_listed(hd, n - 1), inp[0]) ^ 1; }
  } else if msg[1] == 0 {
    if n == 1 { r := len(inp) != 64; }
    else if n <= 18 || (n <= 20 && msg[0] < hd[7]) { r := l_text(sec, hd, h0, inp, priv, coins); }
  }
  v[0] := r;
  commit(pub, sec); reply(v);
  stop;
}
end Threshold.JCode
