import MoulinProg.SStepCode
import Kem.Code
import Lang.Cost
/-! The entries make, keygen, batch, leave, join and first. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code Threshold.KCode

proc j_makee (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local ek : sec u8[1184];
  local out : pub u8[1184];
  local os : sec u8[1248];
  if len(coins) != 128 { reply(out[0 :+ 0]); stop; }
  kem_gen(ek, os[0 :+ 1152], coins[0 :+ 32]);
  bcopy(os[1152 :+ 96], coins[32 :+ 96]);
  reveal out[0 :+ 1184] := ek[0 :+ 1184];
  reply(out, os);
  stop;
}

/-- The state of the store. -/
proc j_used (pub : pub u8[]) : u64 {
  let r : u64 := 0;
  if len(pub) != 0 { r := pub[0]; }
  return r;
}
/-- 1 if the head at o (number, T, 192 + f, N, b) is that of a committee; j_quorum is the least size of a set of its parties. -/
proc j_comok (msg : pub u8[]) (o : pub u64) : u64 {
  let t : u64 := msg[o + 8];
  let f : u64 := msg[o + 9];
  let n : u64 := msg[o + 10];
  let b : u64 := msg[o + 11];
  return (193 <= f) & (f < 192 + t) & (t <= n) & (2 * f < 384 + n) & (n <= 128) & (f < 192 + b) & ((b <= t) | (b + 383 <= 2 * f));
}
proc j_quorum (msg : pub u8[]) (o : pub u64) : u64 {
  let f : u64 := msg[o + 9] & 63;
  return sel(msg[o + 8] <= 2 * f, 2 * f + 1, msg[o + 8]);
}
/-- 1 if the task names a rising set of t or more of n parties and ends rest bytes after it. -/
proc j_set (inp : pub u8[]) (t n rest : pub u64) : u64 {
  let ok : u64 := 0;
  if 68 <= len(inp) {
    if len(inp) == 68 + inp[67] + rest && t <= inp[67] {
      ok := 1;
      let low : u64 := 0;
      for k in 0..inp[67] { ok := ok & (low <= inp[68 + k]) & (inp[68 + k] < n); low := inp[68 + k] + 1; }
    }
  }
  return ok;
}
/-- The places: the m bytes of set, then n new places; the position of me, or 256. -/
proc j_partySlot (hd : mut pub u8[608]) (set : pub u8[]) (n me : pub u64) : u64 {
  let pos : u64 := 256;
  for k in 0..len(set) { hd[16 + k] := set[k]; if set[k] == me { pos := k; } }
  for k in 0..n { hd[16 + len(set) + k] := 128 + k; if 128 + k == me { pos := len(set) + k; } }
  return pos;
}
proc j_params (hd : mut pub u8[608]) (kind me f g k kap s n pos : pub u64) {
  hd[1] := kind; hd[2] := me; hd[3] := f; hd[4] := g; hd[5] := k; hd[6] := kap; hd[7] := s; hd[8] := n; hd[9] := 1; hd[10] := pos;
}
/-- The task as bytes: four bytes, the two numbers, the set of m places, and (if named = 1) the name and the key. The result is its length. -/
proc j_task (tk : mut pub u8[4928]) (hd : pub u8[608]) (d e : pub u8[8]) (name : pub u8[]) (kt : pub u8[6560]) (kind w m named : pub u64) : u64 {
  tk[0] := kind; tk[1] := hd[5]; tk[2] := hd[6]; tk[3] := w;
  bcopy(tk[4 :+ 8], d);
  bcopy(tk[12 :+ 8], e);
  tk[20] := m;
  bcopy(tk[21 :+ m], hd[16 :+ m]);
  let l : u64 := 23 + m;
  if named == 1 {
    tk[21 + m] := 1;
    bcopy(tk[22 + m :+ 64], name);
    tk[86 + m] := 1;
    bcopy(tk[87 + m :+ 32], kt[0 :+ 32]);
    bcopy(tk[119 + m :+ 4608], kt[1952 :+ 4608]);
    l := 4727 + m;
  }
  return l;
}
/-- The hash of the description r follows the l bytes of the task. The result is the new length. -/
proc j_bound (tk : mut pub u8[4928]) (r : pub u8[]) (l : pub u64) : u64 {
  local h : pub u8[1];
  h[0] := 255;
  xof shake256 tk[l :+ 64] (h, r);
  return l + 64;
}
/-- 1 if stores of a and b bytes serve the run; the places of out, engine and scratch go to hd. -/
proc j_room (hd : mut pub u8[608]) (a b : pub u64) : u64 {
  local res : pub u64[4];
  j_size(res, hd);
  let z : u64 := 8192 + 8 * 2944 + 4 * 1280;
  if hd[1] == 1 { z := 8192 + 8 * 4580 + 4 * 2902; }
  else if hd[1] != 3 { z := 272000 + 38976 * hd[5]; }
  j_put64(hd[272 :+ 8], 219168 + res[0]);
  j_put64(hd[280 :+ 8], z);
  j_put64(hd[288 :+ 8], z + res[1]);
  return (643872 + res[0] + res[2] <= a) & (a < 1099511627776) & (395048 + z + res[1] + res[2] <= b) & (b < 1099511627776);
}
/-- The places toward which new keys are made: from, count. -/
proc j_keyed (to : mut pub u64[2]) (hd : pub u8[608]) {
  to[0] := 0;
  to[1] := 0;
  if hd[1] == 1 { to[1] := hd[7]; }
  else if hd[1] == 3 { if hd[10] < hd[7] { to[0] := hd[7]; to[1] := hd[8]; } else { to[1] := hd[7] + hd[8]; } }
}
/-- The place in msg of the key of place j. -/
proc j_ekat (j lo hi : pub u64) : u64 {
  let x : u64 := lo + 1184 * j;
  if 128 <= j { x := hi + 1184 * (j - 128); }
  return x;
}
/-- 1 if each key toward which a new key is made passes the check of FIPS 203 and is not blank. -/
proc j_eks (msg : pub u8[]) (hd : pub u8[608]) (to : pub u64[2]) (lo hi : pub u64) : u64 {
  local zero : pub u8[1152];
  let ok : u64 := 1;
  for k in 0..to[1] {
    let j : u64 := hd[16 + to[0] + k];
    if j != hd[2] {
      let e : u64 := j_ekat(j, lo, hi);
      ok := ok & kem_ok(msg[e :+ 1184]) & (same(msg[e :+ 1152], zero) ^ 1);
    }
  }
  return ok;
}
/-- The draw: sv goes to its place, and the nonce to x. -/
proc j_drawn (sec : mut sec u8[]) (hd : pub u8[608]) (ek : pub u8[1184]) (hedge : sec u8[64]) (coins : sec u8[72]) (x : pub u64) {
  local h : pub u8[5];
  local dr : sec u8[64];
  h[0] := 86;
  h[3] := hd[1] + 55;
  h[4] := hd[2] >> 7;
  xof cshake dr (h[0 :+ 3], hedge, h[3 :+ 2], coins[64 :+ 8], coins[0 :+ 64]);
  h[0] := 88;
  xof cshake sec[1192 :+ 64] (h[0 :+ 3], dr, coins[64 :+ 8], ek);
  h[0] := 87;
  xof cshake sec[x :+ 64] (h[0 :+ 3], dr, coins[64 :+ 8], ek);
}
/-- The ciphertexts go to the places from x on, and their secrets to the table. The result is their end. -/
proc j_caps (sec : mut sec u8[]) (msg : pub u8[]) (hd : pub u8[608]) (tk : pub u8[]) (to : pub u64[2]) (lo hi x : pub u64) : u64 {
  local h : pub u8[5];
  local m : sec u8[32];
  local c : sec u8[1088];
  local a : sec u8[32];
  let y : u64 := x;
  h[0] := 89;
  h[3] := hd[2];
  for k in 0..256 {
    if k < to[1] {
      let j : u64 := hd[16 + to[0] + k];
      if j != hd[2] {
        let e : u64 := j_ekat(j, lo, hi);
        h[4] := j;
        xof cshake m (h[0 :+ 3], sec[1192 :+ 64], h[3 :+ 2], msg[e :+ 1184], tk);
        kem_enc(c, a, msg[e :+ 1184], m);
        bcopy(sec[y :+ 1088], c);
        bcopy(sec[38184 + 32 * j :+ 32], a);
        y := y + 1088;
      }
    }
  }
  return y;
}
/-- The secrets of the party and of the stored share go to their places. A helper takes no share. -/
proc j_load (sec : mut sec u8[]) (priv : sec u8[]) (hd : pub u8[608]) {
  bcopy(sec[0 :+ 1184], priv[0 :+ 1184]);
  sec[1184] := 1;
  if len(priv) == 26528 {
    bcopy(sec[1320 :+ 8192], priv[18336 :+ 8192]);
    if hd[10] < hd[7] {
      j_unpackw(sec[46376 :+ 23552], priv[1248 :+ 13248], 16291530649);
      for i in 0..1280 { store32(sec[69928 + 4 * i :+ 4], j_ld3(priv[14496 + 3 * i :+ 3])); }
    }
  }
}
/-- Round 1, if room, coins and keys pass. The result is the length of the message, or 0. -/
proc j_open (pub : mut pub u8[]) (sec : mut sec u8[]) (hd : mut pub u8[608]) (kt : pub u8[6560]) (tk msg : pub u8[]) (priv coins : sec u8[])
    (lo hi : pub u64) : u64 {
  local to : pub u64[2];
  let n : u64 := 0;
  j_keyed(to, hd);
  let fits : u64 := j_room(hd, len(pub), len(sec));
  if fits & (len(coins) == 72) & j_eks(msg, hd, to, lo, hi) == 1 {
    let x : u64 := 75048 + load64(hd[288 :+ 8]);
    let o : u64 := 104704 + load64(hd[272 :+ 8]);
    j_load(sec, priv, hd);
    j_drawn(sec, hd, msg[0 :+ 1184], priv[1184 :+ 64], coins[0 :+ 72], x);
    n := j_caps(sec, msg, hd, tk, to, lo, hi, x + 64);
    n := n - x;
    reveal pub[o :+ n] := sec[x :+ n];
    for i in 0..64 { hd[416 + i] := pub[o + i]; }
    j_put64(hd[296 :+ 8], len(tk));
    bcopy(pub[6560 :+ 608], hd);
    bcopy(pub[1 :+ 6560], kt);
    bcopy(pub[7168 :+ 1184], msg[0 :+ 1184]);
    bcopy(pub[8352 :+ len(tk)], tk);
    pub[0] := 1;
  }
  return n;
}

proc j_keygene (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local kt : pub u8[6560];
  local tk : pub u8[4928];
  local set : pub u8[128];
  if j_used(pub) != 0 { commit(pub, sec); reply(kt[0 :+ 0]); stop; }
  if len(inp) != 0 || len(msg) < 1197 || len(priv) != 1248 { commit(pub, sec); reply(kt[0 :+ 0]); stop; }
  let m : u64 := msg[1195];
  if j_comok(msg, 1185) == 0 || m <= msg[1184] || len(msg) != 1197 + 1184 * m { commit(pub, sec); reply(kt[0 :+ 0]); stop; }
  for k in 0..128 { set[k] := k; }
  let pos : u64 := j_partySlot(hd, set[0 :+ m], 0, msg[1184]);
  j_params(hd, 1, msg[1184], msg[1194] & 63, msg[1194] & 63, 0, 0, m, 0, pos);
  bcopy(hd[336 :+ 12], msg[1185 :+ 12]);
  hd[348] := msg[1184];
  let l : u64 := j_task(tk, hd, msg[1185 :+ 8], msg[1185 :+ 8], kt[0 :+ 64], kt, 56, 0, m, 0);
  l := j_bound(tk, msg[1185 :+ 12 + 1184 * m], l);
  let n : u64 := j_open(pub, sec, hd, kt, tk[0 :+ l], msg, priv, coins, 1197, 1197);
  let spot : u64 := (n != 0) * (104704 + load64(hd[272 :+ 8]));
  commit(pub, sec);
  reply(pub[spot :+ n]);
  stop;
}
proc j_batche (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local tk : pub u8[4928];
  if j_used(pub) != 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if len(msg) != 7821 || len(priv) != 26528 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if j_comok(msg, 7808) & j_set(inp, j_quorum(msg, 7808), msg[7818], 0) == 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  let k : u64 := inp[64];
  let kap : u64 := inp[65];
  let w : u64 := inp[66];
  let m : u64 := inp[67];
  let f : u64 := msg[7817] & 63;
  let pos : u64 := j_partySlot(hd, inp[68 :+ m], 0, msg[7820]);
  let ok : u64 := (pos < 256) & (k == 32) & same(inp[0 :+ 64], msg[1184 :+ 64]);
  ok := ok & (1 <= kap) & (2 * (f + kap) <= m + 1) & (j_quorum(msg, 7808) <= w) & (w <= m);
  if ok == 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  j_params(hd, 4, msg[7820], f, f, k, kap, w, m - w, pos);
  bcopy(hd[336 :+ 13], msg[7808 :+ 13]);
  let l : u64 := j_task(tk, hd, msg[7808 :+ 8], msg[7808 :+ 8], inp[0 :+ 64], msg[1248 :+ 6560], 57, w, m, 1);
  let n : u64 := j_open(pub, sec, hd, msg[1248 :+ 6560], tk[0 :+ l], msg, priv, coins, 0, 0);
  let spot : u64 := (n != 0) * (104704 + load64(hd[272 :+ 8]));
  commit(pub, sec);
  reply(pub[spot :+ n]);
  stop;
}
proc j_leavee (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local tk : pub u8[4928];
  if j_used(pub) != 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if len(msg) < 7833 || len(priv) != 26528 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if j_comok(msg, 7808) & j_comok(msg, 7821) & (len(msg) == 7833 + 1184 * msg[7831]) & j_set(inp, j_quorum(msg, 7808), msg[7818], 6560) == 0 {
    commit(pub, sec); reply(tk[0 :+ 0]); stop;
  }
  let m : u64 := inp[67];
  let pos : u64 := j_partySlot(hd, inp[68 :+ m], msg[7831], msg[7820]);
  let ok : u64 := (pos < m) & (inp[64] | inp[65] | inp[66] == 0) & (load64(msg[7808 :+ 8]) < load64(msg[7821 :+ 8]));
  if ok & same(inp[0 :+ 64], msg[1184 :+ 64]) & same(inp[68 + m :+ 6560], msg[1248 :+ 6560]) == 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  j_params(hd, 3, msg[7820], msg[7817] & 63, msg[7830] & 63, 0, 0, m, msg[7831], pos);
  bcopy(hd[336 :+ 13], msg[7808 :+ 13]);
  let l : u64 := j_task(tk, hd, msg[7808 :+ 8], msg[7821 :+ 8], inp[0 :+ 64], msg[1248 :+ 6560], 58, 0, m, 1);
  l := j_bound(tk, msg[7821 :+ len(msg) - 7821], l);
  let n : u64 := j_open(pub, sec, hd, msg[1248 :+ 6560], tk[0 :+ l], msg, priv, coins, 0, 7833);
  let spot : u64 := (n != 0) * (104704 + load64(hd[272 :+ 8]));
  commit(pub, sec);
  reply(pub[spot :+ n]);
  stop;
}
proc j_joine (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local tk : pub u8[4928];
  local pk : pub u8[1952];
  if j_used(pub) != 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if len(msg) < 1197 || len(priv) != 1248 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  let o : u64 := 1197 + 1184 * msg[1195];
  if j_comok(msg, 1185) == 0 || msg[1195] <= msg[1184] || len(msg) < o + 12 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if j_comok(msg, o) & (len(msg) == o + 12 + 1184 * msg[o + 10]) & j_set(inp, j_quorum(msg, o), msg[o + 10], 6560) == 0 {
    commit(pub, sec); reply(tk[0 :+ 0]); stop;
  }
  let m : u64 := inp[67];
  let ok : u64 := (inp[64] | inp[65] | inp[66] == 0) & (load64(msg[o :+ 8]) < load64(msg[1185 :+ 8])) & j_okq(inp[2020 + m :+ 4608], 1536);
  if ok == 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  j_pkof(pk, inp[68 + m :+ 32], inp[2020 + m :+ 4608]);
  if same(pk, inp[68 + m :+ 1952]) == 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  let pos : u64 := j_partySlot(hd, inp[68 :+ m], msg[1195], 128 + msg[1184]);
  j_params(hd, 3, 128 + msg[1184], msg[o + 9] & 63, msg[1194] & 63, 0, 0, m, msg[1195], pos);
  bcopy(hd[336 :+ 12], msg[1185 :+ 12]);
  hd[348] := msg[1184];
  let l : u64 := j_task(tk, hd, msg[o :+ 8], msg[1185 :+ 8], inp[0 :+ 64], inp[68 + m :+ 6560], 58, 0, m, 1);
  l := j_bound(tk, msg[1185 :+ o - 1185], l);
  let n : u64 := j_open(pub, sec, hd, inp[68 + m :+ 6560], tk[0 :+ l], msg, priv, coins, o + 12, 1197);
  let spot : u64 := (n != 0) * (104704 + load64(hd[272 :+ 8]));
  commit(pub, sec);
  reply(pub[spot :+ n]);
  stop;
}

/-- rid and th go to hd, and cx is the context of pair keys. The result is 1 if the own hash and the own nonce stand in the reply. -/
proc j_ids (hd : mut pub u8[608]) (cx : mut pub u8[65]) (tk inp : pub u8[]) (c : pub u64) : u64 {
  local h : pub u8[3];
  local y : pub u8[64];
  let n : u64 := 64 * (hd[7] + hd[8]);
  h[0] := 84;
  xof cshake y (h, inp[n :+ 1088 * c]);
  let ok : u64 := same(y, inp[n + 1088 * c + 64 * hd[10] :+ 64]) & same(hd[416 :+ 64], inp[64 * hd[10] :+ 64]);
  h[0] := 64;
  xof cshake y (h, tk, inp[0 :+ n]);
  bcopy(hd[480 :+ 64], y);
  h[0] := 65;
  xof cshake hd[544 :+ 64] (h, y, inp[0 :+ n], inp[n + 1088 * c :+ n]);
  if hd[1] == 1 { bcopy(cx[1 :+ 8], tk[4 :+ 8]); }
  else { h[0] := 68; cx[0] := 1; xof cshake cx[1 :+ 64] (h, tk); }
  return ok;
}
/-- The key of the pair of places i and j from the own secret a and the received secret b. -/
proc j_pairkey (k : mut sec u8[64]) (a b : sec u8[32]) (cx : pub u8[65]) (lo hi : pub u8[1088]) (i j : pub u64) {
  local h : pub u8[6];
  local u : sec u8[64];
  h[0] := 72; h[3] := i; h[4] := j; h[5] := i;
  xof cshake k (h[0 :+ 3], a, h[3 :+ 2], cx, lo, hi);
  xof cshake u (h[0 :+ 3], b, h[4 :+ 2], cx, lo, hi);
  for t in 0..64 { k[t] := k[t] ^ u[t]; }
}
/-- The new pair keys, from the own ciphertexts mine and the received ones got. -/
proc j_pairs (ks : mut sec u8[75048]) (hd : pub u8[608]) (ek : pub u8[1184]) (cx : pub u8[65]) (mine got : pub u8[]) (to : pub u64[2]) {
  local b : sec u8[32];
  local y : sec u8[64];
  let x : u64 := 0;
  for k in 0..256 {
    if k < to[1] {
      let j : u64 := hd[16 + to[0] + k];
      if j != hd[2] {
        kem_dec(b, ks[0 :+ 1152], ks[1152 :+ 32], ek, got[x :+ 1088]);
        if hd[2] < j { j_pairkey(y, ks[38184 + 32 * j :+ 32], b, cx, mine[x :+ 1088], got[x :+ 1088], hd[2], j); }
        else { j_pairkey(y, ks[38184 + 32 * j :+ 32], b, cx, got[x :+ 1088], mine[x :+ 1088], hd[2], j); }
        bcopy(ks[1320 + 64 * j :+ 64], y);
        x := x + 1088;
      }
    }
  }
}
/-- Run keys toward the partners, and the seeds of a rounder. -/
proc j_runkeys (ks : mut sec u8[75048]) (hd : pub u8[608]) {
  local h : pub u8[5];
  local y : sec u8[64];
  let n : u64 := j_npartners(hd);
  let c : u64 := j_nseeds(hd);
  h[0] := 73;
  for k in 0..256 {
    if k < n {
      let j : u64 := hd[16 + k];
      if j != hd[2] {
        if hd[2] < j { h[3] := hd[2]; h[4] := j; } else { h[3] := j; h[4] := hd[2]; }
        xof cshake y (h[0 :+ 3], ks[1320 + 64 * j :+ 64], hd[480 :+ 64], h[3 :+ 2]);
        bcopy(ks[17704 + 64 * j :+ 64], y);
      }
    }
  }
  h[0] := 90;
  h[3] := hd[2];
  for t in 0..64 {
    if t < c {
      h[4] := t;
      xof cshake y (h[0 :+ 3], ks[1192 :+ 64], hd[544 :+ 64], h[3 :+ 2]);
      bcopy(ks[34088 + 64 * t :+ 64], y);
    }
  }
}
/-- The hashes of seeds and of run keys of a batch, from x on. The result is their end. -/
proc j_binds (sx : mut sec u8[]) (ks : sec u8[75048]) (hd : pub u8[608]) (x : pub u64) : u64 {
  local h : pub u8[5];
  let y : u64 := x;
  let n : u64 := j_npartners(hd) * ((hd[1] & 1) ^ 1);
  let c : u64 := j_nseeds(hd);
  h[0] := 78;
  h[3] := hd[2];
  for t in 0..64 {
    if t < c { h[4] := t; xof cshake sx[y :+ 192] (h[0 :+ 3], ks[34088 + 64 * t :+ 64], hd[416 :+ 64], h[3 :+ 2]); y := y + 192; }
  }
  h[0] := 77;
  for k in 0..256 {
    if k < n {
      let j : u64 := hd[16 + k];
      if j != hd[2] {
        if hd[2] < j { h[3] := hd[2]; h[4] := j; } else { h[3] := j; h[4] := hd[2]; }
        xof cshake sx[y :+ 192] (h[0 :+ 3], ks[17704 + 64 * j :+ 64], hd[480 :+ 64], h[3 :+ 2]);
        y := y + 192;
      }
    }
  }
  return y;
}
/-- The new keys; the secrets that made them are erased. -/
proc j_rekey (ks : mut sec u8[75048]) (hd : pub u8[608]) (ek : pub u8[1184]) (cx : pub u8[65]) (mine got : pub u8[]) (ft : pub u64[2]) {
  j_pairs(ks, hd, ek, cx, mine, got, ft);
  j_runkeys(ks, hd);
  bzero(ks[0 :+ 1184]);
  bzero(ks[38184 :+ 8192]);
  if hd[1] != 1 { bzero(ks[1192 :+ 64]); }
}
/-- The message of round 2 with its hashes stands in the scratch after 64 bytes. The result is its length. -/
proc j_dealt (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75048]) : u64 {
  let x : u64 := load64(hd[288 :+ 8]);
  j_efirst(px, sx, res, hd, ks);
  let y : u64 := j_binds(sx, ks, hd, x + res[1]);
  return y - x - 64;
}
/-- The run begins: hd goes to the store. -/
proc j_begun (pub : mut pub u8[]) (hd : mut pub u8[608]) (res : pub u64[4]) {
  hd[9] := 2;
  j_put64(hd[304 :+ 8], res[2]);
  j_put64(hd[312 :+ 8], res[3]);
  bcopy(pub[6560 :+ 608], hd);
  pub[0] := 2;
}
proc j_firste (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local cx : pub u8[65];
  local ft : pub u64[2];
  local res : pub u64[4];
  local ks : sec u8[75048];
  if len(pub) == 0 { commit(pub, sec); reply(cx[0 :+ 0]); stop; }
  if pub[0] != 1 { commit(pub, sec); reply(cx[0 :+ 0]); stop; }
  bcopy(hd, pub[6560 :+ 608]);
  j_keyed(ft, hd);
  let n : u64 := hd[7] + hd[8];
  let c : u64 := ft[1] - ((ft[0] <= hd[10]) & (hd[10] < ft[0] + ft[1]));
  if len(inp) != 128 * n + 1088 * c { pub[0] := 6; bzero(sec); commit(pub, sec); reply(cx[0 :+ 0]); stop; }
  let tl : u64 := load64(hd[296 :+ 8]);
  let good : u64 := j_ids(hd, cx, pub[8352 :+ tl], inp, c);
  if good == 0 { pub[0] := 6; bzero(sec); commit(pub, sec); reply(cx[0 :+ 0]); stop; }
  let o : u64 := 104704 + load64(hd[272 :+ 8]);
  let x : u64 := load64(hd[288 :+ 8]);
  bcopy(ks, sec[0 :+ 75048]);
  j_rekey(ks, hd, pub[7168 :+ 1184], cx, pub[o + 64 :+ 1088 * c], inp[64 * n :+ 1088 * c], ft);
  bcopy(sec[0 :+ 75048], ks);
  let l : u64 := j_dealt(pub[104704 :+ len(pub) - 104704], sec[75048 :+ len(sec) - 75048], res, hd, ks);
  reveal pub[o :+ l] := sec[75112 + x :+ l];
  j_begun(pub, hd, res);
  commit(pub, sec);
  reply(pub[o :+ l]);
  stop;
}
end Threshold.JCode
