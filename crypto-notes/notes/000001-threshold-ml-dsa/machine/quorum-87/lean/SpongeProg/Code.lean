import MoulinProg.SStartCode
import Sponge.OKemCode
/-! The procedures that reach the hash function of ML-KEM, with this function on oracles. -/
namespace Threshold.JCode.Ora
open Threshold.Lang Threshold.Lang.Notation Threshold.Code Threshold.KCode.Ora

proc j_makee (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local ek : sec u8[1568];
  local out : pub u8[1568];
  local os : sec u8[1632];
  if len(coins) != 128 { reply(out[0 :+ 0]); stop; }
  kem_gen(ek, os[0 :+ 1536], coins[0 :+ 32]);
  bcopy(os[1536 :+ 96], coins[32 :+ 96]);
  reveal out[0 :+ 1568] := ek[0 :+ 1568];
  reply(out, os);
  stop;
}
/-- The ciphertexts go to the places from x on, and their secrets to the table. The result is their end. -/
proc j_caps (sec : mut sec u8[]) (msg : pub u8[]) (hd : pub u8[608]) (tk : pub u8[]) (to : pub u64[2]) (lo hi x : pub u64) : u64 {
  local h : pub u8[5];
  local m : sec u8[32];
  local c : sec u8[1568];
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
        xof cshake m (h[0 :+ 3], sec[1576 :+ 64], h[3 :+ 2], msg[e :+ 1568], tk);
        kem_enc(c, a, msg[e :+ 1568], m);
        bcopy(sec[y :+ 1568], c);
        bcopy(sec[38568 + 32 * j :+ 32], a);
        y := y + 1568;
      }
    }
  }
  return y;
}
/-- Round 1, if room, coins and keys pass. The result is the length of the message, or 0. -/
proc j_open (pub : mut pub u8[]) (sec : mut sec u8[]) (hd : mut pub u8[608]) (kt : pub u8[8736]) (tk msg : pub u8[]) (priv coins : sec u8[])
    (lo hi : pub u64) : u64 {
  local to : pub u64[2];
  let n : u64 := 0;
  j_keyed(to, hd);
  let fits : u64 := j_room(hd, len(pub), len(sec));
  if fits & (len(coins) == 72) & j_eks(msg, hd, to, lo, hi) == 1 {
    let x : u64 := 85672 + load64(hd[288 :+ 8]);
    let o : u64 := 108800 + load64(hd[272 :+ 8]);
    j_load(sec, priv, hd);
    j_drawn(sec, hd, msg[0 :+ 1568], priv[1568 :+ 64], coins[0 :+ 72], x);
    n := j_caps(sec, msg, hd, tk, to, lo, hi, x + 64);
    n := n - x;
    reveal pub[o :+ n] := sec[x :+ n];
    for i in 0..64 { hd[416 + i] := pub[o + i]; }
    j_put64(hd[296 :+ 8], len(tk));
    bcopy(pub[8736 :+ 608], hd);
    bcopy(pub[1 :+ 8736], kt);
    bcopy(pub[9344 :+ 1568], msg[0 :+ 1568]);
    bcopy(pub[10912 :+ len(tk)], tk);
    pub[0] := 1;
  }
  return n;
}
proc j_keygene (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local kt : pub u8[8736];
  local tk : pub u8[6464];
  local set : pub u8[128];
  if j_used(pub) != 0 { commit(pub, sec); reply(kt[0 :+ 0]); stop; }
  if len(inp) != 0 || len(msg) < 1581 || len(priv) != 1632 { commit(pub, sec); reply(kt[0 :+ 0]); stop; }
  let m : u64 := msg[1579];
  if j_comok(msg, 1569) == 0 || m <= msg[1568] || len(msg) != 1581 + 1568 * m { commit(pub, sec); reply(kt[0 :+ 0]); stop; }
  for k in 0..128 { set[k] := k; }
  let pos : u64 := j_partySlot(hd, set[0 :+ m], 0, msg[1568]);
  j_params(hd, 1, msg[1568], msg[1578] & 63, msg[1578] & 63, 0, 0, m, 0, pos);
  bcopy(hd[336 :+ 12], msg[1569 :+ 12]);
  hd[348] := msg[1568];
  let l : u64 := j_task(tk, hd, msg[1569 :+ 8], msg[1569 :+ 8], kt[0 :+ 64], kt, 52, 0, m, 0);
  l := j_bound(tk, msg[1569 :+ 12 + 1568 * m], l);
  let n : u64 := j_open(pub, sec, hd, kt, tk[0 :+ l], msg, priv, coins, 1581, 1581);
  let spot : u64 := (n != 0) * (108800 + load64(hd[272 :+ 8]));
  commit(pub, sec);
  reply(pub[spot :+ n]);
  stop;
}
proc j_batche (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local tk : pub u8[6464];
  if j_used(pub) != 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if len(msg) != 10381 || len(priv) != 33056 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if j_comok(msg, 10368) & j_set(inp, j_quorum(msg, 10368), msg[10378], 0) == 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  let k : u64 := inp[64];
  let kap : u64 := inp[65];
  let w : u64 := inp[66];
  let m : u64 := inp[67];
  let f : u64 := msg[10377] & 63;
  let pos : u64 := j_partySlot(hd, inp[68 :+ m], 0, msg[10380]);
  let ok : u64 := (pos < 256) & (k == 32) & same(inp[0 :+ 64], msg[1568 :+ 64]);
  ok := ok & (1 <= kap) & (2 * (f + kap) <= m + 1) & (j_quorum(msg, 10368) <= w) & (w <= m);
  if ok == 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  j_params(hd, 4, msg[10380], f, f, k, kap, w, m - w, pos);
  bcopy(hd[336 :+ 13], msg[10368 :+ 13]);
  let l : u64 := j_task(tk, hd, msg[10368 :+ 8], msg[10368 :+ 8], inp[0 :+ 64], msg[1632 :+ 8736], 53, w, m, 1);
  let n : u64 := j_open(pub, sec, hd, msg[1632 :+ 8736], tk[0 :+ l], msg, priv, coins, 0, 0);
  let spot : u64 := (n != 0) * (108800 + load64(hd[272 :+ 8]));
  commit(pub, sec);
  reply(pub[spot :+ n]);
  stop;
}
proc j_leavee (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local tk : pub u8[6464];
  if j_used(pub) != 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if len(msg) < 10393 || len(priv) != 33056 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if j_comok(msg, 10368) & j_comok(msg, 10381) & (len(msg) == 10393 + 1568 * msg[10391]) & j_set(inp, j_quorum(msg, 10368), msg[10378], 8736) == 0 {
    commit(pub, sec); reply(tk[0 :+ 0]); stop;
  }
  let m : u64 := inp[67];
  let pos : u64 := j_partySlot(hd, inp[68 :+ m], msg[10391], msg[10380]);
  let ok : u64 := (pos < m) & (inp[64] | inp[65] | inp[66] == 0) & (load64(msg[10368 :+ 8]) < load64(msg[10381 :+ 8]));
  if ok & same(inp[0 :+ 64], msg[1568 :+ 64]) & same(inp[68 + m :+ 8736], msg[1632 :+ 8736]) == 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  j_params(hd, 3, msg[10380], msg[10377] & 63, msg[10390] & 63, 0, 0, m, msg[10391], pos);
  bcopy(hd[336 :+ 13], msg[10368 :+ 13]);
  let l : u64 := j_task(tk, hd, msg[10368 :+ 8], msg[10381 :+ 8], inp[0 :+ 64], msg[1632 :+ 8736], 54, 0, m, 1);
  l := j_bound(tk, msg[10381 :+ len(msg) - 10381], l);
  let n : u64 := j_open(pub, sec, hd, msg[1632 :+ 8736], tk[0 :+ l], msg, priv, coins, 0, 10393);
  let spot : u64 := (n != 0) * (108800 + load64(hd[272 :+ 8]));
  commit(pub, sec);
  reply(pub[spot :+ n]);
  stop;
}
proc j_joine (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local tk : pub u8[6464];
  local pk : pub u8[2592];
  if j_used(pub) != 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if len(msg) < 1581 || len(priv) != 1632 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  let o : u64 := 1581 + 1568 * msg[1579];
  if j_comok(msg, 1569) == 0 || msg[1579] <= msg[1568] || len(msg) < o + 12 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  if j_comok(msg, o) & (len(msg) == o + 12 + 1568 * msg[o + 10]) & j_set(inp, j_quorum(msg, o), msg[o + 10], 8736) == 0 {
    commit(pub, sec); reply(tk[0 :+ 0]); stop;
  }
  let m : u64 := inp[67];
  let ok : u64 := (inp[64] | inp[65] | inp[66] == 0) & (load64(msg[o :+ 8]) < load64(msg[1569 :+ 8])) & j_okq(inp[2660 + m :+ 6144], 2048);
  if ok == 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  j_pkof(pk, inp[68 + m :+ 32], inp[2660 + m :+ 6144]);
  if same(pk, inp[68 + m :+ 2592]) == 0 { commit(pub, sec); reply(tk[0 :+ 0]); stop; }
  let pos : u64 := j_partySlot(hd, inp[68 :+ m], msg[1579], 128 + msg[1568]);
  j_params(hd, 3, 128 + msg[1568], msg[o + 9] & 63, msg[1578] & 63, 0, 0, m, msg[1579], pos);
  bcopy(hd[336 :+ 12], msg[1569 :+ 12]);
  hd[348] := msg[1568];
  let l : u64 := j_task(tk, hd, msg[o :+ 8], msg[1569 :+ 8], inp[0 :+ 64], inp[68 + m :+ 8736], 54, 0, m, 1);
  l := j_bound(tk, msg[1569 :+ o - 1569], l);
  let n : u64 := j_open(pub, sec, hd, inp[68 + m :+ 8736], tk[0 :+ l], msg, priv, coins, o + 12, 1581);
  let spot : u64 := (n != 0) * (108800 + load64(hd[272 :+ 8]));
  commit(pub, sec);
  reply(pub[spot :+ n]);
  stop;
}
/-- The new pair keys, from the own ciphertexts mine and the received ones got. -/
proc j_pairs (ks : mut sec u8[85672]) (hd : pub u8[608]) (ek : pub u8[1568]) (cx : pub u8[65]) (mine got : pub u8[]) (to : pub u64[2]) {
  local b : sec u8[32];
  local y : sec u8[64];
  let x : u64 := 0;
  for k in 0..256 {
    if k < to[1] {
      let j : u64 := hd[16 + to[0] + k];
      if j != hd[2] {
        kem_dec(b, ks[0 :+ 1536], ks[1536 :+ 32], ek, got[x :+ 1568]);
        if hd[2] < j { j_pairkey(y, ks[38568 + 32 * j :+ 32], b, cx, mine[x :+ 1568], got[x :+ 1568], hd[2], j); }
        else { j_pairkey(y, ks[38568 + 32 * j :+ 32], b, cx, got[x :+ 1568], mine[x :+ 1568], hd[2], j); }
        bcopy(ks[1704 + 64 * j :+ 64], y);
        x := x + 1568;
      }
    }
  }
}
/-- The new keys; the secrets that made them are erased. -/
proc j_rekey (ks : mut sec u8[85672]) (hd : pub u8[608]) (ek : pub u8[1568]) (cx : pub u8[65]) (mine got : pub u8[]) (ft : pub u64[2]) {
  j_pairs(ks, hd, ek, cx, mine, got, ft);
  j_runkeys(ks, hd);
  bzero(ks[0 :+ 1568]);
  bzero(ks[38568 :+ 8192]);
  if hd[1] != 1 { bzero(ks[1576 :+ 64]); }
}
proc j_firste (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local cx : pub u8[65];
  local ft : pub u64[2];
  local res : pub u64[4];
  local ks : sec u8[85672];
  if len(pub) == 0 { commit(pub, sec); reply(cx[0 :+ 0]); stop; }
  if pub[0] != 1 { commit(pub, sec); reply(cx[0 :+ 0]); stop; }
  bcopy(hd, pub[8736 :+ 608]);
  j_keyed(ft, hd);
  let n : u64 := hd[7] + hd[8];
  let c : u64 := ft[1] - ((ft[0] <= hd[10]) & (hd[10] < ft[0] + ft[1]));
  if len(inp) != 128 * n + 1568 * c { pub[0] := 6; bzero(sec); commit(pub, sec); reply(cx[0 :+ 0]); stop; }
  let tl : u64 := load64(hd[296 :+ 8]);
  let good : u64 := j_ids(hd, cx, pub[10912 :+ tl], inp, c);
  if good == 0 { pub[0] := 6; bzero(sec); commit(pub, sec); reply(cx[0 :+ 0]); stop; }
  let o : u64 := 108800 + load64(hd[272 :+ 8]);
  let x : u64 := load64(hd[288 :+ 8]);
  bcopy(ks, sec[0 :+ 85672]);
  j_rekey(ks, hd, pub[9344 :+ 1568], cx, pub[o + 64 :+ 1568 * c], inp[64 * n :+ 1568 * c], ft);
  bcopy(sec[0 :+ 85672], ks);
  let l : u64 := j_dealt(pub[108800 :+ len(pub) - 108800], sec[85672 :+ len(sec) - 85672], res, hd, ks);
  reveal pub[o :+ l] := sec[85736 + x :+ l];
  j_begun(pub, hd, res);
  commit(pub, sec);
  reply(pub[o :+ l]);
  stop;
}
end Threshold.JCode.Ora
