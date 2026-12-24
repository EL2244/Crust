import MoulinProg.SStartCode
import Sponge.OKemCode
/-! The procedures that reach the hash function of ML-KEM, with this function on oracles. -/
namespace Threshold.JCode.Ora
open Threshold.Lang Threshold.Lang.Notation Threshold.Code Threshold.KCode.Ora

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
/-- The new keys; the secrets that made them are erased. -/
proc j_rekey (ks : mut sec u8[75048]) (hd : pub u8[608]) (ek : pub u8[1184]) (cx : pub u8[65]) (mine got : pub u8[]) (ft : pub u64[2]) {
  j_pairs(ks, hd, ek, cx, mine, got, ft);
  j_runkeys(ks, hd);
  bzero(ks[0 :+ 1184]);
  bzero(ks[38184 :+ 8192]);
  if hd[1] != 1 { bzero(ks[1192 :+ 64]); }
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
end Threshold.JCode.Ora
