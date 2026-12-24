import MoulinProg.SPlug
import MoulinProg.OPostCode
import Lang.Types
/-! The entries step, close and handed. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The number of replies on which step 1 of the check is formed. -/
proc j_k (hd : pub u8[608]) : u64 {
  let k : u64 := 15;
  if hd[1] == 2 { k := 9; } else if hd[1] == 4 { k := 10; }
  return k;
}
proc j_dealers (hd : pub u8[608]) : u64 {
  let n : u64 := 2 * hd[3] + 1;
  if hd[1] == 3 { n := hd[7]; }
  return n;
}
proc j_stop (hd : pub u8[608]) : u64 {
  let n : u64 := j_k(hd) + 7;
  if hd[1] == 3 { n := 4 + (hd[7] <= hd[10]); } else if hd[7] <= hd[10] { n := 16; }
  return n;
}
/-- The number of seeds of this place, and the number of first places among which it has its partners. -/
proc j_nseeds (hd : pub u8[608]) : u64 {
  let c : u64 := 0;
  if hd[1] & 1 == 0 && hd[10] < j_dealers(hd) {
    if hd[1] == 2 { c := 2 * hd[5]; } else if 16 < hd[5] { c := hd[5] + (hd[5] >> 2); } else { c := hd[5] + 4; }
  }
  return c;
}
proc j_npartners (hd : pub u8[608]) : u64 {
  let n : u64 := j_dealers(hd);
  if hd[10] < n || hd[1] == 4 { n := hd[7] + hd[8]; }
  return n;
}
/-- The number of places that the list of this round names. -/
proc j_listed (hd : pub u8[608]) (round : pub u64) : u64 {
  let n : u64 := hd[7] + hd[8];
  if hd[1] & 1 == 0 && j_k(hd) + 8 < round { n := hd[7]; }
  return n;
}
proc j_row (li : mut pub u64[9]) (a b c d e f g h i : pub u64) {
  li[0] := a; li[1] := b; li[2] := c; li[3] := d; li[4] := e; li[5] := f; li[6] := g; li[7] := h; li[8] := i;
}
/-- The List or Echo on r replies: 0 none, 1 a List, 2 + name an Echo | senders (the first places) | receivers from, count | lengths before the
position li[4], and from it on. -/
proc j_lst (li : mut pub u64[9]) (hd : pub u8[608]) (r : pub u64) {
  let s : u64 := hd[7];
  let m : u64 := hd[7] + hd[8];
  let d : u64 := j_dealers(hd);
  let k : u64 := j_k(hd);
  j_row(li, 0, 0, 0, 0, 0, 0, 0, 0, 0);
  if hd[1] == 4 {
    if r == 1 { j_row(li, 2, m, 0, s, 0, 0, 0, 0, 0); }
    else if r == 9 { j_row(li, 17, m, 0, s, 0, 0, 0, 0, 0); }
    else if r == 10 { j_row(li, 1, d, 0, 0, 0, 0, 0, 24, 32); }
    else if r == 12 || r == 14 { j_row(li, 1, d, 0, 0, 0, 0, 0, 12, 0); }
    else if r == 15 { j_row(li, 3, m, 0, s, s, 84, 32, 36, 0); }
    else if r == 16 { j_row(li, 4, m, 0, s, 0, 0, 0, 0, 0); }
  }
  else if r == 1 { j_row(li, 2, m, 0, m, 0, 0, 0, 0, 0); }
  else if hd[1] == 3 {
    if r == 3 { j_row(li, 5, s, 0, m, 0, 0, 0, 16, 32); }
    else if r == 4 { j_row(li, 6, m, s, m - s, 0, 0, 0, 16, 32); }
  }
  else if r == k { j_row(li, 1, d, 0, 0, 0, 0, 0, 12, 32); }
  else if r == k + 2 || r == k + 4 { j_row(li, 1, d, 0, 0, 0, 0, 0, 12, 0); }
  else if r == k + 5 { j_row(li, 3, s, 0, s, d, 60, 32, 12, 32); }
  else if r == k + 6 { j_row(li, 4, s, 0, s, 0, 0, 0, 0, 0); }
}
/-- The form of the reply in a run before its outputs. -/
proc j_runform (pl : mut pub u64[2320]) (li : mut pub u64[9]) (hd : pub u8[608]) {
  let r : u64 := hd[9] - 2;
  j_plan(pl, hd);
  j_lst(li, hd, r);
  let gets : u64 := (2 <= li[0]) & (li[2] <= hd[10]) & (hd[10] < li[2] + li[3]);
  for k in 0..li[1] {
    let j : u64 := hd[16 + k];
    if k < li[4] { pl[16 + 2 * j] := li[5]; pl[17 + 2 * j] := li[6]; } else { pl[16 + 2 * j] := li[7]; pl[17 + 2 * j] := li[8]; }
    pl[2064 + j] := gets & (j != hd[2]);
  }
  pl[2] := (r == 1) & (hd[1] < 3);
  pl[8] := 64 * (r != 0);
  pl[9] := j_listed(hd, hd[9]);
}
/-- The form of the reply after the outputs, and the name of its tags. The result is 1 for a Spread. -/
proc j_postform (pl : mut pub u64[2320]) (nm : mut pub u8[1]) (hd : pub u8[608]) : u64 {
  let n : u64 := hd[9] - 2;
  let f : u64 := hd[3];
  let rc : u64 := j_listed(hd, hd[9]);
  let sym : u64 := 0;
  nm[0] := 8;
  if hd[1] == 3 { j_form(pl, hd, hd[7], hd[8], 0, 0, 16, 64, rc); }
  else if hd[1] == 1 {
    if n == 22 { pl[0] := 3926; pl[1] := 3926; pl[8] := 64; pl[9] := rc; }
    else if n == 23 { nm[0] := 5; j_form(pl, hd, 0, hd[7], 12, 0, 16, 64, rc); }
    else if n == 24 { nm[0] := 6; sym := 1; j_form(pl, hd, 0, hd[7], 0, (2048 + f) / (f + 1), 1552, 64, rc); }
    else if n == 25 { nm[0] := 7; j_form(pl, hd, 0, hd[7], 88, (2048 + f) / (f + 1) + 86, 16, 64, rc); }
    else { j_form(pl, hd, 0, hd[7], 0, 0, 16, 64, rc); }
  }
  else if n == j_k(hd) + 7 { nm[0] := 9; sym := 1; j_form(pl, hd, 0, hd[7], (3840 + f) / (f + 1), (2048 * hd[5] + f) / (f + 1), 1552, 64, rc); }
  else { nm[0] := 10; j_form(pl, hd, 0, hd[7], (3840 + f) / (f + 1), (2048 * hd[5] + f) / (f + 1), 16, 64, rc); }
  return sym;
}
/-- 1 if the own hash stands in the list and the sum of tags is the expected one. -/
proc j_receive (ks : sec u8[85672]) (hd : pub u8[608]) (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local h : pub u8[4];
  local y : pub u8[64];
  let n : u64 := ix[6] - ix[5];
  h[0] := 85;
  h[3] := n;
  xof cshake y (h, inp[ix[5] :+ n], inp[ix[4] :+ ix[5] - ix[4]]);
  return same(y, inp[ix[6] + 64 * hd[10] :+ 64]) & same(inp[ix[5] :+ n], ks[1640 :+ n]);
}
/-- The squares of the n packed values of s. -/
proc j_rootsq (z : mut pub u8[]) (s : pub u8[]) (n : pub u64) {
  local t : pub u64[512];
  for b in 0..(n + 511) >> 9 {
    let m : u64 := n - 512 * b;
    if 512 < m { m := 512; }
    j_unpack(t[0 :+ m], s[2304 * b :+ j_lenp(m)], 16291530649);
    for i in 0..m { t[i] := j_mul(t[i], t[i], 16291530649); }
    j_pack(z[2304 * b :+ j_lenp(m)], t[0 :+ m], 16291530649);
  }
}
/-- The next th goes to hd; room takes the squares, if roots came. -/
proc j_nextth (hd : mut pub u8[608]) (room : mut pub u8[]) (th : pub u8[64]) (inp : pub u8[]) (ix : pub u64[1288]) (pl : pub u64[2320]) {
  let l : u64 := pl[2] * j_lenp(pl[0]);
  j_rootsq(room[0 :+ l], inp[8 :+ l], pl[2] * pl[0]);
  j_view(hd[544 :+ 64], th, inp, room[0 :+ l], inp[ix[6] :+ ix[7] - ix[6]], 8 + l, ix[4], 1);
}
/-- The places of the next message: from, count, count without the own place, and whether it is the last one. -/
proc j_peers (to : mut pub u64[4]) (hd : pub u8[608]) (round : pub u64) {
  to[0] := 0;
  to[1] := j_listed(hd, round);
  if hd[1] == 3 && round == 7 { to[0] := hd[7]; to[1] := hd[8]; }
  to[2] := to[1] - ((to[0] <= hd[10]) & (hd[10] < to[0] + to[1]));
  to[3] := ((hd[1] == 3) & (round == 6) & (hd[10] < hd[7])) | ((hd[1] & 1 == 0) & (round == j_k(hd) + 8) & (hd[7] <= hd[10]));
}
/-- A reply in a run before its outputs: 0 if Form fails, 1 if a test fails, else 2, and then the text of the next message stands with its tags. -/
proc j_run (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (rho : pub u8[32]) (hd : pub u8[608])
    (ks : sec u8[85672]) (inp : pub u8[]) (ix : pub u64[1288]) (passes : pub u64) : u64 {
  local li : pub u64[9];
  local nm : pub u8[1];
  local seed : pub u8[32];
  let x : u64 := res[0];
  if hd[1] != 1 { bcopy(seed, rho); }
  let r : u64 := j_enext(px, sx, res, hd, ks, seed, inp, ix);
  if r == 2 {
    if passes == 1 { res[0] := x; j_pass(px, sx, res, hd, ks, seed); }
    else {
      j_lst(li, hd, hd[9] - 1);
      if 2 <= li[0] && hd[10] < li[1] {
        nm[0] := li[0] - 2;
        let o : u64 := load64(hd[288 :+ 8]) + x;
        let y : u64 := j_tags(sx, ks, hd, nm, li[2], li[3], res[2], res[3], o + res[1]);
        res[1] := y - o;
      }
    }
  }
  return r;
}
/-- The verdict. -/
proc j_verdict (pre bad ok : sec u64) (tells : pub u64) : u64 { return sel(pre, sel(bad < 256, sel(tells, 2 + bad, 0), ok), 0); }
/-- The message is sealed and turns public after the public part of the stored share, if one is written. The result is the length of both. -/
proc j_send (pub : mut pub u8[]) (sec : mut sec u8[]) (hd : mut pub u8[608]) (ks : sec u8[85672]) (kt : pub u8[8736]) (res to : pub u64[4])
    (file : pub u64) : u64 {
  local sk : sec u8[64];
  let x : u64 := load64(hd[288 :+ 8]);
  let o : u64 := 108800 + load64(hd[272 :+ 8]);
  let n : u64 := (64 + 64 * to[3]) * to[2] + res[1];
  j_seal(sec[85672 :+ len(sec) - 85672], sk, ks, hd, hd[544 :+ 64], to[0], to[1], to[2], 0, to[3], x, res[1]);
  bcopy(sec[1640 :+ 64], sk);
  if file == 1 {
    bcopy(pub[o :+ 64], hd[544 :+ 64]);
    bcopy(pub[o + 64 :+ 8736], kt);
    bcopy(pub[o + 8800 :+ 13], hd[336 :+ 13]);
  }
  reveal pub[o + 8813 * file :+ n] := sec[85672 + x :+ n];
  hd[9] := hd[9] + 1;
  j_put64(hd[304 :+ 8], res[2]);
  j_put64(hd[312 :+ 8], res[3]);
  bcopy(pub[8736 :+ 608], hd);
  bcopy(pub[1 :+ 8736], kt);
  return 8813 * file + n;
}

/-- The form of the awaited reply, the name of its tags, and in fl: 1 for a Spread; 1 if the own entry has the lengths of the form. -/
proc j_await (pl : mut pub u64[2320]) (nm : mut pub u8[1]) (fl : mut pub u64[2]) (hd : pub u8[608]) (st : pub u64) {
  local li : pub u64[9];
  fl[0] := 0;
  fl[1] := 1;
  if st == 2 {
    j_runform(pl, li, hd);
    nm[0] := (li[0] + 254) & 255;
    if hd[10] < li[1] { fl[1] := (load64(hd[304 :+ 8]) == pl[16 + 2 * hd[2]]) & (load64(hd[312 :+ 8]) == pl[17 + 2 * hd[2]]); }
  } else { let sym : u64 := j_postform(pl, nm, hd); fl[0] := sym; }
}
/-- 1 in the step that passes the commit point. -/
proc j_passes (hd : pub u8[608]) (to : pub u64[4]) (st : pub u64) : u64 { return (st == 2) & (hd[9] - 1 == j_stop(hd)) & (to[3] ^ 1); }
/-- All tests on a reply of the awaited form, and the text of the next message. The result is the verdict. -/
proc j_judge (pub : mut pub u8[]) (sec : mut sec u8[]) (hd : mut pub u8[608]) (kt : mut pub u8[8736]) (res to : mut pub u64[4])
    (ks : sec u8[85672]) (th : pub u8[64]) (nm : pub u8[1]) (fl : pub u64[2]) (inp : pub u8[]) (ix : pub u64[1288]) (pl : pub u64[2320])
    (st : pub u64) : u64 {
  let l : u64 := j_lenp(pl[16 + 2 * hd[2]]) + 3 * pl[17 + 2 * hd[2]];
  let b : u64 := 85672 + sel(st == 3, j_hold(hd), 0);
  let pre : u64 := j_receive(ks, hd, inp, ix) & fl[1] & same(sec[b :+ l], inp[ix[8 + hd[2]] :+ l]);
  let bad : u64 := j_checks(ks, th, nm, inp, ix, pl, hd[2], fl[0]);
  let o : u64 := 108800 + load64(hd[272 :+ 8]);
  j_nextth(hd, pub[o :+ len(pub) - o], th, inp, ix, pl);
  j_peers(to, hd, hd[9] + 1);
  res[0] := (64 + 64 * to[3]) * to[2];
  let ok : u64 := 0;
  if st == 2 {
    let passes : u64 := j_passes(hd, to, st);
    let r : u64 := j_run(pub[108800 :+ len(pub) - 108800], sec[85672 :+ len(sec) - 85672], res, kt[0 :+ 32], hd, ks, inp, ix, passes);
    pre := pre & (r != 0);
    ok := r == 2;
  } else { ok := j_post(pub[108800 :+ len(pub) - 108800], sec[85672 :+ len(sec) - 85672], res, kt, hd, ks, inp, ix); }
  return j_verdict(pre, bad, ok, (hd[1] & 1) ^ 1);
}

proc j_stepe (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local th : pub u8[64];
  local kt : pub u8[8736];
  local nm : pub u8[1];
  local fl : pub u64[2];
  local pl : pub u64[2320];
  local ix : pub u64[1288];
  local res : pub u64[4];
  local to : pub u64[4];
  local ks : sec u8[85672];
  local fs : sec u8[31424];
  if len(pub) == 0 { commit(pub, sec); reply(th[0 :+ 0]); stop; }
  let st : u64 := pub[0];
  if st != 2 && st != 3 { commit(pub, sec); reply(th[0 :+ 0]); stop; }
  bcopy(hd, pub[8736 :+ 608]);
  j_await(pl, nm, fl, hd, st);
  let good : u64 := j_read(ix, pl, inp);
  if good == 0 { commit(pub, sec); reply(th[0 :+ 0]); stop; }
  bcopy(ks, sec[0 :+ 85672]);
  bcopy(kt, pub[1 :+ 8736]);
  bcopy(th, hd[544 :+ 64]);
  let v : u64 := j_judge(pub, sec, hd, kt, res, to, ks, th, nm, fl, inp, ix, pl, st);
  let quiet : u64 := (st == 3) & (hd[1] & 1 == 0) & (fl[0] == 0);
  let w : u64 := reveal(sel(v == quiet, 0, v));
  if 2 <= w { pub[0] := 6; bzero(sec); nm[0] := w - 2; commit(pub, sec); reply(nm); stop; }
  if quiet == 1 {
    pub[0] := 4;
    sec[1568] := v;
    bcopy(pub[8736 :+ 608], hd);
    j_ready(pub, hd[5]);
    commit(pub, sec); reply(th[0 :+ 0]); stop;
  }
  if w == 0 { pub[0] := 6; bzero(sec); commit(pub, sec); reply(th[0 :+ 0]); stop; }
  if st == 3 && (hd[1] == 3 || hd[9] == 28) { pub[0] := 5; bzero(sec); commit(pub, sec); reply(th); stop; }
  let passes : u64 := j_passes(hd, to, st);
  let file : u64 := (hd[9] == 27) | (passes & (hd[1] == 3));
  let o : u64 := 108800 + load64(hd[272 :+ 8]);
  let x : u64 := 85672 + 200000 + load64(hd[288 :+ 8]);
  if file == 1 { bcopy(fs, sec[x :+ 31424]); bzero(sec[x :+ 31424]); }
  let n : u64 := j_send(pub, sec, hd, ks, kt, res, to, file);
  if passes == 1 { pub[0] := 3; bzero(sec[1576 :+ 64]); bzero(sec[18088 :+ 28672]); bzero(sec[85672 + load64(hd[280 :+ 8]) :+ len(sec) - 85672 - load64(hd[280 :+ 8])]); }
  if to[3] == 1 { pub[0] := 6; bzero(sec); }
  commit(pub, sec);
  reply(pub[o :+ n], fs[0 :+ 31424 * file]);
  stop;
}

proc j_closee (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local sk : sec u8[64];
  local ks : sec u8[85672];
  if len(pub) == 0 { commit(pub, sec); reply(hd[0 :+ 0]); stop; }
  if pub[0] != 2 || len(inp) != 0 { commit(pub, sec); reply(hd[0 :+ 0]); stop; }
  bcopy(hd, pub[8736 :+ 608]);
  if hd[1] & 1 == 1 || j_k(hd) + 8 <= hd[9] { commit(pub, sec); reply(hd[0 :+ 0]); stop; }
  bcopy(ks, sec[0 :+ 85672]);
  let m : u64 := hd[7] + hd[8];
  let x : u64 := load64(hd[288 :+ 8]);
  let y : u64 := 85672 + x + 128 * (m - 1);
  let c : u64 := j_nseeds(hd);
  let n : u64 := j_npartners(hd);
  bzero(sec[y :+ 64]);
  bcopy(sec[y + 64 :+ 64 * c], ks[34472 :+ 64 * c]);
  let l : u64 := 64 + 64 * c;
  for k in 0..n {
    let j : u64 := hd[16 + k];
    if j != hd[2] { bcopy(sec[y + l :+ 64], ks[18088 + 64 * j :+ 64]); l := l + 64; }
  }
  j_seal(sec[85672 :+ len(sec) - 85672], sk, ks, hd, hd[480 :+ 64], 0, m, m - 1, 1, 1, x, l);
  let o : u64 := 108800 + load64(hd[272 :+ 8]);
  reveal pub[o :+ 128 * (m - 1) + l] := sec[85672 + x :+ 128 * (m - 1) + l];
  pub[0] := 6;
  bzero(sec);
  commit(pub, sec);
  reply(pub[o :+ 128 * (m - 1) + l]);
  stop;
}

proc j_handede (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local to : pub u64[4];
  local t : sec u8[64];
  local nm : pub u8[1];
  if len(pub) == 0 { commit(pub, sec); reply(nm[0 :+ 0]); stop; }
  if pub[0] != 2 && pub[0] != 3 { commit(pub, sec); reply(nm[0 :+ 0]); stop; }
  bcopy(hd, pub[8736 :+ 608]);
  j_peers(to, hd, hd[9]);
  if hd[1] & 1 == 1 || hd[9] < 3 || len(inp) != 64 * to[2] { commit(pub, sec); reply(nm[0 :+ 0]); stop; }
  let bad : u64 := 256;
  let c : u64 := 0;
  for k in 0..256 {
    if k < to[1] {
      let j : u64 := hd[16 + k];
      if j != hd[2] {
        j_vtag(t, sec[1704 + 64 * j :+ 64], hd[544 :+ 64], j, hd[2], 0);
        let ok : u64 := same(t, inp[64 * c :+ 64]);
        bad := sel(ok | (bad < 256), bad, j);
        c := c + 1;
      }
    }
  }
  let w : u64 := reveal(sel(bad < 256, 2 + bad, 0));
  pub[0] := 6;
  bzero(sec);
  if 2 <= w { nm[0] := w - 2; commit(pub, sec); reply(nm); stop; }
  commit(pub, sec);
  reply(nm[0 :+ 0]);
  stop;
}
end Threshold.JCode
