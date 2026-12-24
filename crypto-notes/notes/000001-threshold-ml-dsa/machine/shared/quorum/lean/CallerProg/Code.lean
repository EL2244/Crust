import CallerProg.Naming
import Caller.Stmt
/-! The entries for a quorum. The byte of a refusal selects a line for the log: 16 none, 17 the own committee, 18 the other one, 19 the number,
20 the key, 21 the family, 22 the key file, 23 the clock. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Caller

/-- The naming at place o of the sheet, for the number d; th gets its hash. -/
proc c_text (p : mut pub u64[260]) (hd : mut pub u8[4]) (th : mut pub u8[64]) (pub : pub u8[SHEET]) (o d : pub u64) : u64 {
  let ok : u64 := 0;
  let n : u64 := c_file(pub, o, 32768);
  if n != 0 {
    ok := c_named(p, hd, pub[o + 8 :+ n - 1], d);
    c_sha3(th, pub[o + 8 :+ n - 1], pub[0 :+ 0]);
  }
  return ok;
}
/-- The description at place o, for the number d and the head hd of its naming, whose hash is th; h gets the hash of both. -/
proc c_described (h : mut pub u8[64]) (pub : pub u8[SHEET]) (o d : pub u64) (hd : pub u8[4]) (th : pub u8[64]) : u64 {
  local x : pub u8[128];
  let ok : u64 := 0;
  let n : u64 := hd[2];
  if n <= 128 && c_file(pub, o, DESC) == 13 + EK * n {
    ok := (c_num(pub[o + 8 :+ 8]) == d) & c_same(pub[o + 16 :+ 4], hd) & c_keys(pub[o + 20 :+ EK * n], n) & c_apart(pub[o + 20 :+ EK * n], n);
    c_copy(x[0 :+ 64], th);
    c_sha3(x[64 :+ 64], pub[o + 8 :+ 12 + EK * n], pub[0 :+ 0]);
    c_sha3(h, x, pub[0 :+ 0]);
  }
  return ok;
}
/-- The key ek stands at the own index of the own description, which has n keys. -/
proc c_mine (pub : pub u8[SHEET]) (n : pub u64) (ek : pub u8[EK]) : u64 {
  let ok : u64 := 0;
  if pub[fMe] < n { ok := c_same(pub[oDesc + 20 + EK * pub[fMe] :+ EK], ek); }
  return ok;
}
/-- The operator at the own index, at the start of a; the result is the length. -/
proc c_operator (a : mut pub u8[100]) (pub : pub u8[SHEET]) (p : pub u64[260]) (n : pub u64) : u64 {
  let l : u64 := 0;
  if pub[fMe] < n { l := p[5 + 2 * pub[fMe]]; c_copy(a[0 :+ l], pub[oText + 8 + p[4 + 2 * pub[fMe]] :+ l]); }
  return l;
}
/-- 2 if f is a whole key file with this name, number, index and hash, and then fp is its public part; 1 if only the hash differs. -/
proc c_stored (fp : mut pub u8[FP]) (f : sec u8[]) (pub : pub u8[SHEET]) (name : pub u8[64]) (want : pub u8[]) : u64 {
  local h : pub u8[64];
  let ok : u64 := 0;
  if len(f) == FP + FS + 64 {
    ok := reveal(c_whole(f, FP + FS, pub[0 :+ ML], 1));
    if ok == 1 {
      reveal fp := f[0 :+ FP];
      c_sha3(h, fp[0 :+ FP - 1], pub[0 :+ 0]);
      ok := c_same(fp[0 :+ 64], name) & c_same(fp[FP - 13 :+ 8], pub[fNumber]) & c_fit(fp[FP - 5 :+ 4]) & (fp[FP - 1] == pub[fMe]);
      ok := ok + ok * c_equal(h, want);
    }
  }
  return ok;
}

proc c_naming (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[170];
  local p : pub u64[260];
  local hd : pub u8[4];
  local th : pub u8[64];
  if len(pub) != SHEET { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let ok : u64 := c_text(p, hd, th, pub, oText, c_num(pub[fNumber]));
  if ok == 0 { a[0] := 17; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let l : u64 := c_operator(a[70 :+ 100], pub, p, hd[2]);
  a[0] := 1;
  a[1] := c_same(th, pub[fText]);
  c_copy(a[2 :+ 64], th);
  c_copy(a[66 :+ 4], hd);
  commit(pub, sec); reply(a[0 :+ 70 + l]); stop;
}
proc c_committee (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[293];
  local p : pub u64[260];
  local hd : pub u8[4];
  local th : pub u8[64];
  local h : pub u8[64];
  if len(pub) != SHEET { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let d : u64 := c_num(pub[fNumber]);
  let ok : u64 := c_text(p, hd, th, pub, oText, d);
  if ok == 0 { a[0] := 17; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  ok := c_described(h, pub, oDesc, d, hd, th);
  if ok == 0 { a[0] := 17; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if pub[fThere] != 0 { ok := c_mine(pub, hd[2], pub[fEk]) & c_same(th, pub[fText]); }
  if ok == 0 { a[0] := 17; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let l : u64 := c_operator(a[193 :+ 100], pub, p, hd[2]);
  a[0] := 1;
  c_copy(a[1 :+ 64], h);
  c_sha3(a[65 :+ 64], pub[0 :+ ML], h);
  c_copy(a[129 :+ 64], th);
  commit(pub, sec); reply(a[0 :+ 193 + l]); stop;
}
proc c_share (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[1 + FP];
  if len(pub) != SHEET { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let e : u64 := pub[336];
  let n : u64 := c_num(pub[354 :+ 4]);
  let m : u64 := c_num(pub[358 :+ 4]);
  if len(msg) != n + m { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if (e != 15 || n != 144) && (e != 16 || n < 64 || m != 64) { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let ok : u64 := c_stored(a[1 :+ FP], priv, pub, msg[0 :+ 64], msg[sel(e == 15, 80, n) :+ 64]);
  if ok != 2 { a[0] := 22 - 6 * ok; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  a[0] := 1;
  commit(pub, sec); reply(a); stop;
}
/-- The tests on the other committee of a resharing, beside the own naming that p lays out: 1, or the byte of the refusal. q gets the hash of its
description, h the same with the mark and the hash of the public key, and hd its head. -/
proc c_theirs (q : mut pub u8[64]) (h : mut pub u8[128]) (hd : mut pub u8[4]) (pub : pub u8[SHEET]) (inp : pub u8[]) (ek : pub u8[EK]) (p : pub u64[260]) : u64 {
  local p2 : pub u64[260];
  local th : pub u8[64];
  local x : pub u8[128];
  let other : u64 := c_num(pub[338 :+ 8]);
  let r : u64 := 18;
  let ok : u64 := c_text(p2, hd, th, pub, oText2, other);
  if ok == 1 {
    ok := c_described(q, pub, oDesc2, other, hd, th);
    if ok == 1 {
      r := 16;
      if c_new(pub[oDesc2 + 20 :+ EK * hd[2]], hd[2], ek) == 1 && 68 + inp[67] + PK <= len(inp) {
        c_sha3(h[0 :+ 64], pub[0 :+ ML], q);
        c_sha3(h[64 :+ 64], inp[68 + inp[67] :+ PK], inp[0 :+ 0]);
        c_hex(x, h[64 :+ 64]);
        let k : u64 := c_equal(pub[oText + 8 + p[1] :+ p[2]], x);
        let k2 : u64 := c_equal(pub[oText2 + 8 + p2[1] :+ p2[2]], x);
        let leave : u64 := pub[336] == 3;
        let key : u64 := sel(leave, k2 & (k | (p[2] == 1)), k & (k2 | (p2[2] == 1)));
        let time : u64 := sel(leave, other, c_num(pub[fNumber])) <= c_num(pub[fNow]) / 1000000000;
        r := sel(time, sel(key, sel(c_equal(pub[oText + 8 :+ p[0]], pub[oText2 + 8 :+ p2[0]]), 1, 21), 20), 19);
      }
    }
  }
  return r;
}
/-- The tests of a key run on namings and descriptions: 1, or the byte of the refusal. q gets the hashes of both descriptions, h the same with the mark
and the hash of the public key, and hd both heads. -/
proc c_run (q : mut pub u8[128]) (h : mut pub u8[192]) (hd : mut pub u8[8]) (pub : pub u8[SHEET]) (inp : pub u8[]) (ek : pub u8[EK]) : u64 {
  local p : pub u64[260];
  local th : pub u8[64];
  let d : u64 := c_num(pub[fNumber]);
  let r : u64 := 17;
  let ok : u64 := c_text(p, hd[0 :+ 4], th, pub, oText, d);
  if ok == 1 && c_same(th, pub[fText]) == 1 {
    if pub[336] != 3 {
      ok := c_described(q[0 :+ 64], pub, oDesc, d, hd[0 :+ 4], th);
      if ok == 1 { ok := c_mine(pub, hd[2], ek); }
      c_sha3(h[0 :+ 64], pub[0 :+ ML], q[0 :+ 64]);
    }
    if ok == 1 {
      if pub[336] == 1 { r := sel(d <= c_num(pub[fNow]) / 1000000000, sel(p[2] == 1, 1, 20), 19); }
      else { r := c_theirs(q[64 :+ 64], h[64 :+ 128], hd[4 :+ 4], pub, inp, ek, p); }
    }
  }
  return r;
}
/-- The shape of the store, from the task, both heads and the head c in the key file. -/
proc c_shape (s : mut pub u8[9]) (e : pub u64) (inp : pub u8[]) (hd : pub u8[8]) (c : pub u8[4]) : u64 {
  let ok : u64 := 1;
  if e == 1 { s[1] := 1; s[3] := hd[1] - 192; s[7] := hd[2]; }
  else if e == 2 {
    let w : u64 := 2 * (c[1] - 192 + inp[65]);
    ok := (len(inp) == 68 + inp[67]) & (inp[64] == 32) & (inp[65] != 0) & (inp[66] <= inp[67]) & (w <= inp[67] + 1);
    ok := ok & (c_least(c) <= inp[66]) & (inp[67] <= c[2]);
    if ok == 1 { s[1] := 4; s[3] := c[1] - 192; s[5] := 32; s[6] := inp[65]; s[7] := inp[66]; s[8] := inp[67] - inp[66]; }
  }
  else if e == 3 {
    ok := (c_least(c) <= inp[67]) & (inp[67] <= c[2]);
    s[1] := 3; s[3] := c[1] - 192; s[4] := hd[5] - 192; s[7] := inp[67]; s[8] := hd[6];
  }
  else {
    ok := c_least(hd[4 :+ 4]) <= inp[67];
    s[1] := 3; s[3] := hd[5] - 192; s[4] := hd[1] - 192; s[7] := inp[67]; s[8] := hd[2];
  }
  return ok;
}
/-- The public part of the reply that orders the call, at the start of a; the result is its length. g is the shape. -/
proc c_form (a : mut pub u8[138 + EK + FP + 2 * DESC]) (e : pub u64) (pub : pub u8[SHEET]) (ek : pub u8[EK]) (h : pub u8[128]) (hd : pub u8[8])
    (fp : pub u8[FP]) (g : pub u8[9]) : u64 {
  a[0] := 1;
  c_copy(a[1 :+ 9], g);
  c_copy(a[10 :+ 128], h);
  c_copy(a[138 :+ EK], ek);
  let n : u64 := 138 + EK;
  if e == 2 || e == 3 { c_copy(a[n :+ FP], fp); n := n + FP; } else { a[n] := pub[fMe]; n := n + 1; }
  if e == 1 || e == 4 { let l1 : u64 := 12 + EK * hd[2]; c_copy(a[n :+ l1], pub[oDesc + 8 :+ l1]); n := n + l1; }
  if e == 3 || e == 4 { let l2 : u64 := 12 + EK * hd[6]; c_copy(a[n :+ l2], pub[oDesc2 + 8 :+ l2]); n := n + l2; }
  return n;
}
proc c_start (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[138 + EK + FP + 2 * DESC];
  local b : sec u8[SK + FS];
  local s : pub u8[EK + 65 + ML];
  local q : pub u8[128];
  local h : pub u8[192];
  local hd : pub u8[8];
  local t : pub u8[700];
  local y : pub u8[64];
  local fp : pub u8[FP];
  local g : pub u8[9];
  if len(pub) != SHEET { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let e : u64 := pub[336];
  if e < 1 || 4 < e { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if e != 1 {
    if len(inp) < 68 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
    if 128 < inp[67] || len(inp) < 68 + inp[67] { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  }
  let ok : u64 := c_secret(s, priv, pub[0 :+ ML]);
  if ok == 0 || s[EK] != pub[fMe] || c_same(s[EK + 1 :+ 64], pub[fText]) == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if e != 2 {
    ok := c_run(q, h, hd, pub, inp, s[0 :+ EK]);
    if ok != 1 { a[0] := ok; commit(pub, sec); reply(a[0 :+ 1]); stop; }
    let l : u64 := c_line(t, e, c_num(pub[fNumber]), c_num(pub[338 :+ 8]), inp, h, pub[0 :+ ML]);
    c_sha3(y, t[0 :+ l], t[0 :+ 0]);
    if c_same(y, pub[fYes]) == 0 {
      a[0] := 2;
      c_copy(a[1 :+ 128], q);
      c_copy(a[129 :+ 64], y);
      c_copy(a[193 :+ l], t[0 :+ l]);
      commit(pub, sec); reply(a[0 :+ 193 + l]); stop;
    }
    if e != 3 { if c_bound(pub, oBound, q[0 :+ 64]) == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; } }
    if e != 1 { if c_bound(pub, oBound2, q[64 :+ 64]) == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; } }
  }
  let k : u64 := SK;
  c_copy(b[0 :+ SK], priv[EK :+ SK]);
  if e == 2 || e == 3 {
    ok := c_stored(fp, coins, pub, inp[0 :+ 64], msg);
    if ok != 2 { a[0] := 22 - 6 * ok; commit(pub, sec); reply(a[0 :+ 1]); stop; }
    c_copy(b[SK :+ FS], coins[FP :+ FS]);
    k := SK + FS;
  }
  ok := c_shape(g, e, inp, hd, fp[FP - 5 :+ 4]);
  if ok == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if c_later(pub, oPeriod, c_num(pub[fNow])) == 0 { a[0] := 23; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let n : u64 := c_form(a, e, pub, s[0 :+ EK], h[0 :+ 128], hd, fp, g);
  commit(pub, sec); reply(a[0 :+ n], b[0 :+ k]); stop;
}
/-- The parties of the mask A, in decimal, at the start of a; the result is the length. -/
proc c_members (a : mut pub u8[540]) (A : pub u8[16]) : u64 {
  local s : pub u8[128];
  let n : u64 := 0;
  for i in 0..128 { if (A[i / 8] >> (i % 8)) & 1 == 1 { s[n] := i; n := n + 1; } }
  let l : u64 := 1;
  if n == 0 { a[0] := 45; } else { l := c_list(a, s[0 :+ n]); }
  return l;
}
/-- The further tests on a message that starts as the test of a sharing: 1, or the byte of the refusal. -/
proc c_test (pub : pub u8[SHEET]) (M : pub u8[]) : u64 {
  local p : pub u64[260];
  local hd : pub u8[4];
  local th : pub u8[64];
  local h : pub u8[64];
  local g : pub u8[64];
  let d : u64 := c_num(pub[fNumber]);
  let r : u64 := 16;
  if c_tested(M, d, pub[fName], pub[fText]) == 1 {
    r := 17;
    let ok : u64 := c_text(p, hd, th, pub, oText, d);
    ok := ok & c_same(th, pub[fText]);
    if ok == 1 { ok := c_described(h, pub, oDesc, d, hd, th); }
    if ok == 1 {
      c_sha3(g, pub[0 :+ ML], h);
      ok := c_opens(pub, oReport, 192 + PK) & c_same(pub[oReport + 8 :+ 64], pub[fName]) & c_same(pub[oReport + 72 + PK :+ 64], g);
      r := sel(ok, 1, 16);
    }
  }
  return r;
}
proc c_request (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[669];
  local z : pub u8[2];
  local h : pub u8[64];
  if len(pub) != SHEET { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let e : u64 := pub[336];
  let n : u64 := c_num(pub[354 :+ 4]);
  let m : u64 := c_num(pub[358 :+ 4]);
  if len(msg) != n + m || m < 65 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if (e != 7 || n < 32 || pub[fLive] != 1 || pub[fKind] != 2 || pub[fState] != 4) && (e != 15 || n != 144) { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  c_sha3(h, z, msg[n + 64 :+ m - 64]);
  if c_same(h, msg[n :+ 64]) == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let o : u64 := sel(e == 7, 16, 64);
  let kind : u64 := 4;
  if e == 7 {
    kind := 3;
    if pub[fMe] < 128 { kind := 3 - ((msg[16 + pub[fMe] / 8] >> (pub[fMe] % 8)) & 1); }
  }
  if c_starts(msg[n + 64 :+ m - 64], 49, 15) == 1 {
    let r : u64 := c_test(pub, msg[n + 64 :+ m - 64]);
    if r != 1 { a[0] := r; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  } else if kind == 3 { a[0] := 1; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  a[0] := kind;
  c_sha3(a[1 :+ 64], msg[n + 64 :+ m - 64], z[0 :+ 0]);
  c_sha3(a[65 :+ 64], pub[fPk], z[0 :+ 0]);
  let l : u64 := c_members(a[129 :+ 540], msg[o :+ 16]);
  commit(pub, sec); reply(a[0 :+ 129 + l]); stop;
}
proc c_order (pub : pub u8[SHEET]) (n m : pub u64) : u64 {
  let e : u64 := pub[336];
  let r : u64 := 7;
  if 1 <= e && e <= 4 { r := 1; }
  else if e == 14 { r := 2; }
  else if e == 16 && n == 0 && m == 0 { r := 3; }
  else if e == 15 || e == 16 { r := 4; }
  else if pub[fLive] == 1 && c_same(pub[fTag], pub[338 :+ 16]) == 1 {
    if e == 7 { r := 5; } else if m == 0 && 5 <= e && e <= 11 { r := 6; }
  }
  return r;
}
proc c_frame (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[65];
  local x : sec u8[146 + ML];
  local t : sec u8[64];
  if len(pub) != SHEET || len(priv) != 64 || len(inp) != 64 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let n : u64 := c_num(pub[354 :+ 4]);
  let m : u64 := c_num(pub[358 :+ 4]);
  if 8 <= pub[337] || len(msg) != n + m || 33554432 < n || 16777280 < m { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if c_num(pub[fCount]) == 0 && len(msg) != 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  c_sponge(a[1 :+ 64], pub[fHead], msg, 136, 31);
  c_copy(x[1 :+ ML], pub[0 :+ ML]);
  c_copy(x[1 + ML :+ 73], pub[fWho]);
  c_copy(x[74 + ML :+ 8], pub[fCount]);
  c_copy(x[82 + ML :+ 64], a[1 :+ 64]);
  c_hmac(t, priv, x);
  let ok : u64 := reveal(c_same(t, inp));
  if ok == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  a[0] := c_order(pub, n, m);
  commit(pub, sec); reply(a); stop;
}
proc c_answer (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[129];
  local y : pub u8[128];
  local x : sec u8[138];
  local t : sec u8[64];
  if len(pub) != SHEET || len(priv) != 64 || len(inp) != 69 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  c_copy(y[0 :+ 64], inp[0 :+ 64]);
  c_sponge(y[64 :+ 64], inp[64 :+ 5], msg, 136, 31);
  c_sha3(a[1 :+ 64], pub[fChain], y);
  x[0] := 1;
  c_copy(x[1 :+ 73], pub[fWho]);
  c_copy(x[74 :+ 64], a[1 :+ 64]);
  c_hmac(t, priv, x);
  reveal a[65 :+ 64] := t;
  a[0] := 1;
  commit(pub, sec); reply(a); stop;
}
proc c_nonce (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[33];
  local x : sec u8[81];
  local t : sec u8[64];
  if len(priv) != 64 || len(inp) != 17 || len(coins) != 64 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  c_copy(x[0 :+ 17], inp);
  c_copy(x[17 :+ 64], coins);
  c_hmac(t, priv, x);
  reveal a[1 :+ 32] := t[0 :+ 32];
  a[0] := 1;
  commit(pub, sec); reply(a); stop;
}

/-- The entries, and the program that is printed. -/
def entry : Test → Proc
  | .hash => c_hash | .ending => c_ending | .place => c_place | .valid => c_valid | .young => c_young | .naming => c_naming | .committee => c_committee
  | .share => c_share | .start => c_start | .request => c_request | .frame => c_frame | .answer => c_answer | .nonce => c_nonce
def entries : List Test := [.hash, .ending, .place, .valid, .young, .naming, .committee, .share, .start, .request, .frame, .answer, .nonce]
def shipped : List Proc := entries.map entry
end Threshold.CCode
