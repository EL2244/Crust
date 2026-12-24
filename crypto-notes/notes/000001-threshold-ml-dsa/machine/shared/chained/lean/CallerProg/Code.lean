import CallerProg.Naming
import Caller.Stmt
/-! The entries for chained Moulin. The byte of a refusal is 16, or 23 for the clock. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Caller

/-- The naming at place o of the sheet, for the number d: the length of its fixed lines, or 0; th gets its hash. -/
proc c_text (th : mut pub u8[64]) (pub : pub u8[SHEET]) (o d : pub u64) : u64 {
  let p : u64 := 0;
  let n : u64 := c_file(pub, o, 32768);
  if n != 0 {
    p := c_named(pub[o + 8 :+ n - 1], d);
    c_sha3(th, pub[o + 8 :+ n - 1], pub[0 :+ 0]);
  }
  return p;
}
/-- The description at place o, for the number d and the naming with the hash th; h gets the hash of both. -/
proc c_described (h : mut pub u8[64]) (pub : pub u8[SHEET]) (o d : pub u64) (th : pub u8[64]) : u64 {
  local x : pub u8[128];
  let ok : u64 := 0;
  let n : u64 := pub[o + 18];
  if n <= 128 && c_file(pub, o, DESC) == 12 + EK * n {
    let f : u64 := pub[o + 17];
    ok := (c_num(pub[o + 8 :+ 8]) == d) & (1 <= f) & (2 * f + 1 <= pub[o + 16]) & (pub[o + 16] <= n);
    ok := ok & c_keys(pub[o + 19 :+ EK * n], n) & c_apart(pub[o + 19 :+ EK * n], n);
    c_copy(x[0 :+ 64], th);
    c_sha3(x[64 :+ 64], pub[o + 8 :+ 11 + EK * n], pub[0 :+ 0]);
    c_sha3(h, x, pub[0 :+ 0]);
  }
  return ok;
}
/-- The key ek stands at index me of the own description, which has passed. -/
proc c_mine (pub : pub u8[SHEET]) (me : pub u64) (ek : pub u8[EK]) : u64 {
  let ok : u64 := 0;
  if me < pub[oDesc + 18] { ok := c_same(pub[oDesc + 19 + EK * me :+ EK], ek); }
  return ok;
}
/-- 1 if f is a whole key file with this name, number and index; then fp is its public part. -/
proc c_stored (fp : mut pub u8[FP]) (f : sec u8[]) (pub : pub u8[SHEET]) (name : pub u8[64]) (me : pub u64) : u64 {
  let ok : u64 := 0;
  if len(f) == FP + FS + 64 {
    ok := reveal(c_whole(f, FP + FS, pub[0 :+ ML], 0));
    if ok == 1 {
      reveal fp := f[0 :+ FP];
      ok := c_same(fp[0 :+ 64], name) & c_same(fp[FP - 12 :+ 8], pub[338 :+ 8]) & (fp[FP - 1] == me);
    }
  }
  return ok;
}

proc c_naming (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[66];
  if len(pub) != SHEET { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let p : u64 := c_text(a[2 :+ 64], pub, oText, c_num(pub[fNumber]));
  if p == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  a[0] := 1;
  a[1] := c_same(a[2 :+ 64], pub[fText]);
  commit(pub, sec); reply(a); stop;
}
proc c_committee (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[129];
  local th : pub u8[64];
  local h : pub u8[64];
  if len(pub) != SHEET { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let d : u64 := c_num(pub[fNumber]);
  let ok : u64 := c_text(th, pub, oText, d);
  if ok == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  ok := c_described(h, pub, oDesc, d, th);
  if ok == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if pub[fThere] != 0 { ok := c_mine(pub, pub[fMe], pub[fEk]); }
  if pub[fKnown] != 0 { ok := ok & c_same(th, pub[fText]); }
  if ok == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  a[0] := 1;
  c_copy(a[1 :+ 64], h);
  c_sha3(a[65 :+ 64], pub[0 :+ ML], h);
  commit(pub, sec); reply(a); stop;
}
/-- The own description, under the naming with the hash th, and the other one, whose naming has the p bytes of fixed lines of the own one; q gets the hash. -/
proc c_ours (q : mut pub u8[64]) (pub : pub u8[SHEET]) (th : pub u8[64]) (s : pub u8[EK + 65 + ML]) : u64 {
  let ok : u64 := c_described(q, pub, oDesc, c_num(pub[338 :+ 8]), th);
  if ok == 1 { ok := c_mine(pub, s[EK], s[0 :+ EK]); }
  return ok;
}
proc c_theirs (q : mut pub u8[64]) (pub : pub u8[SHEET]) (ek : pub u8[EK]) (p : pub u64) : u64 {
  local th : pub u8[64];
  let other : u64 := c_num(pub[346 :+ 8]);
  let p2 : u64 := c_text(th, pub, oText2, other);
  let ok : u64 := c_described(q, pub, oDesc2, other, th);
  ok := ok & c_equal(pub[oText + 8 :+ p], pub[oText2 + 8 :+ p2]);
  if ok == 1 { ok := c_new(pub[oDesc2 + 19 :+ EK * pub[oDesc2 + 18]], pub[oDesc2 + 18], ek); }
  return ok;
}
/-- The tests of a key run on namings and descriptions. q gets the hashes of both descriptions, and h the same with the mark and the hash of the public key. -/
proc c_run (q : mut pub u8[128]) (h : mut pub u8[192]) (pub : pub u8[SHEET]) (inp : pub u8[]) (s : pub u8[EK + 65 + ML]) : u64 {
  local th : pub u8[64];
  let e : u64 := pub[336];
  let p : u64 := c_text(th, pub, oText, c_num(pub[338 :+ 8]));
  let ok : u64 := (p != 0) & c_same(th, s[EK + 1 :+ 64]);
  if ok == 1 && e != 3 {
    ok := c_ours(q[0 :+ 64], pub, th, s);
    c_sha3(h[0 :+ 64], pub[0 :+ ML], q[0 :+ 64]);
  }
  if ok == 1 && e != 1 {
    ok := c_theirs(q[64 :+ 64], pub, s[0 :+ EK], p);
    c_sha3(h[64 :+ 64], pub[0 :+ ML], q[64 :+ 64]);
    if 68 + inp[67] + PK <= len(inp) { c_sha3(h[128 :+ 64], inp[68 + inp[67] :+ PK], inp[0 :+ 0]); }
  }
  let o : u64 := sel(e == 3, oDesc2, oDesc);
  let f : u64 := pub[o + 17];
  return ok & (2 * f + 3 <= pub[o + 18]);
}
/-- The shape of the store, from the task, both descriptions, and f and N in the key file. -/
proc c_shape (s : mut pub u8[9]) (e : pub u64) (inp : pub u8[]) (pub : pub u8[SHEET]) (f n : pub u64) : u64 {
  let ok : u64 := 1;
  if e == 1 { s[1] := 1; s[3] := pub[oDesc + 17]; s[7] := pub[oDesc + 18]; }
  else if e == 2 {
    ok := (inp[67] <= n) & (inp[64] == 32) & (2 <= inp[65]) & (inp[66] <= inp[67]) & (2 * (f + inp[65]) <= inp[67] + 1);
    if ok == 1 { s[1] := 4; s[3] := f; s[5] := 32; s[6] := inp[65]; s[7] := inp[66]; s[8] := inp[67] - inp[66]; }
  }
  else if e == 3 { ok := inp[67] <= n; s[1] := 3; s[3] := f; s[4] := pub[oDesc2 + 17]; s[7] := inp[67]; s[8] := pub[oDesc2 + 18]; }
  else { s[1] := 3; s[3] := pub[oDesc2 + 17]; s[4] := pub[oDesc + 17]; s[7] := inp[67]; s[8] := pub[oDesc + 18]; }
  let g : u64 := s[3];
  return ok & (g != 0) & (2 * g + 1 <= s[7]);
}
/-- The public part of the reply that orders the call, at the start of a; the result is its length. g is the shape. -/
proc c_form (a : mut pub u8[745 + EK + FP + 2 * DESC]) (e : pub u64) (pub : pub u8[SHEET]) (inp : pub u8[]) (s : pub u8[EK + 65 + ML]) (h : pub u8[192])
    (fp : pub u8[FP]) (g : pub u8[9]) : u64 {
  a[0] := 1;
  c_copy(a[1 :+ 65], s[EK :+ 65]);
  c_copy(a[66 :+ 9], g);
  c_copy(a[75 :+ 128], h[0 :+ 128]);
  let n : u64 := 0;
  if e == 2 { n := c_list(a[205 :+ 540], inp[68 :+ g[7]]); }
  c_le(a[203 :+ 2], n);
  n := n + 205;
  c_copy(a[n :+ EK], s[0 :+ EK]);
  n := n + EK;
  if e == 2 || e == 3 { c_copy(a[n :+ FP], fp); n := n + FP; } else { a[n] := s[EK]; n := n + 1; }
  if e == 1 || e == 4 { let l1 : u64 := 11 + EK * pub[oDesc + 18]; c_copy(a[n :+ l1], pub[oDesc + 8 :+ l1]); n := n + l1; }
  if e == 3 || e == 4 { let l2 : u64 := 11 + EK * pub[oDesc2 + 18]; c_copy(a[n :+ l2], pub[oDesc2 + 8 :+ l2]); n := n + l2; }
  return n;
}
proc c_start (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[745 + EK + FP + 2 * DESC];
  local b : sec u8[SK + FS];
  local s : pub u8[EK + 65 + ML];
  local q : pub u8[128];
  local h : pub u8[192];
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
  if ok == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if e != 2 {
    ok := c_run(q, h, pub, inp, s);
    if ok == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
    let l : u64 := c_line(t, e, c_num(pub[338 :+ 8]), c_num(pub[346 :+ 8]), inp, h, pub[0 :+ ML]);
    c_sha3(y, t[0 :+ l], t[0 :+ 0]);
    if c_same(y, pub[fYes]) == 0 {
      a[0] := 2;
      c_copy(a[1 :+ 65], s[EK :+ 65]);
      c_copy(a[66 :+ 128], q);
      c_copy(a[194 :+ 64], y);
      c_copy(a[258 :+ l], t[0 :+ l]);
      commit(pub, sec); reply(a[0 :+ 258 + l]); stop;
    }
    if e != 3 { if c_bound(pub, oBound, q[0 :+ 64]) == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; } }
    if e != 1 { if c_bound(pub, oBound2, q[64 :+ 64]) == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; } }
  }
  let k : u64 := SK;
  c_copy(b[0 :+ SK], priv[EK :+ SK]);
  if e == 2 || e == 3 {
    ok := c_stored(fp, coins, pub, inp[0 :+ 64], s[EK]);
    if ok == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
    c_copy(b[SK :+ FS], coins[FP :+ FS]);
    k := SK + FS;
  }
  ok := c_shape(g, e, inp, pub, fp[FP - 3], fp[FP - 2]);
  if ok == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if c_later(pub, oPeriod, c_num(pub[fNow])) == 0 { a[0] := 23; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let n : u64 := c_form(a, e, pub, inp, s, h, fp, g);
  commit(pub, sec); reply(a[0 :+ n], b[0 :+ k]); stop;
}
proc c_request (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[129];
  if len(pub) != SHEET { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if pub[336] != 7 || pub[fLive] != 1 || pub[fKind] != 2 || pub[fState] != 4 || len(msg) == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  if c_starts(msg, 49, 15) == 1 {
    let ok : u64 := c_tested(msg, c_num(pub[fNumber]), pub[fName], pub[fText]) & c_opens(pub, oReport, 192 + PK) & c_same(pub[oReport + 8 :+ 64], pub[fName]);
    if ok == 0 { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  }
  a[0] := 2;
  c_sha3(a[1 :+ 64], msg, msg[0 :+ 0]);
  c_sha3(a[65 :+ 64], pub[fPk], msg[0 :+ 0]);
  commit(pub, sec); reply(a); stop;
}
proc c_frame (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[1];
  if len(pub) != SHEET { a[0] := 16; commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let e : u64 := pub[336];
  a[0] := 7;
  if 1 <= e && e <= 4 { a[0] := 1; }
  else if e == 12 { a[0] := 2; }
  else if pub[fLive] == 1 { if e == 7 { a[0] := 5; } else if 5 <= e && e <= 11 { a[0] := 6; } }
  commit(pub, sec); reply(a); stop;
}

/-- The entries, and the program that is printed. -/
def entry : Test → Proc
  | .hash => c_hash | .ending => c_ending | .place => c_place | .valid => c_valid | .young => c_young | .naming => c_naming | .committee => c_committee
  | .start => c_start | .request => c_request | .frame => c_frame
def entries : List Test := [.hash, .ending, .place, .valid, .young, .naming, .committee, .start, .request, .frame]
def shipped : List Proc := entries.map entry
end Threshold.CCode
