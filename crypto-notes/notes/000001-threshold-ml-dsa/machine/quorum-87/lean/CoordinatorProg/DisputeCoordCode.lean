import MoulinProg.HearCode
/-! The coordinator in one dispute. pub: 0 live | 1 step | 2 f | 3 N | 4 i | 5 j | 6 length of tau (0: a row) | 7 length of the ticket | 8 length of
the claim | 128 digest | 192 key | 256 open calls | 512 report (made, 0, over, 0, names, bench, calls, bytes of witness) | 2048 notes |
8192 passes | 16384 call (13, name, party, kind, claim, ticket or slots). -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The length of tau if inp is a claim of one party on another with its ticket, else 0. -/
proc h_claim (inp : pub u8[]) (name : pub u8[64]) : u64 {
  let m : u64 := 0;
  if 229 <= len(inp) {
    m := j_claim(inp[0 :+ len(inp) - 32 * (inp[131] == 3)], name);
    if inp[65] == inp[66] { m := 0; }
  }
  return m;
}
proc h_open (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  if len(msg) != 8813 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let m : u64 := h_claim(inp, msg[0 :+ 64]);
  if m == 0 && len(inp) != 1 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let i : u8 := inp[sel(m == 0, 0, 65)];
  let j : u8 := inp[sel(m == 0, 0, 66)];
  let n : u8 := msg[8810];
  if msg[8809] < 192 || 128 < n || n <= i || n <= j { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  pub[0] := 1;
  pub[2] := msg[8809] - 192;
  pub[3] := n;
  pub[4] := i;
  pub[5] := j;
  pub[16384] := 13;
  bcopy(pub[16385 :+ 64], msg[0 :+ 64]);
  if m != 0 {
    let c : u64 := 32 * (inp[131] == 3);
    pub[6] := m;
    pub[7] := c;
    j_st8(pub[8 :+ 8], len(inp) - c);
    bcopy(pub[16451 :+ len(inp)], inp);
  }
  commit(pub, sec);
  reply(inp[0 :+ 0]);
  stop;
}
/-- The claim or row a of party l. -/
proc h_made (pub : mut pub u8[]) (a : pub u8[]) (l : pub u64) {
  local h : pub u8[4];
  local dg : pub u8[64];
  let g : u64 := pub[3] - 1;
  let o : u64 := sel(pub[6] == 0, 64 * g, 0);
  if len(a) != o + 32 * g { pub[516 + l] := 1; }
  else {
    h[0] := 71;
    h[3] := 2;
    if pub[6] == 0 { xof cshake dg (h, pub[16385 :+ 64], pub[4 :+ 1], a[0 :+ o]); }
    else { let s : u64 := load64(pub[8 :+ 8]); xof cshake dg (h[0 :+ 3], pub[16451 :+ s]); }
    bcopy(pub[128 :+ 64], dg);
    bcopy(pub[2048 :+ 32 * g], a[o :+ 32 * g]);
    pub[512] := 1;
  }
}
/-- The answer a of party l to witness. -/
proc h_said (pub : mut pub u8[]) (a : pub u8[]) (l : pub u64) {
  let c : u64 := 32 * ((pub[6] != 0) & (pub[5] != l));
  if len(a) == 1 && a[0] == 0 { pub[900 + l] := 1; }
  else if len(a) == 1 + c && a[0] == 1 { pub[900 + l] := 2; bcopy(pub[8192 + 32 * l :+ c], a[1 :+ c]); }
  else { pub[516 + l] := 1; }
}
/-- 1 if the key meets the fingerprint and the value in the claim s, whose last m bytes are tau. The value is formed twice. -/
proc h_true (key : sec u8[64]) (s : pub u8[]) (m : pub u64) : u64 {
  local v : sec u8[192];
  local u : sec u8[192];
  j_value(v, key, s);
  j_value(u, key, s);
  return j_printed(key, s) & same(v[0 :+ m], s[len(s) - m :+ m]) & same(u, v);
}
proc h_take (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  let l : u64 := msg[0] & 127;
  if pub[0] == 0 || pub[256 + l] == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  pub[256 + l] := 0;
  if len(inp) == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if pub[1] == 1 { h_made(pub, inp, l); commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if pub[1] == 2 { h_said(pub, inp, l); commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if len(inp) != 64 { pub[516 + l] := 1; commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let s : u64 := load64(pub[8 :+ 8]);
  let x : u64 := h_true(inp[0 :+ 64], pub[16451 :+ s], pub[6]);
  let y : u64 := reveal(x);
  if y == 1 { pub[516 + pub[4]] := 1; bcopy(pub[192 :+ 64], inp); }
  commit(pub, sec);
  reply(inp[0 :+ 0]);
  stop;
}
/-- The number of bytes v in a. -/
proc h_count (a : pub u8[]) (v : pub u64) : u64 {
  let c : u64 := 0;
  for l in 0..len(a) { c := c + (a[l] == v); }
  return c;
}
/-- Step s, with calls at the parties from a to b - 1 but x. -/
proc h_ask (pub : mut pub u8[]) (s a b x : pub u64) {
  pub[1] := s;
  pub[514] := s == 4;
  for l in 0..128 {
    let y : u8 := (a <= l) & (l < b) & (l != x);
    pub[256 + l] := y;
    pub[772 + l] := y;
  }
}
proc h_step (pub : mut pub u8[]) {
  let s : u64 := pub[1];
  let n : u64 := pub[3];
  let i : u64 := pub[4];
  let j : u64 := pub[5];
  let no : u64 := h_count(pub[900 :+ n], 1);
  let yes : u64 := h_count(pub[900 :+ n], 2);
  if s == 0 { h_ask(pub, 1, i, i + 1, 128); }
  else if s == 1 && pub[512] == 1 { h_ask(pub, 2, 0, n, i); }
  else if s == 2 && no <= pub[2] && pub[6] != 0 && pub[256 + j] == 0 { h_ask(pub, 3, j, j + 1, 128); }
  else {
    if s == 2 && pub[2] < no { pub[516 + i] := 1; }
    else if s != 1 && pub[6] != 0 && pub[516 + i] == 0 && pub[516 + j] == 0 {
      let f : u64 := pub[2];
      pub[644 + i] := (pub[900 + j] != 2) & (yes < 2 * f);
      pub[644 + j] := 1;
    }
    h_ask(pub, 4, 0, 0, 128);
  }
}
proc h_next (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local r : pub u8[3];
  if pub[0] == 0 { r[2] := 1; commit(pub, sec); reply(r); stop; }
  let c : u64 := h_count(pub[256 :+ pub[3]], 1);
  if pub[1] != 4 && (c == 0 || inp[0] == 1) { h_step(pub); }
  commit(pub, sec);
  reply(pub[512 :+ 516]);
  stop;
}
proc h_call (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local t : pub u8[4096];
  let l : u64 := inp[0] & 127;
  if pub[0] == 0 || pub[772 + l] == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  pub[772 + l] := 0;
  pub[16449] := l;
  let s : u64 := load64(pub[8 :+ 8]);
  if pub[1] == 1 { pub[16450] := pub[6] != 0; commit(pub, sec); reply(pub[16384 :+ 67 + s + pub[7]]); stop; }
  let i : u64 := pub[4];
  let o : u64 := 2048 + 32 * (l - (i < l));
  if pub[1] == 2 {
    bcopy(t[0 :+ 66], pub[16384 :+ 66]);
    t[66] := 2;
    t[67] := i;
    t[68] := sel(pub[6] == 0, l, pub[5]);
    bcopy(t[69 :+ 64], pub[128 :+ 64]);
    bcopy(t[133 :+ 32], pub[o :+ 32]);
    commit(pub, sec); reply(t[0 :+ 165]); stop;
  }
  let c : u64 := 32 * pub[3];
  bcopy(t, pub[8192 :+ 4096]);
  bcopy(t[32 * i :+ 32], pub[o :+ 32]);
  pub[16450] := 3;
  bcopy(pub[16451 + s :+ c], t[0 :+ c]);
  commit(pub, sec);
  reply(pub[16384 :+ 67 + s + c]);
  stop;
}
end Threshold.JCode
