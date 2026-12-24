import MoulinProg.ORowCode
import MoulinProg.SStartCode
/-! The entry hear. A claim: 5 | 1 name | 65 i | 66 j | 67 fp | 131 type | 132 a hash | 196 the rest, with tau at the end. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- 1 if s is the name of an echo other than 14, a vector and 32 bytes. -/
proc j_echoed (s : pub u8[]) : u64 {
  let ok : u64 := 0;
  if 41 <= len(s) {
    let l : u64 := 1;
    if s[0] == 16 { l := 2 + 256 * s[1]; }
    if s[0] <= 16 && s[0] != 14 && l <= 1538 && l + 40 <= len(s) {
      let a : u64 := load32(s[l :+ 4]);
      let b : u64 := load32(s[l + 4 :+ 4]);
      if a <= 32768 && b <= 32768 && len(s) == l + 40 + j_lenp(a) + 3 * b {
        ok := j_okv(s, l + 8, a, b, 0, P);
        for k in 1..l { ok := ok & ((k == 1) | (s[k] <= 1) | (s[k] == 255)); }
      }
    }
  }
  return ok;
}
/-- The length of tau if s is a claim on this name, else 0. -/
proc j_claim (s : pub u8[]) (name : pub u8[64]) : u64 {
  let n : u64 := 0;
  if 197 <= len(s) {
    if s[131] == 0 { n := 64 * ((len(s) == 261) & (s[196] <= 2)); }
    else if s[131] == 1 { n := 32 * j_echoed(s[196 :+ len(s) - 196]); }
    else if s[131] == 2 { n := 192 * (len(s) == 388); }
    else if s[131] == 3 && len(s) == 248 { n := 45 * ((s[196] < 24) & (s[197] < 3) & j_okp(s[198 :+ 5], 1, 0, P) & j_okp(s[203 :+ 45], 10, 0, P)); }
    n := n * ((s[0] == 5) & same(s[1 :+ 64], name));
  }
  return n;
}
/-- The hash of the key of the run rid between a and b. -/
proc j_runhash (v : mut sec u8[192]) (key : sec u8[64]) (rid : pub u8[64]) (a b : pub u64) {
  local h : pub u8[5];
  local y : sec u8[64];
  h[0] := 73;
  h[3] := sel(a < b, a, b);
  h[4] := sel(a < b, b, a);
  xof cshake y (h[0 :+ 3], key, rid, h[3 :+ 2]);
  h[0] := 77;
  xof cshake v (h[0 :+ 3], y, rid, h[3 :+ 2]);
}
/-- The value that the claim s names. -/
proc j_value (v : mut sec u8[192]) (key : sec u8[64]) (s : pub u8[]) {
  local h : pub u8[5];
  local t : sec u8[64];
  local r : sec u64[10];
  local x : pub u64[1];
  h[3] := s[66];
  h[4] := s[65];
  if s[131] == 0 {
    h[0] := 83;
    j_vtag(t, key, s[132 :+ 64], s[66], s[65], s[196]);
    xof cshake v[0 :+ 64] (h[0 :+ 3], t, s[132 :+ 64], h[3 :+ 2]);
  } else if s[131] == 1 {
    h[0] := 74;
    xof cshake v[0 :+ 32] (h[0 :+ 3], key, s[132 :+ 64], h[3 :+ 2], s[196 :+ len(s) - 228]);
  } else if s[131] == 2 { j_runhash(v, key, s[132 :+ 64], s[65], s[66]); }
  else {
    j_unpack(x, s[198 :+ 5], P);
    j_term(r, key, s[132 :+ 64], x[0], s[65], s[66], s[196], s[197]);
    j_pack(v[0 :+ 45], r, P);
  }
}
/-- 1 if the fingerprint in s is that of the key; 1 if s needs no ticket or tk is its ticket. -/
proc j_printed (key : sec u8[64]) (s : pub u8[]) : u64 {
  local v : sec u8[192];
  j_runhash(v, key, s[1 :+ 64], s[65], s[66]);
  return same(v[0 :+ 64], s[67 :+ 64]);
}
proc j_ticketed (key : sec u8[64]) (s tk : pub u8[]) : u64 {
  local y : pub u64[11];
  local t : sec u8[32];
  if s[131] == 3 {
    j_unpack(y[0 :+ 1], s[198 :+ 5], P);
    j_unpack(y[1 :+ 10], s[203 :+ 45], P);
    j_ticket(t, key, s[132 :+ 64], y, s[65], s[66], s[196], s[197]);
  }
  return same(t[0 :+ len(tk)], tk);
}
/-- The context of notes on the digest dg, and on the claim s. -/
proc j_cx (cx : mut pub u8[64]) (msg : pub u8[6637]) (dg : pub u8[64]) {
  local h : pub u8[4];
  h[0] := 71;
  h[3] := 1;
  xof cshake cx (h, msg[6624 :+ 8], msg[0 :+ 64], dg);
}
proc j_cxof (cx : mut pub u8[64]) (msg : pub u8[6637]) (s : pub u8[]) {
  local h : pub u8[3];
  local dg : pub u8[64];
  h[0] := 71;
  xof cshake dg (h, s);
  j_cx(cx, msg, dg);
}
proc j_note (t : mut sec u8[32]) (key : sec u8[64]) (cx : pub u8[64]) (a b who : pub u64) {
  local h : pub u8[6];
  h[0] := 14;
  h[1] := who;
  j_tag(t, key, cx, h[0 :+ 1], h[1 :+ 5], a, b, 1, 0);
}
/-- The notes of me on itself for the other n - 1 parties turn public if ok is 1. -/
proc j_notes (out : mut pub u8[]) (ks : sec u8[8192]) (cx : pub u8[64]) (ok : sec u64) (n me : pub u64) {
  local z : sec u8[4064];
  let c : u64 := 0;
  for l in 0..128 { if l < n && l != me { j_note(z[32 * c :+ 32], ks[64 * l :+ 64], cx, me, l, me); c := c + 1; } }
  for k in 0..4064 { z[k] := sel(ok, z[k], 0); }
  reveal out[0 :+ 32 * c] := z[0 :+ 32 * c];
}
/-- 1 if the slot of i holds a note on i, or more than f others do. -/
proc j_vouched (ks : sec u8[8192]) (cx : pub u8[64]) (x : pub u8[]) (n f me i : pub u64) : u64 {
  local t : sec u8[32];
  let c : u64 := 0;
  for l in 0..128 {
    if l < n && l != me {
      j_note(t, ks[64 * l :+ 64], cx, l, me, i);
      c := c + (same(t, x[32 * l :+ 32]) << sel(l == i, 7, 0));
    }
  }
  return f < c;
}
/-- This and the next four procedures are the five kinds of call. Each result is the length of the reply in out. -/
proc j_rowed (out : mut pub u8[12192]) (ks : sec u8[8192]) (msg : pub u8[6637]) (n me : pub u64) : u64 {
  local z : sec u8[8128];
  local v : sec u8[192];
  local h : pub u8[4];
  local dg : pub u8[64];
  local cx : pub u8[64];
  let c : u64 := 0;
  for l in 0..128 { if l < n && l != me { j_runhash(v, ks[64 * l :+ 64], msg[0 :+ 64], me, l); bcopy(z[64 * c :+ 64], v[0 :+ 64]); c := c + 1; } }
  reveal out[0 :+ 64 * c] := z[0 :+ 64 * c];
  h[0] := 71;
  h[3] := 2;
  xof cshake dg (h, msg[0 :+ 64], msg[6636 :+ 1], out[0 :+ 64 * c]);
  j_cx(cx, msg, dg);
  j_notes(out[64 * c :+ 32 * c], ks, cx, 1, n, me);
  return 96 * c;
}
proc j_accuse (out : mut pub u8[12192]) (ks : sec u8[8192]) (msg : pub u8[6637]) (s tk : pub u8[]) (n me : pub u64) : u64 {
  local v : sec u8[192];
  local u : sec u8[192];
  local cx : pub u8[64];
  let l : u64 := 0;
  let m : u64 := j_claim(s, msg[0 :+ 64]);
  if m != 0 {
    let j : u64 := s[66];
    if s[65] == me && j < n && j != me {
      let a : u64 := j_ticketed(ks[64 * j :+ 64], s, tk);
      j_value(v, ks[64 * j :+ 64], s);
      j_value(u, ks[64 * j :+ 64], s);
      let b : u64 := j_printed(ks[64 * j :+ 64], s);
      let y : u64 := reveal(a & (same(v[0 :+ m], s[len(s) - m :+ m]) ^ 1) & same(u, v) & b);
      if y == 1 {
        let c : u64 := j_ticketed(ks[64 * j :+ 64], s, tk);
        let d : u64 := j_printed(ks[64 * j :+ 64], s);
        j_cxof(cx, msg, s);
        l := 32 * (n - 1);
        j_notes(out[0 :+ l], ks, cx, c & d & (same(u[0 :+ m], s[len(s) - m :+ m]) ^ 1), n, me);
      }
    }
  }
  return l;
}
proc j_witness (out : mut pub u8[12192]) (ks : sec u8[8192]) (msg : pub u8[6637]) (r : pub u8[98]) (n me : pub u64) : u64 {
  local t : sec u8[32];
  local cx : pub u8[64];
  let l : u64 := 0;
  let i : u64 := r[0];
  let j : u64 := r[1];
  if i < n && j < n && i != me && i != j {
    j_cx(cx, msg, r[2 :+ 64]);
    j_note(t, ks[64 * i :+ 64], cx, i, me, i);
    let y : u64 := reveal(same(t, r[66 :+ 32]));
    out[0] := y;
    l := 1;
    if y == 1 && j != me {
      j_note(t, ks[64 * i :+ 64], cx, i, me, i);
      let c : u64 := same(t, r[66 :+ 32]);
      j_note(t, ks[64 * j :+ 64], cx, me, j, i);
      for k in 0..32 { t[k] := sel(c, t[k], 0); }
      reveal out[1 :+ 32] := t[0 :+ 32];
      l := 33;
    }
  }
  return l;
}
proc j_show (out : mut pub u8[12192]) (ks : sec u8[8192]) (msg : pub u8[6637]) (s x : pub u8[]) (n f me : pub u64) : u64 {
  local v : sec u8[192];
  local cx : pub u8[64];
  let l : u64 := 0;
  let m : u64 := j_claim(s, msg[0 :+ 64]);
  if m != 0 {
    let i : u64 := s[65];
    if s[66] == me && i < n && i != me {
      j_cxof(cx, msg, s);
      let a : u64 := j_vouched(ks, cx, x, n, f, me, i);
      let b : u64 := j_printed(ks[64 * i :+ 64], s);
      j_value(v, ks[64 * i :+ 64], s);
      let y : u64 := reveal(a & b & same(v[0 :+ m], s[len(s) - m :+ m]));
      if y == 1 {
        let c : u64 := j_vouched(ks, cx, x, n, f, me, i);
        let d : u64 := j_printed(ks[64 * i :+ 64], s);
        j_value(v, ks[64 * i :+ 64], s);
        c := c & d & same(v[0 :+ m], s[len(s) - m :+ m]);
        for k in 0..64 { v[k] := sel(c, ks[64 * i + k], 0); }
        reveal out[0 :+ 64] := v[0 :+ 64];
        l := 64;
      }
    }
  }
  return l;
}
proc j_held (out : mut pub u8[12192]) (ks : sec u8[8192]) (msg : pub u8[6637]) (r : pub u8[]) (n f me : pub u64) : u64 {
  local cx : pub u8[64];
  let l : u64 := 0;
  if r[0] < n && r[0] != me {
    j_cx(cx, msg, r[1 :+ 64]);
    let a : u64 := j_vouched(ks, cx, r[65 :+ 32 * n], n, f, me, r[0]);
    let y : u64 := reveal(a);
    out[0] := y;
    l := 1;
  }
  return l;
}
proc j_hear (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local out : pub u8[12192];
  if len(msg) != 6637 || len(priv) != 25280 || len(inp) < 66 { commit(pub, sec); reply(out[0 :+ 0]); stop; }
  let n : u64 := msg[6634];
  let me : u64 := msg[6636];
  if j_comok(msg, 6624) & (me < n) & (inp[64] == me) & same(inp[0 :+ 64], msg[0 :+ 64]) == 0 { commit(pub, sec); reply(out[0 :+ 0]); stop; }
  let f : u64 := msg[6633] & 63;
  let m : u64 := len(inp) - 66;
  let l : u64 := 0;
  if inp[65] == 0 && m == 0 { l := j_rowed(out, priv[17088 :+ 8192], msg[0 :+ 6637], n, me); }
  else if inp[65] == 1 && 197 <= m {
    let c : u64 := 32 * (inp[197] == 3);
    l := j_accuse(out, priv[17088 :+ 8192], msg[0 :+ 6637], inp[66 :+ m - c], inp[len(inp) - c :+ c], n, me);
  }
  else if inp[65] == 2 && m == 98 { l := j_witness(out, priv[17088 :+ 8192], msg[0 :+ 6637], inp[66 :+ 98], n, me); }
  else if inp[65] == 3 && 32 * n <= m { l := j_show(out, priv[17088 :+ 8192], msg[0 :+ 6637], inp[66 :+ m - 32 * n], inp[len(inp) - 32 * n :+ 32 * n], n, f, me); }
  else if inp[65] == 4 && m == 65 + 32 * n { l := j_held(out, priv[17088 :+ 8192], msg[0 :+ 6637], inp[66 :+ m], n, f, me); }
  commit(pub, sec);
  reply(out[0 :+ l]);
  stop;
}
end Threshold.JCode
