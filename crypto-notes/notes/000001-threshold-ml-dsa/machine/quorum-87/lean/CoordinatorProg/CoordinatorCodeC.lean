import CoordinatorProg.CoordinatorCodeB
/-! The coordinator of a phase: Assemble and the wave. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The first of the 32 offsets in ks whose challenge is d, or 0. -/
proc r_offset (ks : pub u8[64]) (d : pub u8[256]) (e : pub u16[12288]) (w : pub u16[2048]) (mu : pub u8[64]) : u64 {
  local u : pub u32[2048];
  local p : pub u8[1024];
  local ct : pub u8[64];
  local c : pub u32[256];
  local x : pub u8[256];
  let got : u64 := 0;
  let r : u64 := 0;
  for t in 0..32 {
    if got == 0 {
      let k : u64 := j_code(ks, t);
      j_high(u, e, w, k);
      pack(p, u, 4);
      xof shake256 ct (mu, p);
      ball(c, ct);
      Code.narrow(x, c);
      if same(x, d) == 1 { got := 1; r := k; }
    }
  }
  return r;
}
/-- Assemble for challenge g on the value v at 0 of the shares; 1 if a signature stands. -/
proc r_asm (sig : mut pub u8[4627]) (v : mut pub u64[1792]) (pub : pub u8[]) (cb : pub u8[51600]) (pc : pub u8[1536]) (ks : pub u8[192])
    (g : pub u64) : u64 {
  local A : pub u32[14336];
  local e : pub u16[12288];
  local w : pub u16[2048];
  local y : pub u8[64];
  local a : pub u64[1792];
  local z : pub u32[1792];
  local u : pub u32[2048];
  local p : pub u8[1024];
  local ct : pub u8[64];
  local c : pub u32[256];
  let j : u64 := g >> 1;
  expandA(A, pub[8192 :+ 32]);
  offsets(e, A);
  r_spot(y, w, A, pub, cb, j);
  let k : u64 := r_offset(ks[64 * j :+ 64], pc[256 * g :+ 256], e, w, pub[256 :+ 64]);
  j_unpack(a, pub[40960 + 5376 * j :+ 5376], q);
  j_vadd(v, a, q);
  for n in 0..512 { v[512 + n] := j_add(v[512 + n], (y[n >> 3] >> (n & 7)) & 1, q); }
  j_narrow(z, v);
  j_high(u, e, w, k);
  pack(p, u, 4);
  xof shake256 ct (pub[256 :+ 64], p);
  ballt(c, ct);
  let ok : u64 := assemble(sig, z, A, pub[8192 :+ 2592], ct, c, u, k);
  return ok;
}
/-- The first lim contents of encrypted responses as rows. The result is their number. -/
proc r_zrows (a : mut pub u64[229376]) (x : mut pub u64[128]) (sec : pub u8[]) (hd : pub u8[512]) (lim : pub u64) : u64 {
  let c : u64 := 0;
  for u in 0..hd[4] {
    if sec[262144 * u + 5] == 0 && sec[262144 * u + 12] == 1 && c < lim {
      j_ld(a[1792 * c :+ 1792], sec[262144 * u + 131584 :+ 14336]);
      x[c] := hd[384 + u] + 1;
      c := c + 1;
    }
  }
  return c;
}
/-- Those with a content whose point is not in x are named. -/
proc r_zname (sec : mut pub u8[]) (hd : pub u8[512]) (x : pub u64[]) {
  for u in 0..hd[4] {
    let b : u64 := r_in(x, hd[384 + u] + 1);
    if sec[262144 * u + 12] == 1 && b == 0 { sec[262144 * u + 5] := 1; }
  }
}
proc r_gather (sec : mut pub u8[]) (sig : mut pub u8[4627]) (st : mut pub u8[16]) (pub : pub u8[]) (cb : pub u8[51600]) (pc : pub u8[1536])
    (ks : pub u8[192]) {
  local a : pub u64[229376];
  local x : pub u64[128];
  local v : pub u64[1792];
  let f : u64 := pub[2];
  let c : u64 := r_zrows(a, x, sec, pub[0 :+ 512], 128);
  let r : u64 := r_sift(a[0 :+ c * 1792], x[0 :+ c], f, 2 * f + 1, 1792, q);
  if r != 0 {
    r_zname(sec, pub[0 :+ 512], x[0 :+ r]);
    r_at(v, a[0 :+ c * 1792], x[0 :+ c], f, 0, q);
    st[5] := r_asm(sig, v, pub, cb, pc, ks, st[0]);
    st[1] := 1;
  } else {
    c := r_zrows(a, x, sec, pub[0 :+ 512], f + 1);
    r := r_sift(a[0 :+ c * 1792], x[0 :+ c], f, 0, 1792, q);
    if r != 0 {
      r_at(v, a[0 :+ c * 1792], x[0 :+ c], f, 0, q);
      st[5] := r_asm(sig, v, pub, cb, pc, ks, st[0]);
      st[1] := st[5];
      st[3] := 1;
    }
  }
}
proc r_think (sec : mut pub u8[]) (st : mut pub u8[16]) (cb : mut pub u8[51600]) (pc : mut pub u8[1536]) (ks : mut pub u8[192])
    (sig : mut pub u8[4627]) (pub : pub u8[]) {
  let old : u64 := st[8];
  for i in 0..128 { if i < pub[4] { r_peel(sec, pub[0 :+ 512], i); } }
  r_list(sec, cb, st, pub[0 :+ 512], 0);
  if old == 1 {
    if st[6] == 0 { r_pick(pc, ks, st, pub, cb); }
    r_list(sec, cb, st, pub[0 :+ 512], 1);
    for j in 0..3 { r_level(sec, cb, st, pub[0 :+ 512], j); }
    if st[0] < 6 && st[1] == 0 && st[2] == 0 { r_gather(sec, sig, st, pub, cb, pc, ks); }
  }
}

/-- On the first 32 bytes h of a position. -/
proc r_stage (h : pub u8[32]) : u64 {
  let k : u64 := 5;
  if h[10] == 0 { k := 2; } else if h[17] == 0 { k := 3; } else if h[18] == 0 { k := 4; }
  return k;
}
proc r_keyed (h : pub u8[32]) (st : pub u8[16]) : u64 { return (st[0] < 6) & (h[11] == (st[0] >> 1) + 1); }
proc r_waits (h : pub u8[32]) (st : pub u8[16]) : u64 { return (h[0] != 0) & (h[5] == 0) & ((st[1] & h[7]) == 0); }
/-- m marks the peers whose tags or terms the next call for i would hold. The result is their number. -/
proc r_offer (m : mut pub u8[128]) (sec : pub u8[]) (hd : pub u8[512]) (i : pub u64) : u64 {
  let k : u64 := r_stage(sec[262144 * i :+ 32]);
  let j : u64 := sec[262144 * i + 11];
  let c : u64 := 0;
  for u in 0..hd[4] {
    let b : u64 := 0;
    if k == 2 { b := sec[262144 * u + 9]; }
    else if k != 5 { b := r_has(sec, k - 3, u); }
    else if j < 3 { b := r_gives(sec, i, j, u) & (sec[262144 * i + 1024 + 128 * j + u] == 0); }
    if u == i { b := 0; }
    m[u] := b;
    c := c + b;
  }
  return c;
}
/-- 1 if a call is due for i, which c peers marked in m would serve. -/
proc r_due (m : pub u8[128]) (sec : pub u8[]) (st : pub u8[16]) (hd : pub u8[512]) (i c : pub u64) : u64 {
  local x : pub u8[128];
  let y : u64 := 262144 * i;
  let k : u64 := r_stage(sec[y :+ 32]);
  let j : u64 := sec[y + 11];
  let d : u64 := 2 * hd[2];
  let ok : u64 := (sec[y] == 0) & (sec[y + 5] == 0) & (sec[y + 6] == 0) & (sec[y + 7] == 0) & (r_keyed(sec[y :+ 32], st) == 0);
  if k == 5 {
    if j < 3 {
      let n : u64 := r_points(x, sec, hd, i, j, 1);
      ok := ok & st[10 + j] & (0 < c) & (d < n);
    } else { ok := 0; }
  } else {
    let fresh : u64 := sec[y + 2] != k;
    for u in 0..hd[4] { fresh := fresh | (m[u] & (sec[y + 128 + u] ^ 1)); }
    if k == 2 { ok := ok & fresh & r_wide(hd, m, i); } else { ok := ok & fresh & st[5 + k] & (d <= c); }
  }
  return ok;
}
proc r_ring (sec : mut pub u8[]) (st : pub u8[16]) (hd : pub u8[512]) {
  local due : pub u8[128];
  local m : pub u8[16384];
  for i in 0..hd[4] {
    let c : u64 := r_offer(m[128 * i :+ 128], sec, hd, i);
    due[i] := r_due(m[128 * i :+ 128], sec, st, hd, i, c);
  }
  for i in 0..hd[4] {
    if due[i] == 1 {
      let y : u64 := 262144 * i;
      let k : u64 := r_stage(sec[y :+ 32]);
      sec[y] := k;
      sec[y + 1] := k;
      sec[y + 2] := k;
      sec[y + 4] := sec[y + 11];
      bcopy(sec[y + 128 :+ 128], m[128 * i :+ 128]);
    }
  }
}
/-- One position at release (a = 0), at a deadline (1) and at the end (2). -/
proc r_mark (h : mut pub u8[32]) (st : pub u8[16]) (a : pub u64) {
  let b : u64 := r_keyed(h, st);
  let c : u64 := r_waits(h, st);
  if a == 0 {
    if b == 1 && h[5] == 0 && h[6] == 0 && h[7] == 0 && h[0] == 0 {
      if st[1] == 1 { h[1] := 7; h[7] := 1; h[8] := 1; }
      else if h[12] == 0 { h[0] := 6; h[1] := 6; h[7] := 1; h[8] := 1; }
    }
  }
  else if a == 1 { h[6] := h[6] | c; }
  else if h[7] == 0 && h[5] == 0 { h[1] := 8 - b; h[7] := 1; h[8] := b; }
}
proc r_each (sec : mut pub u8[]) (st : pub u8[16]) (w a : pub u64) { for i in 0..w { r_mark(sec[262144 * i :+ 32], st, a); } }
/-- The number of positions with a call to send (a = 0), with a key (1), and for which the coordinator waits (2). -/
proc r_count (sec : pub u8[]) (st : pub u8[16]) (w a : pub u64) : u64 {
  let c : u64 := 0;
  for i in 0..w {
    let y : u64 := 262144 * i;
    if a == 0 { c := c + ((2 <= sec[y + 1]) & (sec[y + 1] <= 6)); }
    else if a == 1 { c := c + (r_keyed(sec[y :+ 32], st) & (sec[y + 5] == 0)); }
    else { c := c + r_waits(sec[y :+ 32], st); }
  }
  return c;
}
/-- 1 if an item returns after challenge g. -/
proc r_back (hd : pub u8[512]) (g : pub u64) : u64 {
  let r : u64 := 0;
  for k in 0..hd[5] {
    let c : u64 := j_code(hd[8 :+ 8], k);
    if g >> 1 < k && c < 992 { r := 1; }
  }
  return r;
}
/-- The calls that are due, and the keys; 1 if the phase goes on. -/
proc r_calls (sec : mut pub u8[]) (st : pub u8[16]) (hd : pub u8[512]) (late : pub u64) : u64 {
  let w : u64 := hd[4];
  r_ring(sec, st, hd);
  let keys : u64 := r_count(sec, st, w, 1);
  let calls : u64 := r_count(sec, st, w, 0);
  if st[1] == 1 || st[3] == 1 || 2 * hd[2] < keys || calls == 0 { r_each(sec, st, w, 0); }
  calls := r_count(sec, st, w, 0);
  let pend : u64 := r_count(sec, st, w, 2);
  return (calls != 0) | ((late != 1) & (pend != 0));
}
proc r_wave (sec : mut pub u8[]) (st : mut pub u8[16]) (hd : pub u8[512]) (late : pub u64) {
  let b : u64 := r_back(hd, st[0]);
  let stay : u64 := 0;
  if st[2] == 0 && (st[1] == 0 || b == 1) {
    if late == 1 { r_each(sec, st, hd[4], 1); st[7] := st[7] + (st[7] < 9); }
    if st[7] < 9 { stay := r_calls(sec, st, hd, late); }
  }
  if stay == 0 { r_each(sec, st, hd[4], 2); st[4] := 1; }
}
proc r_report (out : mut pub u8[5143]) (sec : pub u8[]) (st : pub u8[16]) (sig : pub u8[4627]) (w : pub u64) {
  out[0] := st[0];
  out[1] := st[1];
  out[2] := st[4];
  out[3] := st[2];
  for i in 0..w {
    out[4 + i] := sec[262144 * i + 5];
    out[132 + i] := sec[262144 * i + 6];
    out[260 + i] := sec[262144 * i + 1];
    out[388 + i] := sec[262144 * i + 8];
  }
  bcopy(out[516 :+ 4627], sig);
}
proc r_next (pub sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local st : pub u8[16];
  local cb : pub u8[51600];
  local pc : pub u8[1536];
  local ks : pub u8[192];
  local sig : pub u8[4627];
  local out : pub u8[5143];
  if pub[0] != 1 { out[2] := 1; commit(pub, sec); reply(out[0 :+ 3]); stop; }
  if pub[516] == 0 {
    bcopy(st, pub[512 :+ 16]);
    bcopy(cb, pub[65536 :+ 51600]);
    bcopy(pc, pub[1024 :+ 1536]);
    bcopy(ks, pub[2560 :+ 192]);
    bcopy(sig, pub[3072 :+ 4627]);
    r_think(sec, st, cb, pc, ks, sig, pub);
    r_wave(sec, st, pub[0 :+ 512], inp[0]);
    bcopy(pub[512 :+ 16], st);
    bcopy(pub[65536 :+ 51600], cb);
    bcopy(pub[1024 :+ 1536], pc);
    bcopy(pub[2560 :+ 192], ks);
    bcopy(pub[3072 :+ 4627], sig);
  }
  r_report(out, sec, pub[512 :+ 16], pub[3072 :+ 4627], pub[4]);
  let l : u64 := 516 + 4627 * pub[517];
  commit(pub, sec);
  reply(out[0 :+ l]);
  stop;
}
end Threshold.JCode
