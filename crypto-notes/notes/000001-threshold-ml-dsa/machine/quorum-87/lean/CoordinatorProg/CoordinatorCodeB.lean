import CoordinatorProg.CoordinatorCodeA
/-! The coordinator of a phase: what follows from the answers. List k stands at 10320 k in cb: its values at 0, then at the holders. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc r_peel (sec : mut pub u8[]) (hd : pub u8[512]) (i : pub u64) {
  local x : pub u8[64];
  if sec[262144 * i + 9] == 1 && sec[262144 * i + 10] == 0 && sec[262144 * i + 5] == 0 {
    let all : u64 := r_sumu(x, sec, hd, i);
    if all == 1 { let r : u64 := r_unlock(sec[262144 * i :+ 262144], hd, x, i); }
  }
}
proc r_has (sec : pub u8[]) (k u : pub u64) : u64 { return (sec[262144 * u + 5] == 0) & (sec[262144 * u + 16 + k] == 1); }
/-- List k is decoded into c; 1 if this succeeds. -/
proc r_solve (c : mut pub u8[10320]) (sec : pub u8[]) (hd : pub u8[512]) (k : pub u64) : u64 {
  local a : pub u64[1280];
  local x : pub u64[128];
  local y : pub u64[129];
  local v : pub u64[1290];
  let n : u64 := r_size(hd, k);
  let e : u64 := r_entat(k);
  let w : u64 := hd[4];
  let f : u64 := hd[2];
  let m : u64 := 0;
  for u in 0..w {
    y[u + 1] := hd[384 + u] + 1;
    if r_has(sec, k, u) == 1 { j_ld(a[n * m :+ n], sec[262144 * u + e :+ 8 * n]); x[m] := hd[384 + u] + 1; m := m + 1; }
  }
  let r : u64 := r_sift(a[0 :+ m * n], x[0 :+ m], f, 2 * f + 1, n, P);
  if r != 0 {
    r_all(v[0 :+ (w + 1) * n], a[0 :+ m * n], x[0 :+ m], y[0 :+ w + 1], f, n, P);
    j_st(c[0 :+ 8 * ((w + 1) * n)], v[0 :+ (w + 1) * n]);
  }
  return r != 0;
}
proc r_list (sec : mut pub u8[]) (cb : mut pub u8[51600]) (st : mut pub u8[16]) (hd : pub u8[512]) (k : pub u64) {
  if st[8 + k] == 0 { st[8 + k] := r_solve(cb[10320 * k :+ 10320], sec, hd, k); }
  if st[8 + k] == 1 {
    let n : u64 := 8 * r_size(hd, k);
    let e : u64 := r_entat(k);
    for u in 0..hd[4] {
      if r_has(sec, k, u) == 1 && same(sec[262144 * u + e :+ n], cb[10320 * k + n * (u + 1) :+ n]) == 0 { sec[262144 * u + 5] := 1; }
    }
  }
}
/-- As j_cands and j_pick; ks takes the 32 offsets. -/
proc r_cands (p : mut pub u8[32768]) (ks : mut pub u8[64]) (e : pub u16[12288]) (w : pub u16[2048]) {
  local sc : pub u32[8192];
  local w1 : pub u32[2048];
  j_scores(sc, e, w);
  for t in 0..32 {
    let k : u64 := j_least(sc);
    sc[k] := 4294967295;
    ks[2 * t] := k & 255;
    ks[2 * t + 1] := k >> 8;
    j_high(w1, e, w, k);
    pack(p[1024 * t :+ 1024], w1, 4);
  }
}
proc r_pair (d : mut pub u8[512]) (ks : mut pub u8[64]) (e : pub u16[12288]) (w : pub u16[2048]) (mu : pub u8[64]) : u64 {
  local p : pub u8[32768];
  local seen : pub u8[8192];
  local ct : pub u8[64];
  local c : pub u32[256];
  local x : pub u8[256];
  r_cands(p, ks, e, w);
  let ok : u64 := j_distinct(p);
  let got : u64 := 0;
  let n : u64 := 0;
  for t in 0..32 {
    if ok == 1 && got == 0 {
      xof shake256 ct (mu, p[1024 * t :+ 1024]);
      ball(c, ct);
      Code.narrow(x, c);
      if j_filter(x) == 1 {
        let u : u64 := j_mate(seen, x, n);
        if u < n { bcopy(d[0 :+ 256], seen[256 * u :+ 256]); bcopy(d[256 :+ 256], x); got := 1; }
        bcopy(seen[256 * n :+ 256], x);
        n := n + 1;
      }
    }
  }
  return got;
}
/-- The shift y and the rounded commitment w of position j. -/
proc r_spot (y : mut pub u8[64]) (w : mut pub u16[2048]) (A : pub u32[14336]) (pub : pub u8[]) (cb : pub u8[51600]) (j : pub u64) {
  local a : pub u64[10];
  local b : pub u8[52];
  j_ld(a, cb[0 :+ 80]);
  j_six(b, a, 255);
  b[51] := j;
  xof shake256 y (b);
  j_shifted(w, A, pub[12288 + 8192 * j :+ 8192], y);
}
proc r_pick (pc : mut pub u8[1536]) (ks : mut pub u8[192]) (st : mut pub u8[16]) (pub : pub u8[]) (cb : pub u8[51600]) {
  local A : pub u32[14336];
  local e : pub u16[12288];
  local w : pub u16[2048];
  local y : pub u8[64];
  local d : pub u8[1536];
  expandA(A, pub[8192 :+ 32]);
  offsets(e, A);
  let ok : u64 := 1;
  for j in 0..3 {
    if j < pub[5] {
      r_spot(y, w, A, pub, cb, j);
      let got : u64 := r_pair(d[512 * j :+ 512], ks[64 * j :+ 64], e, w, pub[256 :+ 64]);
      ok := ok & got;
    }
  }
  if ok == 1 { bcopy(pc, d); st[6] := 2 * pub[5]; } else { st[0] := 7; st[1] := 1; }
}
proc r_gives (sec : pub u8[]) (l j u : pub u64) : u64 { return (u != l) & r_has(sec, 2 + j, u) & (sec[262144 * l + 640 + 128 * j + u] == 0); }
/-- m marks l and the terms that have passed, and if all = 1 those that are given. The result is the number of marks. -/
proc r_points (m : mut pub u8[128]) (sec : pub u8[]) (hd : pub u8[512]) (l j all : pub u64) : u64 {
  let c : u64 := 0;
  for u in 0..hd[4] {
    let b : u64 := (u == l) | sec[262144 * l + 1024 + 128 * j + u] | (all & r_gives(sec, l, j, u));
    m[u] := b;
    c := c + b;
  }
  return c;
}
proc r_point (y : mut pub u64[10]) (sec : pub u8[]) (cb : pub u8[51600]) (hd : pub u8[512]) (l j u : pub u64) {
  local r : pub u64[10];
  let g : u64 := hd[4] - 1;
  let f : u64 := hd[2];
  let e : u64 := 4104 + 30720 * j;
  if u == l { j_ld(y, sec[262144 * l + e + 80 * g :+ 80]); }
  else {
    let v : u64 := r_slot(l, u);
    j_ld(y, sec[262144 * u + e + 80 * r_slot(u, l) :+ 80]);
    if f <= v {
      j_ld(r, sec[262144 * l + e + 80 * (g + 1 + v - f) :+ 80]);
      j_axpy(y, r, j_up(load64(cb[10320 * (2 + j) + 8 * (u + 1) :+ 8]), P), P);
    }
    if 2 * f <= v { j_ld(r, sec[262144 * l + e + 80 * (2 * g + 1 + v - 3 * f) :+ 80]); j_vadd(y, r, P); }
  }
}
/-- The value at 0 of row j of l, decoded on the first lim marked points; 1 if this succeeds. -/
proc r_cand (z : mut pub u64[10]) (sec : pub u8[]) (cb : pub u8[51600]) (hd : pub u8[512]) (m : pub u8[128]) (l j lim need : pub u64) : u64 {
  local a : pub u64[1280];
  local x : pub u64[128];
  let d : u64 := 2 * hd[2];
  let c : u64 := 0;
  for u in 0..hd[4] {
    if m[u] == 1 && c < lim { r_point(a[10 * c :+ 10], sec, cb, hd, l, j, u); x[c] := hd[384 + u] + 1; c := c + 1; }
  }
  let r : u64 := r_sift(a[0 :+ c * 10], x[0 :+ c], d, need, 10, P);
  if r != 0 { r_at(z, a[0 :+ c * 10], x[0 :+ c], d, 0, P); }
  return r != 0;
}
/-- The key x on part j + 1, and on the encrypted response g. -/
proc r_opens (h : mut pub u8[262144]) (hd : pub u8[512]) (x : pub u64[10]) (j : pub u64) : u64 {
  local t : pub u8[17124];
  let c : u64 := r_part(hd);
  let l : u64 := j_lenp(c);
  let y : u64 := 145920 + r_partat(hd, j + 1);
  bcopy(t[0 :+ 64 + l], h[y :+ 64 + l]);
  j_shut(t[0 :+ 64 + l], x, 248 - 2 * j);
  let r : u64 := r_nil(t[0 :+ 64]);
  if r == 1 {
    j_st(h[2192 + 80 * j :+ 80], x);
    h[11] := j + 1;
    if j_valid(t[64 :+ l], c, P) == 1 { j_unpackw(h[34816 + 30720 * j :+ 8 * c], t[64 :+ l], P); h[19 + j] := 1; } else { h[5] := 1; }
  }
  return r;
}
proc r_turns (h : mut pub u8[262144]) (hd : pub u8[512]) (x : pub u64[10]) (j g : pub u64) : u64 {
  local t : pub u8[5440];
  let lk : u64 := h[3];
  let y : u64 := 145920 + r_lockat(hd, lk, g);
  bcopy(t[0 :+ 64], h[y :+ 64]);
  j_shut(t[0 :+ 64], x, 254 - g);
  let r : u64 := r_nil(t[0 :+ 64]);
  if r == 1 {
    j_st(h[2192 + 80 * j :+ 80], x);
    h[11] := j + 1;
    if (lk >> g) & 1 == 1 { bcopy(t, h[y :+ 5440]); r_content(h, t, g); }
  }
  return r;
}
/-- A candidate for the key after row j of l, and its test. -/
proc r_go (sec : mut pub u8[]) (cb : pub u8[51600]) (hd : pub u8[512]) (m : pub u8[128]) (l j lim need g : pub u64) : u64 {
  local z : pub u64[10];
  local x : pub u64[10];
  let r : u64 := r_cand(z, sec, cb, hd, m, l, j, lim, need);
  if r == 1 {
    j_ld(x, sec[262144 * l + 2112 + 80 * j :+ 80]);
    j_vadd(x, z, P);
    if load64(cb[10320 * (2 + j) :+ 8]) == 0 { r := r_opens(sec[262144 * l :+ 262144], hd, x, j); }
    else { r := r_turns(sec[262144 * l :+ 262144], hd, x, j, g); }
  }
  return r;
}
proc r_row (sec : mut pub u8[]) (cb : pub u8[51600]) (hd : pub u8[512]) (j l g : pub u64) {
  local m : pub u8[128];
  let d : u64 := 2 * hd[2];
  if r_has(sec, 2 + j, l) == 1 && sec[262144 * l + 11] == j {
    let c : u64 := r_points(m, sec, hd, l, j, 0);
    if d < c {
      let r : u64 := r_go(sec, cb, hd, m, l, j, 128, c, g);
      if r == 0 { sec[262144 * l + 5] := 1; }
    } else {
      c := r_points(m, sec, hd, l, j, 1);
      let s : u64 := r_go(sec, cb, hd, m, l, j, d + 1, 0, g);
      if s == 0 { s := r_go(sec, cb, hd, m, l, j, 128, 0, g); }
    }
  }
}
proc r_level (sec : mut pub u8[]) (cb : mut pub u8[51600]) (st : mut pub u8[16]) (hd : pub u8[512]) (j : pub u64) {
  let a : u64 := load64(cb[10320 * (1 + j) :+ 8]);
  if st[2] == 0 && j < hd[5] && st[9 + j] == 1 && (j == 0 || a == 0) {
    r_list(sec, cb, st, hd, 2 + j);
    let b : u64 := load64(cb[10320 * (2 + j) :+ 8]);
    if st[10 + j] == 1 {
      if 1 < b && b != 16291530648 { st[2] := 1; }
      else if b == 0 && j + 1 == hd[5] { st[0] := 6; st[1] := 1; }
      else {
        if b != 0 { st[0] := 2 * j + (b != 1); }
        for l in 0..128 { if l < hd[4] { r_row(sec, cb, hd, j, l, st[0]); } }
      }
    }
  }
}
end Threshold.JCode
