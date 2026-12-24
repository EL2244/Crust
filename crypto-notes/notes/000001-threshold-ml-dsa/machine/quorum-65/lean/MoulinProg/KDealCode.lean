import MoulinProg.LStreamCode
import MoulinProg.LPolyCode
/-! Places in the stores, and the deal with one value in each polynomial. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- d: 0 a, 1 b, 2 q0, 3 q1, 4 x, 5 y, 6 z, 7 oc, 8 pc, 9 and 10 the folds, 11 the record, 12 to 15 the counts of the deals (modulo P
plain and kept, then modulo q), 16 squares, 17 the end of the room. -/
proc j_offK (d : mut pub u64[18]) (hd : pub u8[608]) {
  let o : u64 := 56440;
  let pr : u64 := 22197;
  let rl : u64 := 39022;
  let ck : u64 := 376896;
  d[12] := 59186;
  d[13] := 3253;
  d[14] := 32;
  d[15] := 2934;
  d[16] := 18728;
  if hd[1] == 3 {
    o := 36864;
    pr := 0;
    rl := 0;
    ck := 0;
    d[12] := 32;
    d[13] := 2960;
    d[14] := 64;
    d[15] := 1312;
  }
  d[0] := o;
  d[1] := o + 8 * d[12];
  d[2] := d[1] + 8 * d[13];
  d[3] := d[2] + 4 * d[14];
  d[4] := d[3] + 4 * d[15];
  d[5] := d[4] + 8 * pr;
  d[6] := d[5] + 8 * pr;
  d[11] := d[6] + 8 * rl;
  d[7] := d[11] + 81088;
  d[8] := 219232;
  d[9] := 972;
  d[10] := 329;
  d[17] := d[7] + ck;
}
/-- g: 0 dealers, 1 wd, 2 and 3 start and length of the circle, 4 degree, 5 and 6 the range of the receivers. -/
proc j_kgeo (g : mut pub u64[7]) (hd : pub u8[608]) (kept : pub u64) {
  g[0] := sel(hd[1] == 3, hd[7], 2 * hd[3] + 1);
  g[1] := g[0] - hd[3];
  g[2] := 0;
  g[3] := g[0];
  g[4] := hd[3];
  g[5] := 0;
  g[6] := sel(kept == 1, hd[7], g[0]);
  if hd[1] == 3 && kept == 1 {
    g[2] := hd[7];
    g[3] := hd[8];
    g[4] := hd[4];
    g[5] := hd[7];
    g[6] := hd[7] + hd[8];
  }
}
/-- 1 if position k is seeded by the dealer at position e. -/
proc j_seeded (g : pub u64[7]) (e k : pub u64) : u64 {
  let r : u64 := 0;
  if g[2] <= k && k < g[2] + g[3] { r := (k - g[2] + 128 * g[3] - e - 1) % g[3] <= g[4]; }
  return r;
}
/-- 1 if the dealer at position e sends a piece to position k. -/
proc j_sends (g : pub u64[7]) (e k : pub u64) : u64 {
  return (e < g[0]) & (g[5] <= k) & (k < g[6]) & (k != e) & (j_seeded(g, e, k) ^ 1);
}
/-- The points of the own seeded places. -/
proc j_seedpts (x : mut pub u64[]) (hd : pub u8[608]) (g : pub u64[7]) {
  for t in 0..len(x) { x[t] := (hd[16 + g[2] + (hd[10] + 1 + t) % g[3]] & 127) + 1; }
}
/-- Row t is block b of the stream toward the own seeded place number t. -/
proc j_seedrows (V : mut u64[]) (hd : pub u8[608]) (ks : u8[75048]) (g : pub u64[7]) (kept p b : pub u64) {
  for t in 0..64 {
    if t <= g[4] {
      let j : u8 := hd[16 + g[2] + (hd[10] + 1 + t) % g[3]];
      j_strm(V[512 * t :+ _], ks[17704 + 64 * j :+ _], kept, hd[2], j, p, b);
    }
  }
}
/-- The pieces of one deal in one modulus; the piece for position k goes to place off[4 k + c] of m. -/
proc j_dealOut (m : mut u8[]) (off : pub u64[1024]) (hd : pub u8[608]) (ks : u8[75048]) (g : pub u64[7]) (kept c cnt p : pub u64) {
  local V : u64[32768];
  local W : pub u64[8192];
  local x : pub u64[64];
  local e : pub u64[64];
  local v : u64[512];
  local u : u64[512];
  let n : u64 := g[4] + 1;
  let nd : u64 := (cnt + g[1] - 1) / g[1];
  let any : u64 := 0;
  j_seedpts(x[0 :+ n], hd, g);
  j_dens(e[0 :+ n], W[0 :+ n], x[0 :+ n], p);
  for k in g[5]..g[6] {
    j_nums(W[64 * (k - g[5]) :+ n], e[0 :+ n], x[0 :+ n], (hd[16 + k] & 127) + 1, p);
    any := any | j_sends(g, hd[10], k);
  }
  for b in 0..2304 {
    if 512 * b < nd && any == 1 {
      let l : u64 := sel(nd - 512 * b < 512, nd - 512 * b, 512);
      j_seedrows(V, hd, ks, g, kept, p, b);
      for s in 0..128 {
        if g[5] + s < g[6] {
          if j_sends(g, hd[10], g[5] + s) == 1 {
            let j : u8 := hd[16 + g[5] + s];
            j_comb(v, W[64 * s :+ n], V[0 :+ 512 * n], p);
            j_strm(u, ks[17704 + 64 * j :+ _], 2 + kept, hd[2], j, p, b);
            j_vadd(v, u, p);
            j_pack(m[off[4 * (g[5] + s) + c] + j_bytes(512 * b, p) :+ j_bytes(l, p)], v[0 :+ l], p);
          }
        }
      }
    }
  }
}
/-- Row e holds the values of block b that the dealer at position e gives to the own place; the own row is v. -/
proc j_dealRows (V : mut u64[65536]) (v : u64[512]) (inp : pub u8[]) (ix : pub u64[1288]) (hd : pub u8[608]) (ks : u8[75048])
    (g : pub u64[7]) (kept skip l p b : pub u64) {
  local u : u64[512];
  for e in 0..128 {
    if e < g[0] {
      let j : u8 := hd[16 + e];
      if e == hd[10] { j_copy(V[512 * e :+ 512], v); }
      else if j_seeded(g, e, hd[10]) == 1 { j_strm(V[512 * e :+ _], ks[17704 + 64 * j :+ _], kept, j, hd[2], p, b); }
      else {
        j_strm(u, ks[17704 + 64 * j :+ _], 2 + kept, j, hd[2], p, b);
        j_unpack(V[512 * e :+ l], inp[ix[264 + 256 * kept + j] + skip + j_bytes(512 * b, p) :+ j_bytes(l, p)], p);
        j_vsub(V[512 * e :+ l], u[0 :+ l], p);
      }
    }
  }
}
/-- The shares of one deal in one modulus, as words of w bytes in a. -/
proc j_dealIn (a : mut u8[]) (inp : pub u8[]) (ix : pub u64[1288]) (hd : pub u8[608]) (ks : u8[75048]) (g : pub u64[7])
    (kept skip cnt w p : pub u64) {
  local V : u64[65536];
  local x : pub u64[128];
  local y : pub u64[128];
  local z : pub u64[64];
  local v : u64[512];
  let n : u64 := g[4] + 1;
  let nd : u64 := (cnt + g[1] - 1) / g[1];
  if hd[10] < g[0] {
    j_seedpts(x[0 :+ n], hd, g);
    j_lag(z[0 :+ n], x[0 :+ n], (hd[2] & 127) + 1, p);
  }
  j_points(x[0 :+ g[0]], hd, 0);
  j_vup(x[0 :+ g[0]], p);
  for b in 0..2304 {
    if 512 * b < nd {
      let l : u64 := sel(nd - 512 * b < 512, nd - 512 * b, 512);
      if hd[10] < g[0] {
        j_seedrows(V[0 :+ 32768], hd, ks, g, kept, p, b);
        j_comb(v, z[0 :+ n], V[0 :+ 512 * n], p);
      }
      j_dealRows(V, v, inp, ix, hd, ks, g, kept, skip, l, p, b);
      for e in 0..g[0] { y[e] := j_up(1, p); }
      for h in 0..g[1] {
        j_comb(v, y[0 :+ g[0]], V[0 :+ 512 * g[0]], p);
        for t in 0..l {
          let k : u64 := g[1] * (512 * b + t) + h;
          if k < cnt { if w == 8 { j_st8(a[8 * k :+ 8], v[t]); } else { store32(a[4 * k :+ 4], v[t]); } }
        }
        j_vmont(y[0 :+ g[0]], x[0 :+ g[0]], p);
      }
    }
  }
}
/-- off[4 k + c] is the place of part c of the pieces for position k, from o on; the result is the end. -/
proc j_dealOff (off : mut pub u64[1024]) (hd : pub u8[608]) (g0 g1 : pub u64[7]) (d : pub u64[18]) (o : pub u64) : u64 {
  let r : u64 := o;
  for k in 0..hd[7] + hd[8] {
    let a : u64 := j_sends(g0, hd[10], k);
    let b : u64 := j_sends(g1, hd[10], k);
    off[4 * k] := r;
    r := r + a * j_bytes((d[12] + g0[1] - 1) / g0[1], P);
    off[4 * k + 1] := r;
    r := r + a * 3 * ((d[14] + g0[1] - 1) / g0[1]);
    off[4 * k + 2] := r;
    r := r + b * j_bytes((d[13] + g0[1] - 1) / g0[1], P);
    off[4 * k + 3] := r;
    r := r + b * 3 * ((d[15] + g0[1] - 1) / g0[1]);
  }
  return r;
}
/-- Round 2. -/
proc j_firstK (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75048]) {
  local d : pub u64[18];
  local g0 : pub u64[7];
  local g1 : pub u64[7];
  local off : pub u64[1024];
  let s : u64 := load64(hd[288 :+ _]) + res[0];
  j_offK(d, hd);
  j_kgeo(g0, hd, 0);
  j_kgeo(g1, hd, 1);
  let e : u64 := j_dealOff(off, hd, g0, g1, d, s + 64);
  bzero(sx[s :+ 64]);
  if hd[10] < g0[0] {
    j_dealOut(sx, off, hd, ks, g0, 0, 0, d[12], P);
    j_dealOut(sx, off, hd, ks, g0, 0, 1, d[14], q);
    j_dealOut(sx, off, hd, ks, g1, 1, 2, d[13], P);
    j_dealOut(sx, off, hd, ks, g1, 1, 3, d[15], q);
  }
  res[1] := e - s;
  res[2] := 0;
  res[3] := 0;
}
/-- The shares of all deals that the own place receives. -/
proc j_shares (sx : mut sec u8[]) (inp : pub u8[]) (ix : pub u64[1288]) (hd : pub u8[608]) (ks : sec u8[75048]) (d : pub u64[18]) {
  local g : pub u64[7];
  j_kgeo(g, hd, 0);
  if hd[10] < g[6] {
    j_dealIn(sx[d[0] :+ 8 * d[12]], inp, ix, hd, ks, g, 0, 0, d[12], 8, P);
    j_dealIn(sx[d[2] :+ 4 * d[14]], inp, ix, hd, ks, g, 0, j_bytes((d[12] + g[1] - 1) / g[1], P), d[14], 4, q);
  }
  j_kgeo(g, hd, 1);
  if g[5] <= hd[10] {
    j_dealIn(sx[d[1] :+ 8 * d[13]], inp, ix, hd, ks, g, 1, 0, d[13], 8, P);
    j_dealIn(sx[d[3] :+ 4 * d[15]], inp, ix, hd, ks, g, 1, j_bytes((d[13] + g[1] - 1) / g[1], P), d[15], 4, q);
  }
}
/-- The room in px and sx, and the longest message. -/
proc j_sizeK (res : mut pub u64[4]) (hd : pub u8[608]) {
  local d : pub u64[18];
  local g : pub u64[7];
  j_offK(d, hd);
  j_kgeo(g, hd, 0);
  let a : u64 := (g[0] - hd[3] - 1) * (6 * ((d[12] + g[1] - 1) / g[1]) + 3 * ((d[14] + g[1] - 1) / g[1]))
    + (hd[7] + hd[8] - hd[3] - 1) * (6 * ((d[13] + g[1] - 1) / g[1]) + 3 * ((d[15] + g[1] - 1) / g[1]));
  let b : u64 := 200000;
  res[0] := 384;
  res[1] := d[17] - d[0];
  res[2] := sel(a < b, b, a);
}
end Threshold.JCode
