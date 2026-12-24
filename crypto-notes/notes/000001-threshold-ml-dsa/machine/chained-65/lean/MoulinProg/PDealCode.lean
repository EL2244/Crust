import MoulinProg.LStreamCode
import MoulinProg.LPolyCode
import MoulinProg.LFftCode
/-! The packed batch: sizes, and the deal of round 2. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc j_cdiv (a b : pub u64) : u64 { return (a + b - 1) / b; }
proc j_max (a b : pub u64) : u64 { return sel(a < b, b, a); }
/-- The sizes of the task, and the places of the arrays in sx (JPf.dim). -/
proc j_pdims (z : mut pub u64[64]) (hd : pub u8[608]) {
  z[1] := hd[3]; z[2] := hd[6]; z[3] := hd[5]; z[4] := hd[7]; z[5] := hd[10];
  z[0] := z[4] + hd[8];
  z[6] := z[1] + z[2] - 1;
  z[7] := j_cdiv(256, z[2]);
  z[59] := 80;
  z[60] := 24 * (10 + 60 * z[4]);
  z[8] := j_cdiv(z[59], z[2]);
  z[9] := z[0] - z[1];
  z[10] := 11 * z[7] * z[3];
  z[11] := 4128 * z[7] + 356 * z[8];
  z[12] := j_max(4, z[3] >> 2);
  z[13] := z[3] + z[12];
  z[14] := z[7] * j_cdiv(11 * z[3], z[9]);
  z[15] := j_cdiv(11 * z[7] * z[13] + 246 * z[8], z[9]);
  z[17] := 3 * z[10] + 1642 * z[8];
  z[16] := z[14] + z[15] + j_cdiv(z[11] + z[17] + 2 * z[8], z[9]);
  z[58] := 0;
  z[22] := 972;
  z[23] := j_cdiv(j_max(17057 * z[7] + 5058 * z[8] + 1, 235224), 972);
  z[18] := z[9] * z[14] + z[11] + z[17] + 24;
  z[28] := z[9] * z[2] * z[15];
  z[29] := z[28] + 2816;
  z[19] := z[29] + 648 * z[3] + z[60] + 8 * (2 * z[22] + 2 * z[23] + 5);
  z[20] := 2816 * z[13] + 32;
  z[24] := z[18] - 8;
  z[25] := z[24] + 2 * z[11] + z[10] + z[17];
  z[26] := z[19] - 8;
  z[27] := z[26] + z[2] * z[10];
  z[21] := 25 * z[10] + 4346 * z[8];
  z[31] := 5 * z[10] + 1890 * z[8];
  z[32] := j_cdiv(z[18], z[9]);
  z[33] := j_cdiv(z[19], z[9]);
  z[34] := j_cdiv(z[20], z[9]);
  z[30] := z[32] * (z[0] - z[6] - 1) + z[33] * (z[4] - z[1] - 1) + z[16] * (z[2] - 1);
  z[55] := z[34] * (z[4] - z[1] - 1);
  z[35] := load64(hd[280 :+ 8]);
  z[36] := z[35] + 8 * (z[25] + 8);
  z[37] := z[36] + 8 * (z[27] + 8);
  z[38] := z[37] + 8 * z[20];
  z[39] := z[38] + 8 * (z[9] * z[16]);
  z[47] := z[39] + 22528 * z[13];
  z[48] := z[47] + 8 * z[21];
  z[40] := z[48] + 8 * z[21];
  z[41] := z[40] + 8 * z[31];
  z[42] := z[41] + 8 * z[10];
  z[43] := z[42] + 57024 * z[3];
  z[44] := z[43] + 57024 * z[3];
  z[45] := z[44] + 5184 * z[3];
  z[46] := z[45] + 8 * (z[2] * z[10]);
  z[56] := z[46] + 8 * (z[2] * (248 * z[8]));
  z[57] := j_max(j_max(z[32], z[33]), j_max(z[34], z[16]));
  z[49] := z[47] + 8 * z[57];
  z[50] := z[49] + 8 * (z[2] * (z[14] + z[15]));
  z[51] := z[50] + 8 * (z[57] * z[0]);
  z[52] := z[51] + 8 * z[30];
  z[54] := j_max(j_max(z[56] + 64 * (2 * z[22] + 6 * z[23] + 8), z[52] + 8 * z[55]), z[47] + 33792 * z[13]) - z[35];
  z[53] := 6 * j_max(z[30], z[11] + 16 * (z[22] + z[23])) + 3 * j_max(z[55], z[20]);
}
proc j_psize (res : mut pub u64[4]) (hd : pub u8[608]) {
  local z : pub u64[64];
  local h : pub u8[608];
  bcopy(h, hd);
  bzero(h[280 :+ 8]);
  j_pdims(z, h);
  res[0] := 512; res[1] := z[54]; res[2] := z[53];
}
/-- A word of ws bytes. -/
proc j_pld (s : u8[]) (o ws : pub u64) : u64 {
  let r : u64 := 0;
  if ws == 4 { r := load32(s[o :+ 4]); } else { r := load64(s[o :+ 8]); }
  return r;
}
proc j_pst (s : mut u8[]) (o : pub u64) (x : u64) (ws : pub u64) {
  if ws == 4 { store32(s[o :+ 4], x); } else { j_st8(s[o :+ 8], x); }
}
/-- Value k of the packed vector at place o. -/
proc j_pget (s : u8[]) (o k p : pub u64) : u64 {
  let r : u64 := 0;
  if p == q { r := j_ld3(s[o + 3 * k :+ 3]); }
  else {
    let x : u64 := o + 9 * (k >> 1) + 4 * (k & 1);
    r := ((load32(s[x :+ 4]) + (s[x + 4] << 32)) >> (2 * (k & 1))) & 17179869183;
  }
  return r;
}
/-- rank(j, t) on a side of n places, for j, t < n. -/
proc j_rank (n j t : pub u64) : u64 { return sel(j < t, j + n, j) - t; }
/-- 1 if the dealer at position me corrects position j in a dealing of number t modulo n. -/
proc j_pcor (n op me j t : pub u64) : u64 {
  let r : u64 := 0;
  if j_rank(n, j, t) < op && j != me {
    r := 1;
    if me < n && j == t { if j_rank(n, me, t) >= op { r := 0; } }
  }
  return r;
}
/-- Row d of the table at v, of n words, gets value d of the stream toward (out = 1) or from each of the first n places, and 0 at the own. -/
proc j_pfill (sx : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[75040]) (v n nd : pub u64) (l out : pub u8) (p : pub u64) {
  local a : sec u64[512];
  for k in 0..128 {
    if k < n {
      let j : u8 := hd[16 + k];
      for b in 0..1024 {
        if 512 * b < nd {
          if k == hd[10] { j_zero(a); } else { j_strm(a, ks[17696 + 64 * j :+ 64], l, sel(out, hd[2], j), sel(out, j, hd[2]), p, b); }
          for t in 0..sel(nd - 512 * b < 512, nd - 512 * b, 512) { j_st8(sx[v + 8 * (n * (512 * b + t) + k) :+ 8], a[t]); }
        }
      }
    }
  }
}
/-- The positions that dealing t corrects (u, nu of them) and those that fix the polynomial (x), and the weights at the corrected points,
at the own point and at the first ne slots, in rows of 64. -/
proc j_prows (w : mut pub u64[8192]) (u x : mut pub u64[128]) (hd : pub u8[608]) (n dg t ne p : pub u64) : u64 {
  local y : pub u64[128];
  local d : pub u64[64];
  local e : pub u64[64];
  let nu : u64 := 0;
  let nf : u64 := 0;
  for j in 0..n {
    if j_pcor(n, n - dg - 1, hd[10], j, t) == 1 { u[nu] := j; nu := nu + 1; }
    else if j != hd[10] { x[nf] := j; y[nf] := (hd[16 + j] & 127) + 1; nf := nf + 1; }
  }
  j_dens(d[0 :+ dg + 1], e[0 :+ dg + 1], y[0 :+ dg + 1], p);
  for r in 0..nu { j_nums(w[64 * r :+ dg + 1], d[0 :+ dg + 1], y[0 :+ dg + 1], (hd[16 + u[r]] & 127) + 1, p); }
  j_nums(w[64 * nu :+ dg + 1], d[0 :+ dg + 1], y[0 :+ dg + 1], (hd[2] & 127) + 1, p);
  for h in 0..ne { j_nums(w[64 * (nu + 1 + h) :+ dg + 1], d[0 :+ dg + 1], y[0 :+ dg + 1], sel(h == 0, 0, 128 + h), p); }
  return nu;
}
/-- In each row the corrected places get their corrections; the own point goes to ow, and the first ne slots of the first lim
dealings to tg. -/
proc j_ppoly (sx : mut sec u8[]) (hd : pub u8[608]) (v ow tg n dg nd ne lim p : pub u64) {
  local w : pub u64[8192];
  local u : pub u64[128];
  local x : pub u64[128];
  local row : sec u64[128];
  local y : sec u64[64];
  for t in 0..n {
    let nu : u64 := j_prows(w, u, x, hd, n, dg, t, ne, p);
    for s in 0..(nd + n - 1 - t) / n {
      let d : u64 := n * s + t;
      j_ld(row[0 :+ n], sx[v + 8 * (n * d) :+ 8 * n]);
      for k in 0..dg + 1 { y[k] := row[x[k]]; }
      for r in 0..nu { row[u[r]] := j_sub(j_dot1(w[64 * r :+ dg + 1], y, 0, 1, p), row[u[r]], p); }
      j_st(sx[v + 8 * (n * d) :+ 8 * n], row[0 :+ n]);
      j_st8(sx[ow + 8 * d :+ 8], j_dot1(w[64 * nu :+ dg + 1], y, 0, 1, p));
      if d < lim { for h in 0..ne { j_st8(sx[tg + 8 * (ne * d + h) :+ 8], j_dot1(w[64 * (nu + 1 + h) :+ dg + 1], y, 0, 1, p)); } }
    }
  }
}
/-- The corrections, by place and then by dealing, go to f; the result is their number. -/
proc j_pcorr (sx : mut sec u8[]) (v f n dg nd me : pub u64) : u64 {
  let c : u64 := 0;
  for j in 0..n {
    let t : u64 := 0;
    for d in 0..nd {
      if j_pcor(n, n - dg - 1, me, j, t) == 1 { j_st8(sx[f + 8 * c :+ 8], load64(sx[v + 8 * (n * d + j) :+ 8])); c := c + 1; }
      t := sel(t + 1 == n, 0, t + 1);
    }
  }
  return c;
}
/-- Value wd d + h < cnt is the sum of the powers h of the points times row d, with the own value from ow. It goes to word wd d + h of
the array at a, or gap words further from base on. -/
proc j_pext (sx : mut sec u8[]) (hd : pub u8[608]) (v ow a m wd nd cnt base gap ws p : pub u64) {
  local w : pub u64[16384];
  local e : pub u64[128];
  local row : sec u64[128];
  for k in 0..m {
    j_powers(e[0 :+ wd], (hd[16 + k] & 127) + 1, p);
    for h in 0..wd { w[128 * h + k] := e[h]; }
  }
  for d in 0..nd {
    j_ld(row[0 :+ m], sx[v + 8 * (m * d) :+ 8 * m]);
    row[hd[10]] := load64(sx[ow + 8 * d :+ 8]);
    for h in 0..wd {
      let n : u64 := wd * d + h;
      if n < cnt { j_pst(sx, a + ws * sel(n < base, n, n + gap), j_dot1(w[128 * h :+ m], row, 0, 1, p), ws); }
    }
  }
}
/-- The targets of the mixing dealings: the inverse of H on the first 256 entries of each unit. -/
proc j_pmix (sx : mut sec u8[]) (tg c k nu : pub u64) {
  local a : sec u64[256];
  for u in 0..nu {
    for e in 0..256 { a[e] := load64(sx[tg + 8 * (k * (c * u + e % c) + e / c) :+ 8]); }
    j_had(a, 1);
    j_vscale(a, 3553354140, P);
    for e in 0..256 { j_st8(sx[tg + 8 * (k * (c * u + e % c) + e / c) :+ 8], a[e]); }
  }
}
/-- The masks of full degree: the own point goes to ow, and the values at the slots 1 to k - 1 less their targets to f. -/
proc j_pmask (sx : mut sec u8[]) (hd : pub u8[608]) (v ow tg f m k nd lim : pub u64) {
  local w : pub u64[8192];
  local x : pub u64[128];
  local d : pub u64[128];
  local e : pub u64[128];
  local row : sec u64[128];
  local y : sec u64[128];
  local t : sec u64[64];
  for j in 0..m - 1 { x[j] := (hd[16 + sel(j < hd[10], j, j + 1)] & 127) + 1; }
  j_dens(d[0 :+ m], e[0 :+ m], x[0 :+ m], P);
  for g in 0..k { j_nums(w[128 * g :+ m], d[0 :+ m], x[0 :+ m], sel(g == 0, (hd[2] & 127) + 1, 128 + g), P); }
  for n in 0..nd {
    j_ld(row[0 :+ m], sx[v + 8 * (m * n) :+ 8 * m]);
    if n < lim { j_ld(t[0 :+ k], sx[tg + 8 * (k * n) :+ 8 * k]); } else { j_zero(t); }
    for j in 0..m - 1 { y[j] := row[sel(j < hd[10], j, j + 1)]; }
    y[m - 1] := t[0];
    j_st8(sx[ow + 8 * n :+ 8], j_dot1(w[0 :+ m], y, 0, 1, P));
    for g in 1..k { j_st8(sx[f + 8 * ((k - 1) * n + g - 1) :+ 8], j_sub(j_dot1(w[128 * g :+ m], y, 0, 1, P), t[g], P)); }
  }
}
/-- One deal on the first n places with degree dg: the corrections go to f, and a place of the side gets its shares, less the sums. -/
proc j_pdeal (sx : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[75040]) (z : pub u64[64]) (l : pub u8)
    (n dg nd cnt tg ne lim f a base gap ws p : pub u64) : u64 {
  j_pfill(sx, hd, ks, z[50], n, nd, l, 1, p);
  j_ppoly(sx, hd, z[50], z[47], tg, n, dg, nd, ne, lim, p);
  let c : u64 := j_pcorr(sx, z[50], f, n, dg, nd, z[5]);
  if z[5] < n {
    j_pfill(sx, hd, ks, z[50], z[0], nd, l, 0, p);
    j_pext(sx, hd, z[50], z[47], a, z[0], z[9], nd, cnt, base, gap, ws, p);
  }
  return c;
}
proc j_pfirst (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75040]) {
  local z : pub u64[64];
  j_pdims(z, hd);
  let c : u64 := j_pdeal(sx, hd, ks, z, 0, z[0], z[6], z[32], z[18], z[49], z[2], z[14], z[51], z[35], z[24], z[25] - z[24], 8, P);
  let c1 : u64 := j_pdeal(sx, hd, ks, z, 1, z[4], z[1], z[33], z[19], z[49] + 8 * (z[2] * z[14]), 1, z[2] * z[15], z[51] + 8 * c, z[36],
    z[26], z[27] - z[26], 8, P);
  c := c + c1;
  j_pmix(sx, z[49], z[7], z[2], z[14] / z[7]);
  j_pfill(sx, hd, ks, z[50], z[0], z[16], 2, 1, P);
  j_pmask(sx, hd, z[50], z[47], z[49], z[51] + 8 * c, z[0], z[2], z[16], z[14] + z[15]);
  c := c + z[16] * (z[2] - 1);
  j_pfill(sx, hd, ks, z[50], z[0], z[16], 2, 0, P);
  j_pext(sx, hd, z[50], z[47], z[38], z[0], z[9], z[16], z[9] * z[16], z[9] * z[16], 0, 8, P);
  let c2 : u64 := j_pdeal(sx, hd, ks, z, 1, z[4], z[1], z[34], z[20], z[49], 0, 0, z[52], z[37], z[20], 0, 4, q);
  let x : u64 := load64(hd[288 :+ 8]) + res[0];
  bzero(sx[x :+ 48]);
  j_packw(sx, x + 48, z[51], c, P);
  j_packw(sx, x + 48 + j_bytes(c, P), z[52], c2, q);
  res[1] := 48 + j_bytes(c, P) + 3 * c2; res[2] := 0; res[3] := 0;
}
end Threshold.JCode
