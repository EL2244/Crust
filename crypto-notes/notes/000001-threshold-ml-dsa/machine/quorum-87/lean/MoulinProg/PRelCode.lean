import MoulinProg.PCoinCode
/-! The packed batch: sums and returned shares, the relations of rounds 4 to 6, openings, the second list and the outputs. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The sums of a deal, packed at place o of inp, are added to the shares. -/
proc j_psums (sx : mut sec u8[]) (inp : pub u8[]) (o a n dg me wd nd cnt base gap ws p : pub u64) {
  let c : u64 := 0;
  let t : u64 := 0;
  for d in 0..nd {
    if j_rank(n, me, t) < n - dg - 1 {
      for h in 0..wd {
        let v : u64 := wd * d + h;
        if v < cnt {
          let x : u64 := a + ws * sel(v < base, v, v + gap);
          j_pst(sx, x, j_add(j_pld(sx, x, ws), j_pget(inp, o, c, p), p), ws);
          c := c + 1;
        }
      }
    }
    t := sel(t + 1 == n, 0, t + 1);
  }
}
/-- The returned shares go to the cnt words at a, which hold zeros; those from number lo on are taken off the words at l. -/
proc j_pret (sx : mut sec u8[]) (inp : pub u8[]) (o a n f me cnt l lo : pub u64) {
  let c : u64 := 0;
  let t : u64 := 0;
  for d in 0..cnt {
    if j_rank(n, me, t) >= f {
      let x : u64 := j_pget(inp, o, c, P);
      j_pput(sx, a, d, x);
      if d >= lo { j_pput(sx, l, d, j_sub(j_pw(sx, l, d), x, P)); }
      c := c + 1;
    }
    t := sel(t + 1 == n, 0, t + 1);
  }
}
/-- Product number x: source s times entry e of the table, and its inverse root. -/
proc j_psg (sx : mut sec u8[]) (z : pub u64[64]) (x s e : pub u64) {
  j_pput(sx, z[47], x, j_montp(j_pw(sx, z[35], z[9] * z[14] + s), j_pwtT[e]));
  j_pput(sx, z[48], x, j_pw(sx, z[35], z[24] + z[11] + s));
}
/-- The first source of lane r of unit u. -/
proc j_psrc (z : pub u64[64]) (u r : pub u64) : u64 {
  let t : u64 := u % 15;
  return z[7] * (175 * (u / 15) + (sel(t < 7, 9 * t + 35, 14 * t) - 35)) + r;
}
/-- Nine products from number x on: the first signs of lane r of unit u, with the weights from entry w of the table on. -/
proc j_pnine (sx : mut sec u8[]) (z : pub u64[64]) (x u r w : pub u64) {
  let s : u64 := j_psrc(z, u, r);
  let n : u64 := sel(u % 15 < 7, 4, 9);
  for e in 0..9 { j_psg(sx, z, x + e, s + z[7] * sel(e < n, e, 0), w + sel(n == 4, e, 9 + e)); }
}
/-- The relations of round 4. -/
proc j_plog4 (sx : mut sec u8[]) (z : pub u64[64]) {
  let b : u64 := z[10];
  let mb : u64 := z[9] * z[14] + z[11];
  for u in 0..480 {
    let n : u64 := sel(u % 15 < 7, 4, 9);
    for r in 0..z[7] {
      let p : u64 := z[7] * u + r;
      let s : u64 := j_psrc(z, u, r);
      j_pnine(sx, z, 9 * p, u, r, 0);
      for e in 0..4 { j_psg(sx, z, 9 * b + 4 * p + e, s + z[7] * (n + e), 36); }
      j_psg(sx, z, 13 * b + p, s + z[7] * (n + 4), 36);
    }
  }
  for j in 0..3 * b { j_pput(sx, z[40], j, j_sub(0, j_pw(sx, z[35], mb + j), P)); }
  for n in 0..356 * z[8] {
    j_psg(sx, z, 14 * b + n, 5600 * z[7] + n, 37);
    j_pput(sx, z[40], 3 * b + n, j_sub(8145765325, j_pw(sx, z[35], mb + 3 * b + n), P));
  }
}
/-- The first b relations of round 5. -/
proc j_plog5 (sx : mut sec u8[]) (z : pub u64[64]) {
  let xb : u64 := j_pxb(z, 5);
  let lb : u64 := j_plb(z, 5);
  for u in 0..480 {
    for r in 0..z[7] {
      let p : u64 := z[7] * u + r;
      j_pnine(sx, z, xb + 10 * p, u, r, 18);
      j_pput(sx, z[47], xb + 10 * p + 9, j_pres(sx, z, p));
      j_pput(sx, z[48], xb + 10 * p + 9, j_pres(sx, z, z[10] + p));
      j_pput(sx, z[40], lb + p, 0);
    }
  }
}
/-- mx(p) and un(n, h). -/
proc j_pmx (z : pub u64[64]) (p : pub u64) : u64 { return z[9] * (z[7] * (p / z[7] / z[9]) + p % z[7]) + p / z[7] % z[9]; }
proc j_pun (z : pub u64[64]) (n h : pub u64) : u64 { return z[9] * (z[2] * (n / z[9]) + h) + n % z[9]; }
proc j_pn6 (z : pub u64[64]) (lv : pub u8[32]) (p : pub u64) : u64 { return 15 * z[7] * lv[p / (15 * z[7])] + p % (15 * z[7]); }
/-- The right factors of round 6 for one part: m polynomials of each nonce from number o on. -/
proc j_pmixu (sx : mut sec u8[]) (z : pub u64[64]) (xb part : pub u64) {
  local a : sec u64[65536];
  local y : sec u64[65536];
  let d : u64 := z[7] * (7 + part);
  let o : u64 := z[7] * (7 * part);
  for v in 0..32 { j_ld(a[d * v :+ d], sx[z[41] + 8 * (15 * z[7] * v + o) :+ 8 * d]); }
  j_mixu(y[0 :+ 32 * d], a[0 :+ 32 * d], part, z[7]);
  for v in 0..32 { j_st(sx[z[48] + 8 * (xb + 15 * z[7] * v + o) :+ 8 * d], y[d * v :+ d]); }
}
/-- The mixed values, and the first b relations of round 6. -/
proc j_plog6 (sx : mut sec u8[]) (z : pub u64[64]) {
  let xb : u64 := j_pxb(z, 6);
  let lb : u64 := j_plb(z, 6);
  for p in 0..z[10] {
    j_pput(sx, z[41], p, j_add(j_pw(sx, z[35], j_pmx(z, p)), j_pw(sx, z[35], z[24] + 2 * z[11] + 3 * z[10] + 356 * z[8] + p), P));
    j_pput(sx, z[47], xb + p, j_pres(sx, z, 2 * z[10] + p));
    j_pput(sx, z[40], lb + p, 0);
  }
  j_pmixu(sx, z, xb, 0);
  j_pmixu(sx, z, xb, 1);
}
/-- The number of the mask of value j of round n, and the number of its products (n >= 4). -/
proc j_pmaskno (z : pub u64[64]) (lv : pub u8[32]) (n j st : pub u64) : u64 {
  let r : u64 := z[9] * (z[14] + z[15]) + st + j;
  if n == 5 || n == 6 {
    if j >= z[10] { r := r - z[10]; } else if n == 5 { r := j_pmx(z, j); } else { r := z[9] * z[14] + j_pn6(z, lv, j); }
  } else if n == 11 && j >= 2 * z[8] { r := z[9] * z[14] + 15 * z[7] * z[13] + j - 2 * z[8]; }
  return r;
}
proc j_pnp (z : pub u64[64]) (n j : pub u64) : u64 {
  let r : u64 := 1;
  if n == 4 { if j < z[10] { r := 9; } else if j < 2 * z[10] { r := 4; } }
  else if n == 5 { if j < z[10] { r := 10; } }
  else if n == 7 { if j < 64 * z[8] { r := 8; } }
  else if n == 8 { if j < 28 * z[8] { r := 64; } }
  else if n == 11 { r := sel(j < 2 * z[8], 0, 2); }
  return r;
}
/-- The values of round n >= 4 less their masks, packed to place o. -/
proc j_popen (sx : mut sec u8[]) (z : pub u64[64]) (lv : pub u8[32]) (n o : pub u64) {
  local a : sec u64[512];
  local x : sec u64[64];
  local y : sec u64[64];
  let cnt : u64 := j_pcnt(z, n);
  let lb : u64 := j_plb(z, n);
  let st : u64 := z[11] + j_pmb(z, n);
  let c : u64 := j_pxb(z, n);
  for b in 0..(cnt + 511) >> 9 {
    let m : u64 := sel(cnt - 512 * b < 512, cnt - 512 * b, 512);
    for t in 0..m {
      let j : u64 := 512 * b + t;
      let w : u64 := j_pnp(z, n, j);
      j_ld(x[0 :+ w], sx[z[47] + 8 * c :+ 8 * w]);
      j_ld(y[0 :+ w], sx[z[48] + 8 * c :+ 8 * w]);
      a[t] := j_sub(j_add(j_up(j_dot1(x[0 :+ w], y, 0, 1, P), P), j_pw(sx, z[40], lb + j), P), j_pw(sx, z[38], j_pmaskno(z, lv, n, j, st)), P);
      c := c + w;
    }
    j_pack(sx[o + 2304 * b :+ j_bytes(m, P)], a[0 :+ m], P);
  }
}
/-- The squares of round 3 less their masks. -/
proc j_psq (sx : mut sec u8[]) (z : pub u64[64]) (o : pub u64) {
  local a : sec u64[512];
  local y : sec u64[512];
  for b in 0..(z[11] + 511) >> 9 {
    let m : u64 := sel(z[11] - 512 * b < 512, z[11] - 512 * b, 512);
    j_ld(a[0 :+ m], sx[z[35] + 8 * (z[9] * z[14] + 512 * b) :+ 8 * m]);
    j_ld(y[0 :+ m], sx[z[38] + 8 * (z[9] * (z[14] + z[15]) + 512 * b) :+ 8 * m]);
    for t in 0..m { a[t] := j_sub(j_mul(a[t], a[t], P), y[t], P); }
    j_pack(sx[o + 2304 * b :+ j_bytes(m, P)], a[0 :+ m], P);
  }
}
/-- The shares of the masks of the nonces, pair by pair. -/
proc j_phat (sx : mut sec u8[]) (z : pub u64[64]) {
  for u in 0..15 * z[13] {
    for j in 0..256 { j_pput(sx, z[39], 256 * u + j, j_pw(sx, z[36], j_pun(z, z[7] * u + j % z[7], j / z[7]))); }
  }
}
/-- The shares of the nonces, slot by slot. -/
proc j_pnc (sx : mut sec u8[]) (z : pub u64[64]) (lv : pub u8[32]) {
  for g in 0..z[2] {
    for p in 0..z[10] {
      j_pput(sx, z[45], z[10] * g + p, j_add(j_pw(sx, z[36], j_pun(z, j_pn6(z, lv, p), g)), j_pw(sx, z[36], z[26] + z[2] * p + g), P));
    }
  }
}
/-- Polynomial u of the nonces. -/
proc j_ppolyx (x : mut sec u64[256]) (sx : sec u8[]) (z : pub u64[64]) (u : pub u64) {
  for j in 0..256 { x[j] := j_pw(sx, z[45], z[10] * (j / z[7]) + z[7] * u + j % z[7]); }
}
/-- The second list of products. -/
proc j_plogu (sx : mut sec u8[]) (z : pub u64[64]) {
  local t : pub u64[1296];
  local s : sec u64[9720];
  local x : sec u64[256];
  local y : sec u64[648];
  j_slottab(t);
  for i in 0..15 {
    j_ld(x, sx[z[36] + 8 * (z[28] + 256 * i) :+ 2048]);
    j_slot1(s[648 * i :+ _], x, t);
  }
  for a in 0..z[3] {
    for i in 0..15 {
      j_ppolyx(x, sx, z, 15 * a + i);
      j_slot1(y, x, t);
      for k in 0..648 {
        j_pput(sx, z[42], 15 * (648 * a + k) + i, y[k]);
        j_pput(sx, z[43], 15 * (648 * a + k) + i, s[648 * i + sel(k == 0, 0, 648 - k)]);
      }
    }
  }
}
/-- The Sum of round 7, packed to place o. -/
proc j_psumu (sx : mut sec u8[]) (z : pub u64[64]) (hd : pub u8[608]) (ks : sec u8[85672]) (o : pub u64) {
  local x : sec u64[15];
  local y : sec u64[15];
  let w : u64 := j_wt(hd, 2 * z[1] + 1, P);
  for t in 0..648 * z[3] {
    j_ld(x, sx[z[42] + 120 * t :+ 120]);
    j_ld(y, sx[z[43] + 120 * t :+ 120]);
    j_pput(sx, z[44], t, j_mont(j_sub(j_up(j_dot1(x, y, 0, 1, P), P), j_pw(sx, z[36], z[29] + t), P), w, P));
  }
  j_padw(sx[z[44] :+ 5184 * z[3]], hd, ks, 11, 2 * z[1] + 1, P);
  j_packw(sx, o, z[44], 648 * z[3], P);
}
/-- The results u', from the Sum at place o of inp. -/
proc j_pup (sx : mut sec u8[]) (z : pub u64[64]) (inp : pub u8[]) (o : pub u64) {
  for t in 0..648 * z[3] { j_pput(sx, z[44], t, j_add(j_pw(sx, z[36], z[29] + t), j_pget(inp, o, t, P), P)); }
}
proc j_pwpub (px : mut pub u8[]) (inp : pub u8[]) (o n : pub u64) { for t in 0..n { store32(px[30752 + 4 * t :+ 4], j_ld3(inp[o + 3 * t :+ 3])); } }
/-- The test of the bits in the Word at place o, and the kits whose two bits are 1. -/
proc j_pbits (px : mut pub u8[]) (z : pub u64[64]) (inp : pub u8[]) (o : pub u64) : u64 {
  let ok : u64 := 1;
  for j in 0..2 * z[8] * z[2] { if j_pget(inp, o, j, P) > 1 { ok := 0; } }
  for a in 0..80 {
    let t : u64 := z[2] * (2 * (a / z[2])) + a % z[2];
    let x : u64 := j_pget(inp, o, t, P);
    let y : u64 := j_pget(inp, o, t + z[2], P);
    px[a] := (x == 1) & (y == 1);
  }
  return ok;
}
/-- The shares td, slot by slot. -/
proc j_ptd (sx : mut sec u8[]) (z : pub u64[64]) (inp : pub u8[]) (o : pub u64) {
  for g in 0..z[2] {
    for j in 0..248 * z[8] {
      let x : u64 := j_pget(inp, o, z[2] * j + g, P);
      if j < 2 * z[8] { j_pput(sx, z[46], 248 * z[8] * g + j, x); }
      else { j_pput(sx, z[46], 248 * z[8] * g + j, j_add(j_pw(sx, z[36], j_pun(z, 15 * z[7] * z[13] + j - 2 * z[8], g)), x, P)); }
    }
  }
}
/-- n bytes move from place a to place b, or become zeros if c is 0. -/
proc j_pmove (sx : mut sec u8[]) (b a n c : pub u64) {
  for t in 0..n { if c == 0 { sx[b + t] := 0; } else { sx[b + t] := sx[a + t]; } }
}
/-- The outputs of a signer. -/
proc j_pout (sx : mut sec u8[]) (z : pub u64[64]) (lv : pub u8[32]) (cd : pub u8[80]) {
  local x : sec u64[256];
  let u : u64 := 38912 + 51264 * z[3];
  j_pmove(sx, 8192, z[36] + 8 * z[28], 30720, 1);
  for a in 0..z[3] {
    let o : u64 := 38912 + 35904 * a;
    for i in 0..15 { j_ppolyx(x, sx, z, 15 * a + i); j_st(sx[o + 2048 * i :+ 2048], x); }
    j_pmove(sx, o + 30720, z[44] + 5184 * a, 5184, 1);
    j_pmove(sx, 38912 + 35904 * z[3] + 15360 * a, z[37] + 15360 * lv[a], 15360, 1);
  }
  for t in 0..80 { j_pmove(sx, u + 1968 * t, z[46] + 8 * (248 * z[8] * (t % z[2]) + 2 * z[8] + 246 * (t / z[2])), 1968, cd[t]); }
  j_pmove(sx, u + 157440, z[36] + 8 * (z[29] + 648 * z[3]), 8 * z[60], 1);
}
/-- The number of sums, and of returned shares, for position me. -/
proc j_pnsum (n dg me wd nd cnt : pub u64) : u64 {
  let c : u64 := 0;
  let t : u64 := 0;
  if me < n {
    for d in 0..nd {
      if j_rank(n, me, t) < n - dg - 1 { c := c + sel(cnt - wd * d < wd, cnt - wd * d, wd); }
      t := sel(t + 1 == n, 0, t + 1);
    }
  }
  return c;
}
proc j_pnret (n f me cnt : pub u64) : u64 {
  let c : u64 := cnt / n * (n - f);
  for t in 0..cnt % n { if j_rank(n, me, t) >= f { c := c + 1; } }
  return c;
}
/-- The number of polynomials returned to S in the reply to round n. -/
proc j_ptos (z : pub u64[64]) (n : pub u64) : u64 {
  let r : u64 := 0;
  if n == 3 { r := 2 * z[11]; } else if n == 6 { r := 187 * z[8]; } else if n >= 4 && n <= 10 { r := j_pcnt(z, n); }
  return r;
}
proc j_pplan (pl : mut pub u64[2320]) (hd : pub u8[608]) {
  local z : pub u64[64];
  local h : pub u8[608];
  bcopy(h, hd);
  bzero(h[280 :+ 8]);
  j_pdims(z, h);
  let n : u64 := hd[9];
  if n == 7 { pl[0] := 648 * z[3]; } else if n == 13 { pl[0] := 12 * (2 * z[22] - 2); } else if n == 15 { pl[0] := 24 * z[23]; }
  if n <= 3 { pl[3] := 1; pl[4] := 64; } else if n == 7 { pl[3] := 2; pl[4] := 2048 * z[3]; }
  else if n == 11 { pl[3] := 3; pl[4] := 248 * z[8] * z[2]; }
  if n == 2 {
    pl[5] := j_pnsum(z[0], z[6], z[5], z[9], z[32], z[18]);
    pl[6] := j_pnsum(z[4], z[1], z[5], z[9], z[33], z[19]);
    pl[7] := j_pnsum(z[4], z[1], z[5], z[9], z[34], z[20]);
  } else {
    pl[5] := j_pnret(z[0], z[1], z[5], j_ptos(z, n));
    if n == 6 && z[5] < z[4] { pl[6] := j_pnret(z[4], z[1], z[5], z[2] * z[10]); }
  }
}
end Threshold.JCode
