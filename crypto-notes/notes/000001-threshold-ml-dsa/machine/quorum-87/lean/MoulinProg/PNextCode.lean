import MoulinProg.PRelCode
import MoulinProg.KRoundCode
import MoulinProg.CPackCode
/-! The packed batch: the steps on the replies. x is the place of the text of the next message. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc j_pdone (res : mut pub u64[4]) (n : pub u64) { res[1] := n; res[2] := 0; res[3] := 0; }
/-- The reply to round 2, and round 3. -/
proc j_pstep0 (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[85672]) (inp : pub u8[]) (ix : pub u64[1288])
    (z : pub u64[64]) (x : pub u64) {
  let n : u64 := 64;
  j_psums(sx, inp, ix[2], z[35], z[0], z[6], z[5], z[9], z[32], z[18], z[24], z[25] - z[24], 8, P);
  if z[5] < z[4] {
    j_psums(sx, inp, ix[3], z[36], z[4], z[1], z[5], z[9], z[33], z[19], z[26], z[27] - z[26], 8, P);
    j_psums(sx, inp, ix[3] + j_bytes(j_pnsum(z[4], z[1], z[5], z[9], z[33], z[19]), P), z[37], z[4], z[1], z[5], z[9], z[34], z[20], z[20], 0, 4, q);
    j_phat(sx, z);
  }
  bzero(sx[x :+ 64]);
  if z[5] <= 2 * z[1] {
    j_rounding(sx, hd, ks, inp[ix[1] :+ 64], z[39], z[37], z[47], z[13], x + 64);
    n := 64 + 11520 * z[13];
  }
  j_psq(sx, z, x + n);
  j_pdone(res, n + j_bytes(z[11], P));
}
/-- The shares returned to S in the reply to round n. -/
proc j_pback (sx : mut sec u8[]) (inp : pub u8[]) (ix : pub u64[1288]) (z : pub u64[64]) (n : pub u64) {
  if n == 3 { j_pret(sx, inp, ix[2], z[35] + 8 * z[24], z[0], z[1], z[5], 2 * z[11], z[40], 2 * z[11]); }
  else {
    j_pret(sx, inp, ix[2], z[35] + 8 * (z[24] + 2 * z[11] + j_plb(z, n) - sel(n > 6, z[10], 0)), z[0], z[1], z[5], j_ptos(z, n),
      z[40] + 8 * (j_plb(z, n) + sel(n == 6, z[10], 0)), sel(n == 5, z[10], 0));
  }
}
/-- The reply to round 3, and round 4. The result is 0 if the draw of the audit fails. -/
proc j_pstep1 (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[85672]) (inp : pub u8[])
    (ix : pub u64[1288]) (z : pub u64[64]) (x : pub u64) : u64 {
  local aud : pub u8[64];
  local left : pub u8[64];
  let w : u64 := load64(hd[272 :+ 8]);
  let pos : u64 := j_audraw(px[w :+ 196608], aud, left, hd, inp[ix[1] :+ 64], z[12], z[13]);
  let r : u64 := 0;
  if pos != 0 {
    let n : u64 := 64;
    bcopy(px[292896 :+ 32], left[0 :+ 32]);
    j_pback(sx, inp, ix, z, 3);
    j_plog4(sx, z);
    bzero(sx[x :+ 64]);
    if z[5] <= 2 * z[1] { j_opened(sx, ks, aud, z[12], x + 64); n := 64 + 64 * z[12]; }
    if z[5] < z[4] { j_audit(sx, px[w + pos - 1 :+ 19200 * z[12]], aud, z[12], z[39], z[37], x + n); n := n + 300; }
    j_popen(sx, z, left[0 :+ 32], 4, x + n);
    j_pdone(res, n + j_bytes(j_pcnt(z, 4), P));
    r := 2;
  }
  return r;
}
/-- The reply to round n, and round n + 1, for 4 <= n <= 10. -/
proc j_pstepn (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[85672]) (inp : pub u8[])
    (ix : pub u64[1288]) (z : pub u64[64]) (x n : pub u64) {
  let l : u64 := 64;
  j_pback(sx, inp, ix, z, n);
  bzero(sx[x :+ 64]);
  if n == 4 { j_plog5(sx, z); } else if n == 5 { j_plog6(sx, z); }
  else if n == 6 && z[5] < z[4] {
    j_pret(sx, inp, ix[3], z[36] + 8 * z[26], z[4], z[1], z[5], z[2] * z[10], z[40], z[2] * z[10]);
    j_pnc(sx, z, px[292896 :+ 32]);
    j_plogu(sx, z);
    if z[5] <= 2 * z[1] { j_psumu(sx, z, hd, ks, x + 64); l := 64 + 2916 * z[3]; }
  } else if n == 7 {
    j_pwpub(px, inp, ix[1], 2048 * z[3]);
    if z[5] < z[4] { j_pup(sx, z, inp, ix[0]); }
  }
  if n < 10 { j_pcoins(sx, z, n + 1); } else { j_plast(sx, z); }
  j_popen(sx, z, px[292896 :+ 32], n + 1, x + l);
  j_pdone(res, l + j_bytes(j_pcnt(z, n + 1), P));
}
/-- The places and sizes that the check reads. -/
proc j_poff (d : mut pub u64[26]) (z : pub u64[64]) {
  d[0] := z[35]; d[1] := z[36]; d[2] := z[37]; d[3] := z[47]; d[4] := z[48]; d[5] := z[40]; d[6] := z[41]; d[7] := z[42]; d[8] := z[43];
  d[9] := z[44]; d[10] := z[45]; d[11] := z[46]; d[12] := z[56]; d[13] := 292960; d[14] := z[58]; d[15] := z[23]; d[16] := z[7];
  d[17] := z[8]; d[18] := z[10]; d[19] := z[11]; d[20] := z[18]; d[21] := z[25]; d[22] := z[27]; d[23] := z[29] + 648 * z[3] + z[60];
  d[24] := z[13]; d[25] := z[9] * z[14];
}
proc j_pnext (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[85672]) (rho : pub u8[32])
    (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local z : pub u64[64];
  local d : pub u64[26];
  j_pdims(z, hd);
  j_poff(d, z);
  let x : u64 := load64(hd[288 :+ 8]) + res[0];
  let n : u64 := hd[9];
  let r : u64 := 2;
  if n == 2 { j_pstep0(sx, res, hd, ks, inp, ix, z, x); }
  else if n == 3 { r := j_pstep1(px, sx, res, hd, ks, inp, ix, z, x); }
  else if n <= 10 { j_pstepn(px, sx, res, hd, ks, inp, ix, z, x, n); }
  else if n == 11 {
    r := j_pbits(px, z, inp, ix[1]);
    r := r + 1;
    if r == 2 {
      if z[5] < z[4] { j_ptd(sx, z, inp, ix[1]); }
      j_ckP0(sx, res, hd, d);
    }
  } else if n <= 17 {
    r := j_ckP(px, sx, res, hd, ks, inp, ix, d);
    if n == 17 && r == 2 {
      if z[5] < z[4] { j_pout(sx, z, px[292896 :+ 32], px[0 :+ 80]); }
      bzero(sx[z[35] :+ z[54]]);
    }
  }
  return r;
}
end Threshold.JCode
