import MoulinProg.KLogCode
import MoulinProg.LGaussCode
/-! The rounding message, the draw of the audit, and the audit. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The rounding message for np pairs, packed to place dst: x-hat at ox (words of 8 bytes), y-hat at oy (4 bytes), room at ot. -/
proc j_rounding (a : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[75048]) (salt : pub u8[64]) (ox oy ot np dst : pub u64) {
  local v : u64[512];
  local u : u64[512];
  local e : u64[256];
  let n : u64 := 2816 * np;
  let g : u64 := 2 * hd[3] + 1;
  let w : u64 := j_wt(hd, g, P);
  let wq : u64 := j_wt(hd, g, q);
  for b in 0..352 {
    if 512 * b < n {
      let m : u64 := sel(n - 512 * b < 512, n - 512 * b, 512);
      j_ld(v[0 :+ m], a[ox + 4096 * b :+ 8 * m]);
      j_vscale(v, w, P);
      j_pad(v, hd, ks, 36, g, P, b);
      j_st(a[ot + 4096 * b :+ 8 * m], v[0 :+ m]);
    }
  }
  for c in 0..64 {
    if c < np {
      for i in 0..11 {
        j_dither(e, ks[34088 + 64 * c :+ _], hd, salt, c, i);
        j_ld(v[0 :+ 256], a[ot + 22528 * c + 2048 * i :+ 2048]);
        j_round(v[0 :+ 256], e, sel(i < 5, 486, 108));
        j_st(a[ot + 22528 * c + 2048 * i :+ 2048], v[0 :+ 256]);
      }
    }
  }
  j_zero(v);
  for b in 0..352 {
    if 512 * b < n {
      let m : u64 := sel(n - 512 * b < 512, n - 512 * b, 512);
      j_ld(v[0 :+ m], a[ot + 4096 * b :+ 8 * m]);
      j_ld4(u[0 :+ m], a[oy + 2048 * b :+ 4 * m]);
      j_vscale(u, wq, q);
      j_vsub(v, u, q);
      j_pad(v, hd, ks, 36, g, q, b);
      j_pack(a[dst + 1536 * b :+ 3 * m], v[0 :+ m], q);
    }
  }
}
/-- The stream of the audit goes to st. k of n pairs are struck: aud lists them, left the others. The result is 0 if a strike fails,
else 1 plus the place of the rows. -/
proc j_audraw (st : mut pub u8[]) (aud left : mut pub u8[64]) (hd : pub u8[608]) (salt : pub u8[64]) (k n : pub u64) : u64 {
  local h : pub u8[3];
  local s : pub u8[4096];
  let pos : u64 := 0;
  let ok : u64 := 1;
  h[0] := 69;
  for b in 0..119 {
    if 4096 * b < 15106 * k {
      h[1] := b;
      xof cshake s (h, hd[480 :+ 64], salt);
      bcopy(st[4096 * b :+ 4096], s);
    }
  }
  for j in 0..64 { left[j] := j; }
  for t in 0..k {
    let l : u64 := n - t;
    let mask : u64 := l | (l >> 1);
    mask := mask | (mask >> 2);
    mask := mask | (mask >> 4);
    let got : u64 := 64;
    for u in 0..1026 {
      if got == 64 {
        let v : u64 := st[pos] & mask;
        pos := pos + 1;
        if v < l { got := v; }
      }
    }
    if got == 64 { ok := 0; } else { for j in got..l - 1 { left[j] := left[j + 1]; } }
  }
  let x : u64 := 0;
  let y : u64 := 0;
  for c in 0..n {
    let hit : u64 := 0;
    if y < n - k { hit := left[y] == c; }
    if hit == 1 { y := y + 1; } else if x < 64 { aud[x] := c; x := x + 1; }
  }
  return ok * (pos + 1);
}
/-- The sum of the values v whose bit in r is set. -/
proc j_rowsum (v : u64[]) (r : pub u8[]) : u64 {
  let s : u64 := 0;
  for n in 0..len(v) { s := s + (v[n] & (0 -% ((r[n >> 3] >> (n & 7)) & 1))); }
  return s;
}
/-- The 40 rows on the k pairs aud, packed to place dst. -/
proc j_audit (a : mut sec u8[]) (rows : pub u8[]) (aud : pub u8[64]) (k ox oy dst : pub u64) {
  local x : u64[2816];
  local y : u64[2816];
  local s : u64[120];
  for u in 0..k {
    j_ld(x, a[ox + 22528 * aud[u] :+ 22528]);
    j_ld4(y, a[oy + 11264 * aud[u] :+ 11264]);
    for j in 0..40 {
      let o : u64 := 352 * (k * j + u);
      s[j] := s[j] + j_rowsum(x[0 :+ 1280], rows[o :+ 160]);
      s[40 + j] := s[40 + j] + j_rowsum(x[1280 :+ 1536], rows[o + 160 :+ 192]);
      s[80 + j] := s[80 + j] + j_rowsum(y, rows[o :+ 352]);
    }
  }
  for j in 0..40 {
    s[j] := j_add(j_mul(j_redp(s[j]), 486, P), j_mul(j_redp(s[40 + j]), 108, P), P);
    s[80 + j] := j_redq(s[80 + j]);
  }
  j_pack(a[dst :+ 180], s[0 :+ 40], P);
  j_pack(a[dst + 180 :+ 120], s[80 :+ 40], q);
}
/-- The seeds of the k pairs aud go to place dst. -/
proc j_opened (a : mut sec u8[]) (ks : sec u8[75048]) (aud : pub u8[64]) (k dst : pub u64) {
  for u in 0..k { bcopy(a[dst + 64 * u :+ 64], ks[34088 + 64 * aud[u] :+ 64]); }
}
end Threshold.JCode
