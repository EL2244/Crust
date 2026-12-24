import MoulinProg.LBytesCode
/-! Values modulo p from blocks of the oracle, streams and pads. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The n digits in base p of each of the 32 chunks of s. -/
proc j_digits (a : mut u64[]) (s : u8[2048]) (n p : pub u64) {
  local l : u32[512];
  local c : u64[32];
  let p0 : u32 := p & 4294967295;
  let p1 : u32 := p >> 32;
  for j in 0..32 { for i in 0..16 { l[32 * i + j] := load32(s[64 * j + 4 * i :+ 4]); } }
  for k in 0..n {
    j_zero(c);
    for i in 0..16 {
      let o : u64 := 32 * i;
      for j in 0..32 {
        let y : u32 := l[o + j];
        let z : u64 := c[j];
        let x : u64 := y * p0 + (z & 4294967295);
        c[j] := y * p1 + (z >> 32) + (x >> 32);
        l[o + j] := low32(x);
      }
    }
    for j in 0..32 { a[n * j + k] := c[j]; }
  }
}
/-- Values 512 b to 512 b + 511 of the answer to the call with this label, key and tail. -/
proc j_draw (a : mut u64[512]) (key : u8[64]) (tail : pub u8[]) (label : pub u8) (p b : pub u64) {
  local h : pub u8[3];
  local s : u8[4096];
  h[0] := label;
  if p == q {
    h[1] := low8(b >> 1);
    h[2] := low8(b >> 9);
    if b & 1 == 0 { xof cshake s[0 :+ 2048] (h, key, tail); } else { xof cshake s (h, key, tail); }
    j_digits(a, s[2048 * (b & 1) :+ 2048], 16, p);
  } else {
    h[1] := low8(b);
    h[2] := low8(b >> 8);
    xof cshake s (h, key, tail);
    j_digits(a[0 :+ 256], s[0 :+ 2048], 8, p);
    j_digits(a[256 :+ 256], s[2048 :+ 2048], 8, p);
  }
}
/-- Block b of the stream under the label l for the pair (x, y). -/
proc j_strm (a : mut u64[512]) (key : u8[64]) (l x y : pub u8) (p b : pub u64) {
  local t : pub u8[4];
  t[0] := l;
  t[1] := x;
  t[2] := y;
  t[3] := p == q;
  j_draw(a, key, t, 76, p, b);
}
/-- Adds block b of the pad under the label l (37: late) over the first n places. -/
proc j_pad (a : mut u64[512]) (hd : pub u8[608]) (ks : u8[75048]) (l : pub u8) (n p b : pub u64) {
  local t : pub u8[67];
  local v : u64[512];
  let me : u8 := hd[2];
  bcopy(t[0 :+ 64], hd[480 :+ 64]);
  t[66] := p == q;
  for k in 0..256 {
    if k < n {
      let j : u8 := hd[16 + k];
      if j != me {
        t[64] := sel(me < j, me, j);
        t[65] := sel(me < j, j, me);
        if l == 37 { j_draw(v, ks[1320 + 64 * j :+ 64], t, 75, p, b); }
        else { j_strm(v, ks[17704 + 64 * j :+ 64], l, t[64], t[65], p, b); }
        if me < j { j_vadd(a, v, p); } else { j_vsub(a, v, p); }
      }
    }
  }
}
/-- Adds the pad to the words of w. -/
proc j_padw (w : mut u8[]) (hd : pub u8[608]) (ks : u8[75048]) (l : pub u8) (n p : pub u64) {
  local a : u64[512];
  let c : u64 := len(w) >> 3;
  for b in 0..8192 {
    if 512 * b < c {
      let m : u64 := sel(c - 512 * b < 512, c - 512 * b, 512);
      j_zero(a);
      j_ld(a[0 :+ m], w[4096 * b :+ 8 * m]);
      j_pad(a, hd, ks, l, n, p, b);
      j_st(w[4096 * b :+ 8 * m], a[0 :+ m]);
    }
  }
}
end Threshold.JCode
