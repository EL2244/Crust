import Prog.Code.Arith
/-! The outer layer of a call: the form of replies, hashes of transcripts, tags, and the seal. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc j_put64 (s : mut u8[8]) (x : u64) { for i in 0..8 { s[i] := low8(x >> (8 * i)); } }
proc j_lenp (n : pub u64) : u64 { return 9 * (n >> 1) + 5 * (n & 1); }
/-- The places of the entries of a list that starts at o, and its end. -/
proc j_places (ix : mut pub u64[256]) (pl : pub u64[512]) (o : pub u64) : u64 {
  let x : u64 := o + 2;
  for j in 0..256 {
    if pl[2 * j] + pl[2 * j + 1] == 0 { ix[j] := x; }
    else { ix[j] := x + 9; x := x + 9 + j_lenp(pl[2 * j]) + 3 * pl[2 * j + 1]; }
  }
  return x;
}
proc j_offsets (ix : mut pub u64[1288]) (pl : pub u64[2320]) {
  ix[0] := 8;
  let x : u64 := j_places(ix[8 :+ 256], pl[16 :+ 512], 8 + j_lenp(pl[0]) + 3 * pl[1]);
  if pl[3] < 2 { ix[1] := x + 1; x := x + 1 + pl[4]; }
  else if pl[3] == 2 { ix[1] := x + 5; x := x + 5 + 3 * pl[4]; }
  else { ix[1] := x + 5; x := x + 5 + j_lenp(pl[4]); }
  ix[4] := x;
  x := j_places(ix[264 :+ 256], pl[528 :+ 512], x);
  x := j_places(ix[520 :+ 256], pl[1040 :+ 512], x);
  x := j_places(ix[776 :+ 256], pl[1552 :+ 512], x);
  ix[2] := x + 8;
  x := x + 8 + j_lenp(pl[5]);
  ix[3] := x + 8;
  x := x + 10 + j_lenp(pl[6]) + 3 * pl[7];
  for j in 0..256 {
    if pl[2064 + j] == 0 { ix[1032 + j] := x; } else { ix[1032 + j] := x + 1; x := x + 33; }
  }
  ix[5] := x;
  ix[6] := x + pl[8];
  ix[7] := x + pl[8] + 64 * pl[9];
}
/-- 1 if s packs n values in [lo, hi); j_okq tests n values below q. -/
proc j_okp (s : pub u8[]) (n lo hi : pub u64) : u64 {
  let bad : u64 := 0;
  for k in 0..n >> 1 {
    let a : u64 := load64(s[9 * k :+ 8]) & 17179869183;
    let b : u64 := load64(s[9 * k + 1 :+ 8]) >> 26;
    bad := bad | (a < lo) | (hi <= a) | (b < lo) | (hi <= b);
  }
  if n & 1 == 1 {
    let o : u64 := 9 * (n >> 1);
    let c : u64 := load32(s[o :+ 4]) + (s[o + 4] << 32);
    bad := bad | (c < lo) | (hi <= c);
  }
  return bad ^ 1;
}
proc j_okq (s : pub u8[]) (n : pub u64) : u64 {
  let bad : u64 := 0;
  for k in 0..n {
    let a : u64 := s[3 * k] + (s[3 * k + 1] << 8) + (s[3 * k + 2] << 16);
    bad := bad | (8380417 <= a);
  }
  return bad ^ 1;
}
/-- 1 if a vector with a and b values has its body at o, after its two lengths. -/
proc j_okv (s : pub u8[]) (o a b lo hi : pub u64) : u64 {
  let l : u64 := j_lenp(a);
  return (load32(s[o - 8 :+ 4]) == a) & (load32(s[o - 4 :+ 4]) == b) & j_okp(s[o :+ l], a, lo, hi) & j_okq(s[o + l :+ 3 * b], b);
}
/-- 1 if a list of entries of these lengths starts at o. -/
proc j_oke (s : pub u8[]) (ix : pub u64[256]) (pl : pub u64[512]) (o : pub u64) : u64 {
  let ok : u64 := 1;
  let n : u64 := 0;
  for j in 0..256 {
    if pl[2 * j] + pl[2 * j + 1] != 0 {
      n := n + 1;
      ok := ok & (s[ix[j] - 9] == j) & j_okv(s, ix[j], pl[2 * j], pl[2 * j + 1], 0, 16291530649);
    }
  }
  return ok & (s[o] + (s[o + 1] << 8) == n);
}
proc j_okw (s : pub u8[]) (o kind n : pub u64) : u64 {
  let ok : u64 := 1;
  if kind < 2 { ok := s[o - 1] == kind; }
  else if kind == 2 { ok := (s[o - 5] == 2) & (load32(s[o - 4 :+ 4]) == n) & j_okq(s[o :+ 3 * n], n); }
  else { ok := (s[o - 5] == 3) & (load32(s[o - 4 :+ 4]) == n) & j_okp(s[o :+ j_lenp(n)], n, 0, 16291530649); }
  return ok;
}
proc j_okt (s : pub u8[]) (ix : pub u64[256]) (pl : pub u64[256]) (o : pub u64) : u64 {
  let ok : u64 := 1;
  let n : u64 := 0;
  for j in 0..256 { if pl[j] != 0 { n := n + 1; ok := ok & (s[ix[j] - 1] == j); } }
  return ok & (s[o] + (s[o + 1] << 8) == n);
}
/-- The end of a list of entries whose places are ix. -/
proc j_tail (ix : pub u64[256]) (pl : pub u64[512]) : u64 { return ix[255] + j_lenp(pl[510]) + 3 * pl[511]; }
/-- 1 if inp is a reply of the form pl. -/
proc j_read (ix : mut pub u64[1288]) (pl : pub u64[2320]) (inp : pub u8[]) : u64 {
  let ok : u64 := 0;
  j_offsets(ix, pl);
  if ix[7] == len(inp) {
    ok := j_okv(inp, 8, pl[0], pl[1], pl[2], 16291530649 - 8145765324 * pl[2]);
    ok := ok & j_oke(inp, ix[8 :+ 256], pl[16 :+ 512], 8 + j_lenp(pl[0]) + 3 * pl[1]) & j_okw(inp, ix[1], pl[3], pl[4]);
    ok := ok & j_oke(inp, ix[264 :+ 256], pl[528 :+ 512], ix[4]);
    ok := ok & j_oke(inp, ix[520 :+ 256], pl[1040 :+ 512], j_tail(ix[264 :+ 256], pl[528 :+ 512]));
    ok := ok & j_oke(inp, ix[776 :+ 256], pl[1552 :+ 512], j_tail(ix[520 :+ 256], pl[1040 :+ 512]));
    ok := ok & j_okv(inp, ix[2], pl[5], 0, 0, 16291530649) & j_okv(inp, ix[3], pl[6], pl[7], 0, 16291530649);
    ok := ok & j_okt(inp, ix[1032 :+ 256], pl[2064 :+ 256], ix[3] + j_lenp(pl[6]) + 3 * pl[7]);
  }
  return ok;
}
/-- The form of the reply to an Echo (base 16) or a Spread (base 1552) among the n places from position a on, written over zeros. -/
proc j_form (pl : mut pub u64[2320]) (hd : pub u8[608]) (a n np nq base key rc : pub u64) {
  for k in 0..n {
    let j : u64 := hd[16 + a + k];
    if j != hd[2] { pl[2064 + j] := 1; }
    if j != hd[2] || base == 16 { pl[base + 2 * j] := np; pl[base + 2 * j + 1] := nq; }
  }
  pl[8] := key;
  pl[9] := rc;
}

/-- The next th. The common part is the first n bytes of inp with the slice from 8 to m replaced by z; aux is 0, or 1 before the list rc. -/
proc j_view (next : mut pub u8[64]) (th : pub u8[64]) (inp z rc : pub u8[]) (m n aux : pub u64) {
  local h : pub u8[4];
  h[0] := 66;
  h[3] := aux;
  xof cshake next (h[0 :+ 3], th, inp[0 :+ 8], z, inp[m :+ n - m], h[3 :+ 1], rc);
}
/-- The tag from place a to place b on a vector with np and nq values and the body x. -/
proc j_tag (t : mut sec u8[32]) (key : sec u8[64]) (th : pub u8[64]) (nm : pub u8[]) (x : u8[]) (a b np nq : pub u64) {
  local h : pub u8[13];
  h[0] := 74;
  h[3] := a;
  h[4] := b;
  store32(h[5 :+ 4], np);
  store32(h[9 :+ 4], nq);
  xof cshake t (h[0 :+ 3], key, th, h[3 :+ 2], nm, h[5 :+ 8], x);
}
/-- The least place with a false tag, or 256. The entries are those of the list (sym 0) or the symbols (sym 1). -/
proc j_checks (ks : sec u8[75040]) (th : pub u8[64]) (nm inp : pub u8[]) (ix : pub u64[1288]) (pl : pub u64[2320]) (me sym : pub u64) : u64 {
  local t : sec u8[32];
  let r : u64 := 256;
  for j in 0..256 {
    if pl[2064 + j] != 0 {
      let np : u64 := pl[16 + 1536 * sym + 2 * j];
      let nq : u64 := pl[17 + 1536 * sym + 2 * j];
      j_tag(t, ks[1312 + 64 * j :+ 64], th, nm, inp[ix[8 + 768 * sym + j] :+ j_lenp(np) + 3 * nq], j, me, np, nq);
      let ok : u64 := same(t, inp[ix[1032 + j] :+ 32]);
      r := sel(ok | (r < 256), r, j);
    }
  }
  return r;
}
/-- Tags on the entry at the start of sx for the n places from position a on, but the own one, written from x on. The result is their end. -/
proc j_tags (sx : mut sec u8[]) (ks : sec u8[75040]) (hd : pub u8[608]) (nm : pub u8[]) (a n np nq x : pub u64) : u64 {
  local t : sec u8[32];
  let y : u64 := x;
  for k in 0..256 {
    if k < n {
      let j : u64 := hd[16 + a + k];
      if j != hd[2] {
        j_tag(t, ks[1312 + 64 * j :+ 64], hd[544 :+ 64], nm, sx[0 :+ j_lenp(np) + 3 * nq], hd[2], j, np, nq);
        bcopy(sx[y :+ 32], t);
        y := y + 32;
      }
    }
  }
  return y;
}
/-- The view tag (w = 0) or the tag on failed (w = 1) from place a to place b. -/
proc j_vtag (t : mut sec u8[48]) (key : sec u8[64]) (y : pub u8[64]) (a b w : pub u64) {
  local h : pub u8[6];
  h[0] := 81;
  h[3] := a;
  h[4] := b;
  h[5] := w;
  xof cshake t (h[0 :+ 3], key, y, h[3 :+ 3]);
}
/-- The text of l bytes at x, under the stream of sk. -/
proc j_cover (sx : mut sec u8[]) (sk : sec u8[48]) (y : pub u8[64]) (me w x l : pub u64) {
  local h : pub u8[5];
  local z : sec u8[4096];
  h[0] := 82;
  h[3] := me;
  h[4] := w;
  for b in 0..8192 {
    if 4096 * b < l {
      h[1] := b & 255;
      h[2] := b >> 8;
      xof cshake z (h[0 :+ 3], sk, y, h[3 :+ 2]);
      let m : u64 := l - 4096 * b;
      if 4096 < m { m := 4096; }
      for i in 0..m { sx[x + 4096 * b + i] := sx[x + 4096 * b + i] ^ z[i]; }
    }
  }
}
/-- The seal among the n places from position a on, but the own one, of which there are g: tags from o on, then (if hh = 1) the hashes of the
expected tags, then the text of l bytes. sk becomes the sum of the expected tags. -/
proc j_seal (sx : mut sec u8[]) (sk : mut sec u8[48]) (ks : sec u8[75040]) (hd : pub u8[608]) (y : pub u8[64]) (a n g w hh o l : pub u64) {
  local h : pub u8[5];
  local t : sec u8[48];
  local u : sec u8[64];
  h[0] := 83;
  h[4] := hd[2];
  bzero(sk);
  let c : u64 := 0;
  for k in 0..256 {
    if k < n {
      let j : u64 := hd[16 + a + k];
      if j != hd[2] {
        j_vtag(t, ks[1312 + 64 * j :+ 64], y, hd[2], j, w);
        bcopy(sx[o + 48 * c :+ 48], t);
        j_vtag(t, ks[1312 + 64 * j :+ 64], y, j, hd[2], w);
        for i in 0..48 { sk[i] := sk[i] ^ t[i]; }
        if hh == 1 {
          h[3] := j;
          xof cshake u (h[0 :+ 3], t, y, h[3 :+ 2]);
          bcopy(sx[o + 48 * g + 64 * c :+ 64], u);
        }
        c := c + 1;
      }
    }
  }
  j_cover(sx, sk, y, hd[2], w, o + (48 + 64 * hh) * g, l);
}
end Threshold.JCode
