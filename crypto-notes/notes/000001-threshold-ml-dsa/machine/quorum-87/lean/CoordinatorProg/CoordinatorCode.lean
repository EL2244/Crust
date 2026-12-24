import CoordinatorProg.CoordinatorCodeC
/-! The coordinator of a phase: calls, claims and the start. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The value of list k at position u, with its two lengths, at o, over zeros. The result is its end. -/
proc r_vec (out : mut pub u8[12288]) (cb : pub u8[51600]) (hd : pub u8[512]) (k u o : pub u64) : u64 {
  local v : pub u64[10];
  let n : u64 := r_size(hd, k);
  let l : u64 := j_lenp(n);
  j_ld(v[0 :+ n], cb[10320 * k + 8 * n * (u + 1) :+ 8 * n]);
  out[o] := n;
  j_pack(out[o + 8 :+ l], v[0 :+ n], P);
  return o + 8 + l;
}
/-- The common part of reply k + 1 at o, over zeros. -/
proc r_common (out : mut pub u8[12288]) (cb : pub u8[51600]) (hd : pub u8[512]) (k o : pub u64) : u64 {
  let y : u64 := o + 10;
  out[o + 8] := hd[4];
  for u in 0..hd[4] {
    out[y] := hd[384 + u];
    y := r_vec(out, cb, hd, k, u, y + 1);
  }
  return y + 1;
}
/-- Slots of n bytes for i from place a of the peers that gave, each after d bytes for its place, over zeros. -/
proc r_slots (out : mut pub u8[12288]) (sec : pub u8[]) (hd : pub u8[512]) (i a n d o : pub u64) : u64 {
  let y : u64 := o;
  for u in 0..hd[4] {
    if u != i {
      if d == 1 { out[y] := hd[384 + u]; }
      if sec[262144 * i + 128 + u] == 1 { bcopy(out[y + d :+ n], sec[262144 * u + a + n * r_slot(u, i) :+ n]); }
      y := y + d + n;
    }
  }
  return y;
}
proc r_echo (out : mut pub u8[12288]) (sec : pub u8[]) (cb : pub u8[51600]) (hd : pub u8[512]) (i k o : pub u64) : u64 {
  let y : u64 := r_common(out, cb, hd, k, o);
  out[y + 22] := hd[4] - 1;
  y := r_slots(out, sec, hd, i, 98304 + 4096 * k, 32, 1, y + 24);
  return y;
}
/-- The values of a check of row j, from place 4 on. -/
proc r_terms (out : mut pub u8[12288]) (sec : pub u8[]) (cb : pub u8[51600]) (hd : pub u8[512]) (i j : pub u64) : u64 {
  local v : pub u64[1397];
  let c : u64 := 0;
  for u in 0..hd[4] {
    if u != i {
      v[c] := load64(cb[10320 * (2 + j) + 8 * (u + 1) :+ 8]);
      if sec[262144 * i + 128 + u] == 1 { j_ld(v[c + 1 :+ 10], sec[262144 * u + 4104 + 30720 * j + 80 * r_slot(u, i) :+ 80]); }
      c := c + 11;
    }
  }
  let l : u64 := j_lenp(c);
  j_pack(out[4 :+ l], v[0 :+ c], P);
  return 4 + l;
}
/-- The call for position i, over zeros. The result is its length. -/
proc r_dial (out : mut pub u8[12288]) (sec : pub u8[]) (cb : pub u8[51600]) (hd : pub u8[512]) (i lk chalIx : pub u64) : u64 {
  local key : pub u64[10];
  let y : u64 := 262144 * i;
  let k : u64 := sec[y + 1];
  let l : u64 := 0;
  out[1] := hd[6];
  if 2 <= k && k <= 5 { out[0] := 8; out[2] := k - 2; }
  if k == 2 { l := r_slots(out, sec, hd, i, 118784, 64, 0, 3); }
  else if k == 3 { l := r_echo(out, sec, cb, hd, i, 0, 3); bcopy(out[l :+ 64], sec[y + 2048 :+ 64]); l := l + 64; }
  else if k == 4 { out[3] := lk; l := r_echo(out, sec, cb, hd, i, 1, 4); }
  else if k == 5 { out[3] := sec[y + 4]; l := r_terms(out, sec, cb, hd, i, sec[y + 4]); }
  else if k == 6 || k == 7 {
    out[0] := 11;
    out[2] := chalIx;
    out[3] := 7 - k;
    j_ld(key, sec[y + 2112 + 80 * sec[y + 11] :+ 80]);
    j_pack(out[4 :+ 45], key, P);
    l := 49;
  }
  else if k == 8 { out[0] := 11; out[2] := 6; l := 49; }
  return l;
}
proc r_call (pub sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local out : pub u8[12288];
  let i : u64 := inp[0];
  let l : u64 := 0;
  if pub[0] == 1 && i < pub[4] {
    let lk : u64 := inp[1] & ((1 << (2 * pub[5])) - 1);
    l := r_dial(out, sec, pub[65536 :+ 51600], pub[0 :+ 512], i, lk, pub[512]);
    if sec[262144 * i + 1] == 4 { sec[262144 * i + 3] := lk; }
    sec[262144 * i + 1] := 0;
  }
  commit(pub, sec);
  reply(out[0 :+ l]);
  stop;
}
/-- The claim of position i on the value of kind k from position u, over zeros; m challenges stand in pc. -/
proc r_plead (out : mut pub u8[12288]) (sec : pub u8[]) (cb : pub u8[51600]) (hd : pub u8[512]) (pc : pub u8[1536]) (i u k m : pub u64) : u64 {
  local t : pub u8[12288];
  local c : pub u8[5];
  local v : pub u64[10];
  let s : u64 := r_slot(u, i);
  let y : u64 := 262144 * u;
  let l : u64 := 130;
  if k == 0 {
    bcopy(out[1 :+ 64], hd[128 :+ 64]);
    out[65] := 2;
    c[0] := 83;
    c[3] := hd[384 + u];
    c[4] := hd[384 + i];
    xof cshake out[66 :+ 64] (c[0 :+ 3], sec[y + 118784 + 64 * s :+ 64], hd[128 :+ 64], c[3 :+ 2]);
  } else if k < 3 {
    out[0] := 1;
    if k == 1 { bcopy(out[1 :+ 64], hd[192 :+ 64]); out[65] := 13; l := 66; }
    else {
      let n : u64 := r_common(t, cb, hd, 0, 0);
      j_view(out[1 :+ 64], hd[192 :+ 64], t, t[0 :+ 0], t[0 :+ 0], 8, n, 0);
      out[65] := 16;
      out[66] := m;
      bcopy(out[67 :+ 256 * m], pc[0 :+ 256 * m]);
      l := 67 + 256 * m;
    }
    l := r_vec(out, cb, hd, k - 1, u, l);
    bcopy(out[l :+ 32], sec[y + 94208 + 4096 * k + 32 * s :+ 32]);
    l := l + 32;
  } else {
    out[0] := 3;
    bcopy(out[1 :+ 64], hd[64 :+ 64]);
    out[65] := hd[6];
    out[66] := k - 3;
    bcopy(out[67 :+ 5], cb[10320 * (k - 1) + 8 * (u + 1) :+ 5]);
    j_ld(v, sec[y + 4104 + 30720 * (k - 3) + 80 * s :+ 80]);
    j_pack(out[72 :+ 45], v, P);
    bcopy(out[117 :+ 32], sec[262144 * i + 94208 + 4096 * k + 32 * u :+ 32]);
    l := 149;
  }
  return l;
}
proc r_claim (pub sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local out : pub u8[12288];
  let i : u64 := inp[0];
  let u : u64 := inp[1];
  let k : u64 := inp[2];
  let l : u64 := 0;
  if pub[0] == 1 && i < pub[4] && u < pub[4] && u != i && k < 6 {
    if sec[262144 * i + 256 + 128 * k + u] == 1 && (k == 0 || pub[518] != 0) {
      l := r_plead(out, sec, pub[65536 :+ 51600], pub[0 :+ 512], pub[1024 :+ 1536], i, u, k, pub[518]);
    }
  }
  commit(pub, sec);
  reply(out[0 :+ l]);
  stop;
}

/-- 1 if s lists, in rising order, n items of distinct nonces and then a phase number below 24. -/
proc r_shape (s : pub u8[]) (n : pub u64) : u64 {
  let c : u64 := j_code(s, n);
  let ok : u64 := (1024 <= c) & (c < 1048);
  for k in 0..n {
    let a : u64 := j_code(s, k);
    ok := ok & (a < 1024) & (a < j_code(s, k + 1));
    for u in 0..k { ok := ok & (s[2 * u] & 31 != s[2 * k] & 31); }
  }
  return ok;
}
/-- 1 if the head h and the holders s fit, and the words of w are below q. -/
proc r_fit (h : pub u8[4]) (s w : pub u8[]) : u64 {
  let ok : u64 := (192 < h[1]) & (2 * h[1] < 384 + len(s)) & (h[2] <= 128);
  for k in 0..len(s) {
    ok := ok & (s[k] < h[2]);
    if k != 0 { ok := ok & (s[k - 1] < s[k]); }
  }
  for k in 0..len(w) >> 2 { ok := ok & (load32(w[4 * k :+ 4]) < q); }
  return ok;
}
/-- The number of nonces if the inputs hold a sheet, else 0. -/
proc r_sheet (req seen yp : pub u8[]) : u64 {
  let r : u64 := 0;
  if (len(req) == 36 || len(req) == 38 || len(req) == 40) && len(yp) == 16128 {
    let n : u64 := (len(req) - 34) >> 1;
    let y : u64 := 2732 + 8192 * n;
    if y <= len(seen) && len(seen) <= y + 128 {
      let a : u64 := r_shape(req[32 :+ 2 * n + 2], n);
      let b : u64 := r_fit(seen[2600 :+ 4], seen[y :+ len(seen) - y], seen[2732 :+ 8192 * n]);
      r := n * (a & b & j_valid(yp, 5376, q));
    }
  }
  return r;
}
proc r_head (hd : mut pub u8[512]) (req msg seen : pub u8[]) (n : pub u64) {
  local h : pub u8[16];
  local t : pub u8[64];
  let y : u64 := 2732 + 8192 * n;
  let w : u64 := len(seen) - y;
  let f : u64 := seen[2601] - 192;
  let a : u64 := sel(seen[2600] < 2 * f + 1, 2 * f + 1, seen[2600]);
  let b : u64 := (w + seen[2603] + 1) >> 1;
  hd[0] := 1;
  hd[1] := seen[2600];
  hd[2] := f;
  hd[3] := sel(a < b, b, a);
  hd[4] := w;
  hd[5] := n;
  hd[6] := req[32 + 2 * n];
  bcopy(hd[8 :+ 2 * n + 2], req[32 :+ 2 * n + 2]);
  bcopy(hd[16 :+ 32], req[0 :+ 32]);
  bcopy(hd[64 :+ 64], seen[2604 :+ 64]);
  bcopy(hd[384 :+ w], seen[y :+ w]);
  xof shake256 t (seen[0 :+ 2592]);
  xof shake256 hd[256 :+ 64] (t, msg);
  h[0] := 67;
  h[3] := n + 1;
  xof cshake t (h[0 :+ 3], seen[2668 :+ 64], h[3 :+ 1], req[32 :+ 2 * n + 2], req[0 :+ 32], msg);
  bcopy(hd[128 :+ 64], t);
  h[0] := 66;
  xof cshake hd[192 :+ 64] (h[0 :+ 3], t, h[4 :+ 12]);
}
proc r_open (pub sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  let n : u64 := r_sheet(inp, priv, coins);
  if n != 0 && len(msg) != 0 {
    r_head(pub[0 :+ 512], inp, msg, priv, n);
    pub[512] := 8;
    bcopy(pub[8192 :+ 2592], priv[0 :+ 2592]);
    bcopy(pub[12288 :+ 8192 * n], priv[2732 :+ 8192 * n]);
    bcopy(pub[40960 :+ 16128], coins);
    for i in 0..pub[4] { sec[262144 * i] := 1; }
  }
  commit(pub, sec);
  reply(inp[0 :+ 0]);
  stop;
}
end Threshold.JCode
