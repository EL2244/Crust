import MoulinProg.OPartsCode
/-! The online phase. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc j_code (s : pub u8[]) (k : pub u64) : u64 { return s[2 * k] + 256 * s[2 * k + 1]; }
/-- 1 if inp lists, in rising order, 1 to 3 unused items of distinct nonces and then an unused phase number. -/
proc j_fresh (pub inp : pub u8[]) : u64 {
  let ok : u64 := 0;
  if 4 <= len(inp) && len(inp) <= 8 && len(inp) & 1 == 0 {
    let n : u64 := (len(inp) >> 1) - 1;
    ok := 1024 <= j_code(inp, n);
    for k in 0..n + 1 {
      let c : u64 := j_code(inp, k);
      if c < 1056 { ok := ok & (pub[13312 + c] == 1); } else { ok := 0; }
      if k < n {
        ok := ok & (c < 1024) & (c < j_code(inp, k + 1));
        for u in 0..k { ok := ok & (inp[2 * u] & 31 != inp[2 * k] & 31); }
      }
    }
  }
  return ok;
}
/-- A new entry in the table of phases. -/
proc j_oopen (pub : mut pub u8[]) (inp : pub u8[]) (mu th : pub u8[64]) {
  let e : u64 := 14592 + 256 * pub[6571];
  let n : u64 := (len(inp) >> 1) - 1;
  let p : u64 := inp[2 * n];
  pub[e] := 1;
  pub[e + 1] := 0;
  pub[e + 2] := n;
  pub[e + 3] := p;
  bcopy(pub[e + 8 :+ len(inp)], inp);
  for k in 0..n { pub[e + 24 + k] := inp[2 * k] & 31; pub[e + 28 + k] := pub[14368 + 3 * p + k]; }
  bcopy(pub[e + 72 :+ 64], mu);
  bcopy(pub[e + 136 :+ 64], th);
  for k in 0..n + 1 { pub[13312 + j_code(inp, k)] := 2; }
  pub[6571] := pub[6571] + 1;
}
/-- The share of the late coin of phase number p, packed. -/
proc j_seed (b : mut sec u8[45]) (sx : sec u8[]) (hd : pub u8[608]) (p : pub u64) {
  local v : sec u64[10];
  j_ld(v, sx[j_extat(hd, p) :+ 80]);
  j_pack(b, v, P);
}
/-- The first message at o, sealed on th; its sum goes to y. The result is its length. -/
proc j_form1 (sx : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[75040]) (th next : pub u8[64]) (p y o : pub u64) : u64 {
  local b : sec u8[45];
  local sk : sec u8[48];
  local nm : pub u8[1];
  let x : u64 := o + 48 * (hd[7] - 1);
  nm[0] := 13;
  j_seed(b, sx, hd, p);
  bzero(sx[x :+ 48]);
  bcopy(sx[x + 48 :+ 45], b);
  let z : u64 := j_otags(sx, ks, hd, next, nm, hd[7], 10, 0, 0, x + 48, x, x + 93);
  j_seal(sx, sk, ks, hd, th, 0, hd[7], hd[7] - 1, 2, 0, o, z - x);
  bcopy(sx[y :+ 48], sk);
  return z - o;
}
proc j_begin (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local ks : sec u8[75040];
  local tr : pub u8[64];
  local mu : pub u8[64];
  local th : pub u8[64];
  local next : pub u8[64];
  local h : pub u8[16];
  if len(pub) == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if pub[0] != 4 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if j_fresh(pub, inp) == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if len(msg) != 0 { if msg[0] == 255 { commit(pub, sec); reply(inp[0 :+ 0]); stop; } }
  let v : u8 := reveal(sec[1184]);
  if v == 0 { pub[0] := 6; bzero(sec); commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  bcopy(hd, pub[6560 :+ 608]);
  bcopy(ks, sec[0 :+ 75040]);
  xof shake256 tr (pub[1 :+ 1952]);
  xof shake256 mu (tr, msg);
  h[0] := 67;
  h[3] := len(inp) >> 1;
  xof cshake th (h[0 :+ 3], hd[544 :+ 64], h[3 :+ 1], inp, msg);
  h[0] := 66;
  xof cshake next (h[0 :+ 3], th, h[4 :+ 12]);
  let o : u64 := load64(hd[288 :+ 8]);
  let l : u64 := j_form1(sec[75040 :+ len(sec) - 75040], hd, ks, th, next, inp[len(inp) - 2], j_hold(hd) + 64 * pub[6571], o);
  j_oopen(pub, inp, mu, next);
  let w : u64 := 104704 + load64(hd[272 :+ 8]);
  reveal pub[w :+ l] := sec[75040 + o :+ l];
  commit(pub, sec);
  reply(pub[w :+ l]);
  stop;
}

/-- The name of the tags on the message of round r, with the m challenges at d. The result is its length. -/
proc j_name (nm : mut pub u8[1538]) (pub : pub u8[]) (r m d : pub u64) : u64 {
  let l : u64 := 1;
  if r == 2 {
    nm[0] := 16;
    nm[1] := m;
    bcopy(nm[2 :+ 256 * m], pub[d :+ 256 * m]);
    l := 2 + 256 * m;
  } else { nm[0] := 13; }
  return l;
}
/-- The byte c, five bytes for each of the values x, and a last byte. -/
proc j_six (b : mut u8[52]) (x : u64[10]) (c : pub u64) {
  b[0] := c;
  for k in 0..10 { for i in 0..5 { b[1 + 5 * k + i] := low8(x[k] >> (8 * i)); } }
}
/-- w~ + 512 for the commitment s and the late shift with the bits d. -/
proc j_shifted (w : mut pub u16[1536]) (A : pub u32[7680]) (s : pub u8[6144]) (d : pub u8[64]) {
  local y : pub u32[2816];
  local u : pub u32[1536];
  for n in 0..512 { y[512 + n] := (d[n >> 3] >> (n & 7)) & 1; }
  j_ldq(y[1280 :+ 1536], s);
  abar(u, A, y);
  for n in 0..1536 { w[n] := rd14(u[n]) + 512; }
}
/-- Late shifts and selection for the places of entry e on the late coin a. The pairs go to d; the result is 1 if each place has one. -/
proc j_picks (pub : mut pub u8[]) (a : pub u64[10]) (e d : pub u64) : u64 {
  local A : pub u32[7680];
  local t : pub u16[9216];
  local w : pub u16[1536];
  local c : pub u8[512];
  local mu : pub u8[64];
  local b : pub u8[52];
  local y : pub u8[64];
  expandA(A, pub[1 :+ _]);
  offsets(t, A);
  bcopy(mu, pub[e + 72 :+ 64]);
  j_six(b, a, 255);
  let ok : u64 := 1;
  for k in 0..3 {
    if k < pub[e + 2] {
      b[51] := k;
      xof shake256 y (b);
      j_shifted(w, A, pub[127264 + 6144 * pub[e + 24 + k] :+ _], y);
      let got : u64 := j_pick(c, t, w, mu);
      if got == 0 { ok := 0; }
      bcopy(pub[d + 512 * k :+ 512], c);
    }
  }
  return ok;
}
/-- The tests after Auth on the reply x to round r, with the opened values in a. 0: a test fails; 1: a message follows; 2: the phase ends. -/
proc j_tests (pub : mut pub u8[]) (a : mut pub u64[10]) (hd : pub u8[608]) (x : pub u8[]) (ix : pub u64[1288]) (e d r np : pub u64) : u64 {
  local no : pub u64[1];
  let ok : u64 := j_fits(a[0 :+ np], no, x, ix, hd, 8, 0, hd[7], 0, 0, 0, 0, 0, hd[3], 0, P);
  if ok == 1 && r == 1 {
    let got : u64 := j_picks(pub, a, e, d);
    ok := 2 - got;
  }
  return ok;
}
/-- Round 2: the shares of v. -/
proc j_formv (sx : mut sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (ks : sec u8[75040]) (e d o : pub u64) {
  local v : sec u64[6];
  local u : sec u64[384];
  local w : pub u64[384];
  local cc : pub u16[128];
  let m : u64 := 2 * pub[e + 2];
  j_ld(u[256 :+ 128], ks[68896 :+ 1024]);
  for k in 0..m {
    j_auto(cc, pub[d + 256 * k :+ _], 1);
    for j in 0..256 { w[j] := (pub[d + 256 * k + j] & 1) + (pub[d + 256 * k + j] >> 7) * 16291530647; }
    for j in 0..128 { w[256 + j] := j_sub(sel(j == 0, 1, 2) * cc[j], sel(j == 0, 256, 512), P); }
    j_vup(w, P);
    j_ld(u[0 :+ 256], sx[53248 + 27712 * pub[e + 24 + (k >> 1)] :+ 2048]);
    v[k] := j_sub(load64(sx[j_kitat(hd) + 1968 * pub[e + 28 + (k >> 1)] + 984 * (k & 1) :+ 8]), j_dot(w, u, 0, 1, P), P);
  }
  j_pack(sx[o :+ j_bytes(m, P)], v[0 :+ m], P);
}
/-- 1 if the opened v admits cell j. -/
proc j_admits (v j : pub u64) : u64 {
  let lo : u64 := j << 27;
  let hi : u64 := sel(j < 121, lo + 134217728, P);
  let up : u64 := (v + P - lo) % P;
  let dn : u64 := (v + P + 1 - hi) % P;
  return (2657569003 <= dn) & (dn <= up) & (up < 9000416779);
}
/-- The share of the bit of one side, from the cells at y. -/
proc j_cellsum (sx : sec u8[]) (v y : pub u64) : u64 {
  let s : u64 := 0;
  for j in 0..122 { if j_admits(v, j) == 1 { s := j_add(s, load64(sx[y + 8 * j :+ 8]), P); } }
  return s;
}
/-- The shares of nu, times the own weight and the scale. -/
proc j_nu (nu : mut sec u64[6]) (sx : sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (a : pub u64[10]) (e : pub u64) {
  let w : u64 := j_wt(hd, hd[7], P);
  let s : u64 := 1;
  for k in 0..3 {
    let b : u64 := 0;
    if k < pub[e + 2] {
      let y : u64 := j_kitat(hd) + 1968 * pub[e + 28 + k];
      b := j_sub(j_cellsum(sx, a[2 * k], y + 8), j_cellsum(sx, a[2 * k + 1], y + 992), P);
    }
    nu[2 * k] := j_up(j_montp(j_sub(s, b, P), w), P);
    nu[2 * k + 1] := j_up(j_montp(j_add(s, b, P), w), P);
    s := j_add(s, j_mul(b, sel(k == 0, 3, 9), P), P);
  }
}
/-- The keys of phase number p. -/
proc j_keys (xi : mut sec u64[60]) (hd : pub u8[608]) (ks : sec u8[75040]) (p : pub u64) {
  local t : pub u8[67];
  local v : sec u64[512];
  let me : u8 := hd[2];
  bcopy(t[0 :+ 64], hd[480 :+ 64]);
  j_zero(xi);
  for k in 0..128 {
    if k < hd[7] {
      let j : u8 := hd[16 + k];
      if j != me {
        t[64] := sel(me < j, me, j);
        t[65] := sel(me < j, j, me);
        j_draw(v, ks[1312 + 64 * j :+ 64], t, 75, P, sel(me < j, 527, 1039) + 16 * p);
        j_vadd(xi, v[0 :+ 60], P);
      }
    }
  }
}
/-- The terms of phase number p, packed at o. -/
proc j_chalIx (sx : mut sec u8[]) (nu : sec u64[6]) (xi : sec u64[60]) (hd : pub u8[608]) (ks : sec u8[75040]) (p o : pub u64) {
  local v : sec u64[7680];
  let c : u64 := 60 * hd[7];
  j_ld(v[0 :+ c], sx[j_extat(hd, p) + 80 :+ 8 * c]);
  for i in 0..c { v[i] := j_montp(v[i], nu[i % 60 / 10]); }
  for b in 0..15 { if 512 * b < c { j_pad(v[512 * b :+ _], hd, ks, 37, hd[7], P, 16 * p + b); } }
  j_vadd(v[60 * hd[10] :+ 60], xi, P);
  j_pack(sx[o :+ 270 * hd[7]], v[0 :+ c], P);
}
/-- 32 zero bytes and the share u under the stream of the key x. -/
proc j_encResp (s : mut sec u8[3872]) (u : sec u64[1280]) (x : sec u64[10]) {
  local b : sec u8[52];
  local y : sec u8[64];
  bzero(s[0 :+ 32]);
  j_pack(s[32 :+ 3840], u, q);
  j_six(b, x, 254);
  for c in 0..61 {
    b[51] := c;
    xof shake256 y (b);
    for i in 0..sel(c < 60, 64, 32) { s[64 * c + i] := s[64 * c + i] ^ y[i]; }
  }
}
/-- The encrypted responses of entry e from o on. The result is their end. -/
proc j_encResps (sx : mut sec u8[]) (xi : sec u64[60]) (pub : pub u8[]) (hd : pub u8[608]) (ks : sec u8[75040]) (e d o : pub u64) : u64 {
  local s : sec u32[1280];
  local y : sec u32[1280];
  local v : sec u32[1280];
  local u : sec u64[1280];
  local c : pub u32[256];
  j_ldq(s, ks[69920 :+ 5120]);
  ntts(s);
  let l : u64 := o;
  for k in 0..6 {
    if k < 2 * pub[e + 2] {
      if (hd[10] + (hd[7] - 1) * ((6 * pub[e + 3] + k) * (hd[3] + 1))) % hd[7] <= hd[3] {
        Code.widen(c, pub[d + 256 * k :+ _]);
        ntt(c);
        cmul(v, s, c);
        j_ldq(y, sx[30720 + 27712 * hd[5] + 11264 * pub[e + 24 + (k >> 1)] :+ 5120]);
        vadd(v, y);
        j_widen(u, v);
        j_encResp(sx[l :+ _], u, xi[10 * k :+ _]);
        l := l + 3872;
      }
    }
  }
  return l;
}
/-- Nonce a is erased; the kits and the uniform values of entry e; all that entry e holds. -/
proc j_burn (sx : mut sec u8[]) (hd : pub u8[608]) (a : pub u64) {
  bzero(sx[53248 + 27712 * a :+ 2048]);
  bzero(sx[30720 + 27712 * hd[5] + 11264 * a :+ 5120]);
}
proc j_spent (sx : mut sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (e : pub u64) {
  for k in 0..pub[e + 2] { bzero(sx[j_kitat(hd) + 1968 * pub[e + 28 + k] :+ 1968]); }
  bzero(sx[j_extat(hd, pub[e + 3]) :+ 80 + 480 * hd[7]]);
}
proc j_erase (sx : mut sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (e : pub u64) {
  j_spent(sx, pub, hd, e);
  for k in 0..pub[e + 2] { j_burn(sx, hd, pub[e + 24 + k]); }
}
/-- The message of round r + 1 at o. The result is its length. -/
proc j_form3 (sx : mut sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (ks : sec u8[75040]) (th : pub u8[64]) (a : pub u64[10])
    (e d r o : pub u64) : u64 {
  local nm : pub u8[1538];
  local nu : sec u64[6];
  local xi : sec u64[60];
  let n : u64 := 2 * pub[e + 2];
  let y : u64 := 0;
  if r == 1 {
    j_formv(sx, pub, hd, ks, e, d, o);
    let c : u64 := j_name(nm, pub, 2, n, d);
    y := j_otags(sx, ks, hd, th, nm[0 :+ c], hd[7], n, 0, 0, o, o, o + j_bytes(n, P));
  } else {
    j_nu(nu, sx, pub, hd, a, e);
    j_keys(xi, hd, ks, pub[e + 3]);
    j_chalIx(sx, nu, xi, hd, ks, pub[e + 3], o);
    y := j_encResps(sx, xi, pub, hd, ks, e, d, o + 270 * hd[7]);
    j_spent(sx, pub, hd, e);
  }
  return y - o;
}
/-- 1 if the own entry stands in the reply x, and in round 1 the sum that was kept at y. -/
proc j_mine (sx : sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (x : pub u8[]) (ix : pub u64[1288]) (e d r y : pub u64) : u64 {
  local v : sec u64[10];
  local u : pub u64[10];
  let ok : u64 := 0;
  if r == 1 {
    j_ld(v, sx[j_extat(hd, pub[e + 3]) :+ 80]);
    j_unpack(u, x[ix[8 + hd[2]] :+ 45], P);
    ok := j_same(v, u) & same(sx[y :+ 48], x[ix[5] :+ 48]);
  } else { ok := same(pub[d + 1536 :+ 9 * pub[e + 2]], x[ix[8 + hd[2]] :+ 9 * pub[e + 2]]); }
  return ok;
}
proc j_phase (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local ks : sec u8[75040];
  local pl : pub u64[2320];
  local ix : pub u64[1288];
  local nm : pub u8[1538];
  local th : pub u8[64];
  local a : pub u64[10];
  local j : pub u8[1];
  if len(pub) == 0 || len(inp) == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if pub[0] != 4 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if pub[6571] <= inp[0] { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let e : u64 := 14592 + 256 * inp[0];
  if pub[e + 1] != 0 || pub[e] == 3 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  bcopy(hd, pub[6560 :+ 608]);
  let r : u64 := pub[e];
  let d : u64 := 22784 + 2048 * inp[0];
  let np : u64 := sel(r == 1, 10, 2 * pub[e + 2]);
  j_form(pl, hd, 0, hd[7], np, 0, 16, sel(r == 1, 48, 0), 0);
  let fine : u64 := j_read(ix, pl, inp[1 :+ len(inp) - 1]);
  if fine == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  bcopy(ks, sec[0 :+ 75040]);
  let c : u64 := j_name(nm, pub, r, 2 * pub[e + 2], d);
  let bad : u64 := j_checks(ks, pub[e + 136 :+ _], nm[0 :+ c], inp[1 :+ len(inp) - 1], ix, pl, hd[2], 0);
  let own : u64 := j_mine(sec[75040 :+ len(sec) - 75040], pub, hd, inp[1 :+ len(inp) - 1], ix, e, d, r, j_hold(hd) + 64 * inp[0]);
  j_view(th, pub[e + 136 :+ _], inp[1 :+ len(inp) - 1], inp[0 :+ 0], inp[0 :+ 0], 8, ix[4], 0);
  let ok : u64 := j_tests(pub, a, hd, inp[1 :+ len(inp) - 1], ix, e, d, r, np);
  let live : u64 := ks[1184] & own;
  let good : u64 := live & (bad == 256);
  let v : u64 := reveal(sel(live ^ good, 2 + bad, good & (ok == 1)));
  let o : u64 := load64(hd[288 :+ 8]);
  if v == 1 {
    let l : u64 := j_form3(sec[75040 :+ len(sec) - 75040], pub, hd, ks, th, a, e, d, r, o);
    let w : u64 := 104704 + load64(hd[272 :+ 8]);
    reveal pub[w :+ l] := sec[75040 + o :+ l];
    if r == 1 { j_move(pub, d + 1536, w, 9 * pub[e + 2]); bcopy(pub[e + 136 :+ 64], th); }
    pub[e] := r + 1;
    commit(pub, sec);
    reply(pub[w :+ l]);
    stop;
  }
  if v == 0 && ok == 2 {
    sec[1184] := good;
    j_erase(sec[75040 :+ len(sec) - 75040], pub, hd, e);
    pub[e + 1] := 1;
    commit(pub, sec);
    reply(inp[0 :+ 0]);
    stop;
  }
  pub[0] := 6;
  bzero(sec);
  if v == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  j[0] := low8(v - 2);
  commit(pub, sec);
  reply(j);
  stop;
}

/-- The nonces of entry e after place j return under their next items; the others are erased. -/
proc j_return (pub : mut pub u8[]) (sx : mut sec u8[]) (hd : pub u8[608]) (e j : pub u64) {
  for k in 0..pub[e + 2] {
    let c : u64 := j_code(pub[e + 8 :+ 10], k) + 32;
    let back : u64 := 0;
    if j < k && c < 1024 { back := pub[13312 + c] == 0; }
    if back == 1 { pub[13312 + c] := 1; } else { j_burn(sx, hd, pub[e + 24 + k]); }
  }
}
proc j_free (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local ks : sec u8[75040];
  local xi : sec u64[60];
  local x : pub u64[10];
  if len(pub) == 0 || len(inp) != 47 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if pub[0] != 4 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if pub[6571] <= inp[0] { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let e : u64 := 14592 + 256 * inp[0];
  if pub[e + 1] != 0 || j_okp(inp[2 :+ 45], 10, 0, P) == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  bcopy(hd, pub[6560 :+ 608]);
  if 2 * pub[e + 2] <= inp[1] {
    j_erase(sec[75040 :+ len(sec) - 75040], pub, hd, e);
    pub[e + 1] := 1;
    commit(pub, sec);
    reply(inp[0 :+ 0]);
    stop;
  }
  if pub[e] != 3 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  bcopy(ks, sec[0 :+ 75040]);
  j_unpack(x, inp[2 :+ 45], P);
  j_keys(xi, hd, ks, pub[e + 3]);
  let v : u64 := reveal(ks[1184] & j_same(xi[10 * inp[1] :+ 10], x));
  if v == 0 { pub[0] := 6; bzero(sec); commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  j_return(pub, sec[75040 :+ len(sec) - 75040], hd, e, inp[1] >> 1);
  pub[e + 1] := 1;
  commit(pub, sec);
  reply(inp[0 :+ 0]);
  stop;
}
end Threshold.JCode
