import MoulinProg.ORowCode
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
      if c < 1056 { ok := ok & (pub[17408 + c] == 1); } else { ok := 0; }
      if k < n {
        ok := ok & (c < 1024) & (c < j_code(inp, k + 1));
        for u in 0..k { ok := ok & (inp[2 * u] & 31 != inp[2 * k] & 31); }
      }
    }
  }
  return ok;
}
/-- A new entry in the table of phases. -/
proc j_oopen (pub : mut pub u8[]) (inp : pub u8[]) (mu th one : pub u8[64]) (ms : pub u8[32]) {
  let e : u64 := 18688 + 256 * pub[8747];
  let n : u64 := (len(inp) >> 1) - 1;
  let p : u64 := inp[2 * n];
  pub[e] := 1;
  pub[e + 1] := 0;
  pub[e + 2] := n;
  pub[e + 3] := p;
  bcopy(pub[e + 8 :+ len(inp)], inp);
  for k in 0..n { pub[e + 24 + k] := inp[2 * k] & 31; pub[e + 28 + k] := pub[18464 + 3 * p + k]; }
  bcopy(pub[e + 72 :+ 64], mu);
  bcopy(pub[e + 136 :+ 64], th);
  bcopy(pub[e + 200 :+ 32], ms);
  bcopy(pub[28480 + 2048 * pub[8747] :+ 64], one);
  for k in 0..n + 1 { pub[17408 + j_code(inp, k)] := 2; }
  pub[8747] := pub[8747] + 1;
  pub[18560 + p] := pub[8747];
}
/-- The share of the late coin of phase number p, packed. -/
proc j_seed (b : mut sec u8[45]) (sx : sec u8[]) (hd : pub u8[608]) (p : pub u64) {
  local v : sec u64[10];
  j_ld(v, sx[j_extat(hd, p) :+ 80]);
  j_pack(b, v, P);
}
/-- View tags for all other holders from o on; sk becomes the sum of the tags that are expected from those in u. -/
proc j_sealu (sx : mut sec u8[]) (sk : mut sec u8[64]) (ks : sec u8[85672]) (hd : pub u8[608]) (y : pub u8[64]) (u : pub u8[16]) (o : pub u64) {
  local t : sec u8[64];
  bzero(sk);
  let c : u64 := 0;
  for k in 0..128 {
    if k < hd[7] {
      let j : u64 := hd[16 + k];
      if j != hd[2] {
        j_vtag(t, ks[1704 + 64 * j :+ 64], y, hd[2], j, 2);
        bcopy(sx[o + 64 * c :+ 64], t);
        if j_bit(u, j) == 1 {
          j_vtag(t, ks[1704 + 64 * j :+ 64], y, j, hd[2], 2);
          for i in 0..64 { sk[i] := sk[i] ^ t[i]; }
        }
        c := c + 1;
      }
    }
  }
}
/-- The first message at o, sealed on th; its sum goes to y. The result is its length. -/
proc j_form1 (sx : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[85672]) (th next : pub u8[64]) (u : pub u8[16]) (p y o : pub u64) : u64 {
  local b : sec u8[45];
  local sk : sec u8[64];
  local nm : pub u8[1];
  let x : u64 := o + 64 * (hd[7] - 1);
  nm[0] := 13;
  j_seed(b, sx, hd, p);
  bzero(sx[x :+ 64]);
  bcopy(sx[x + 64 :+ 45], b);
  let z : u64 := j_otags(sx, ks, hd, next, nm, hd[7], 10, 0, 0, x + 64, x, x + 109);
  j_sealu(sx, sk, ks, hd, th, u, o);
  j_cover(sx, sk, th, hd[2], 2, x, z - x);
  bcopy(sx[y :+ 64], sk);
  return z - o;
}
/-- 1 if the request passes all public tests; own is the bit that the second mask must hold for this place. -/
proc j_takes (pub inp msg : pub u8[]) (own : pub u64) : u64 {
  let ok : u64 := 0;
  if len(pub) != 0 && 32 <= len(inp) {
    if pub[0] == 4 {
      ok := j_fresh(pub, inp[32 :+ len(inp) - 32]) & j_inside(pub[8736 :+ 608], inp[0 :+ 16]) & j_inside(pub[8736 :+ 608], inp[16 :+ 16]);
      ok := ok & j_broad(pub[8736 :+ 608], inp[0 :+ 16], inp[16 :+ 16]) & (j_bit(inp[16 :+ 16], pub[8738]) == own);
      if len(msg) != 0 { ok := ok & (msg[0] != 255); } else { ok := 0; }
    }
  }
  return ok;
}
/-- The phase is entered, and its first message turns public. The result is its length. -/
proc j_start (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) : u64 {
  local hd : pub u8[608];
  local ks : sec u8[85672];
  local tr : pub u8[64];
  local mu : pub u8[64];
  local th : pub u8[64];
  local next : pub u8[64];
  local h : pub u8[16];
  bcopy(hd, pub[8736 :+ 608]);
  bcopy(ks, sec[0 :+ 85672]);
  xof shake256 tr (pub[1 :+ 2592]);
  xof shake256 mu (tr, msg);
  h[0] := 67;
  h[3] := (len(inp) - 32) >> 1;
  xof cshake th (h[0 :+ 3], hd[544 :+ 64], h[3 :+ 1], inp[32 :+ len(inp) - 32], inp[0 :+ 32], msg);
  h[0] := 66;
  xof cshake next (h[0 :+ 3], th, h[4 :+ 12]);
  let o : u64 := load64(hd[288 :+ 8]);
  let l : u64 := j_form1(sec[85672 :+ len(sec) - 85672], hd, ks, th, next, inp[0 :+ 16], inp[len(inp) - 2], j_hold(hd) + 64 * pub[8747], o);
  j_oopen(pub, inp[32 :+ len(inp) - 32], mu, next, th, inp[0 :+ 32]);
  let w : u64 := 108800 + load64(hd[272 :+ 8]);
  reveal pub[w :+ l] := sec[85672 + o :+ l];
  return l;
}
proc j_begin (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  if j_takes(pub, inp, msg, 1) == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let v : u8 := reveal(sec[1568]);
  if v == 0 { pub[0] := 6; bzero(sec); commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let l : u64 := j_start(pub, sec, inp, msg);
  let w : u64 := 108800 + load64(pub[9008 :+ 8]);
  commit(pub, sec);
  reply(pub[w :+ l]);
  stop;
}
proc j_assist (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  if j_takes(pub, inp, msg, 0) == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let v : u8 := reveal(sec[1568]);
  if v == 0 { pub[0] := 6; bzero(sec); commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let l : u64 := j_start(pub, sec, inp, msg);
  let w : u64 := 108800 + load64(pub[9008 :+ 8]);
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
/-- w~ + 512 for the commitment s and the late shift with the bits d. -/
proc j_shifted (w : mut pub u16[2048]) (A : pub u32[14336]) (s : pub u8[8192]) (d : pub u8[64]) {
  local y : pub u32[3840];
  local u : pub u32[2048];
  for n in 0..512 { y[512 + n] := (d[n >> 3] >> (n & 7)) & 1; }
  j_ldq(y[1792 :+ 2048], s);
  abar(u, A, y);
  for n in 0..2048 { w[n] := rd14(u[n]) + 512; }
}
/-- Late shifts and selection for the places of entry e on the late coin a. The pairs go to d; the result is 1 if each place has one. -/
proc j_picks (pub : mut pub u8[]) (a : pub u64[10]) (e d : pub u64) : u64 {
  local A : pub u32[14336];
  local t : pub u16[12288];
  local w : pub u16[2048];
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
      j_shifted(w, A, pub[139552 + 8192 * pub[e + 24 + k] :+ _], y);
      let got : u64 := j_pick(c, t, w, mu);
      if got == 0 { ok := 0; }
      bcopy(pub[d + 512 * k :+ 512], c);
    }
  }
  return ok;
}
/-- Round 2: the shares of v. -/
proc j_formv (sx : mut sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (ks : sec u8[85672]) (e d o : pub u64) {
  local v : sec u64[6];
  local u : sec u64[384];
  local w : pub u64[384];
  local cc : pub u16[128];
  let m : u64 := 2 * pub[e + 2];
  j_ld(u[256 :+ 128], ks[77480 :+ 1024]);
  for k in 0..m {
    j_auto(cc, pub[d + 256 * k :+ _], 1);
    for j in 0..256 { w[j] := (pub[d + 256 * k + j] & 1) + (pub[d + 256 * k + j] >> 7) * 16291530647; }
    for j in 0..128 { w[256 + j] := j_sub(sel(j == 0, 1, 2) * cc[j], sel(j == 0, 256, 512), P); }
    j_vup(w, P);
    j_ld(u[0 :+ 256], sx[69632 + 35904 * pub[e + 24 + (k >> 1)] :+ 2048]);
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
  return (2149932420 <= dn) & (dn <= up) & (up < 7385635176);
}
/-- The share of the bit of one side, from the cells at y. -/
proc j_cellsum (sx : sec u8[]) (v y : pub u64) : u64 {
  let s : u64 := 0;
  for j in 0..122 { if j_admits(v, j) == 1 { s := j_add(s, load64(sx[y + 8 * j :+ 8]), P); } }
  return s;
}
/-- The share of b_k. -/
proc j_share (sx : sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (a : pub u64[10]) (e k : pub u64) : u64 {
  let y : u64 := j_kitat(hd) + 1968 * pub[e + 28 + k];
  return j_sub(j_cellsum(sx, a[2 * k], y + 8), j_cellsum(sx, a[2 * k + 1], y + 992), P);
}
/-- The parts of entry e from o on, the later ones under their keys; xi takes the sums for the keys. The result is their end. -/
proc j_pieces (sx : mut sec u8[]) (xi : mut sec u64[60]) (pub : pub u8[]) (hd : pub u8[608]) (ks : sec u8[85672]) (z : pub u64[10])
    (e o : pub u64) : u64 {
  local a : sec u64[7680];
  local b : sec u64[7680];
  local v : sec u64[3791];
  local key : sec u64[10];
  local x : pub u64[128];
  let g : u64 := hd[7] - 1;
  let f : u64 := hd[3];
  let c : u64 := 11 + 30 * (g - f);
  let m : u64 := j_bytes(c, P);
  j_owns(a, x, hd, ks, pub[e + 3]);
  j_fars(b, hd, ks, pub[e + 3]);
  j_copy(xi, a[0 :+ 60]);
  j_rests(a, b[60 * g :+ 60], x, hd[2] + 1, g, f, 0, pub[e + 2]);
  j_rests(a, b[60 * g :+ 60], x, hd[2] + 1, g, 2 * f, 10, pub[e + 2]);
  let y : u64 := o;
  for j in 0..3 {
    if j < pub[e + 2] {
      j_part(v, a, b, j_share(sx, pub, hd, z, e, j), g, f, j);
      if j == 0 { j_pack(sx[y :+ m], v[0 :+ c], P); y := y + m; }
      else {
        bzero(sx[y :+ 64]);
        j_pack(sx[y + 64 :+ m], v[0 :+ c], P);
        j_key(key, xi, j - 1, 2);
        j_shut(sx[y :+ 64 + m], key, 250 - 2 * j);
        y := y + 64 + m;
      }
    }
  }
  return y;
}
/-- The encrypted responses of entry e from o on: whole for the bits of lk, else their heads if heads = 1. The result is their end. -/
proc j_encResps (sx : mut sec u8[]) (xi : sec u64[60]) (pub : pub u8[]) (hd : pub u8[608]) (ks : sec u8[85672]) (e d o lk heads : pub u64) : u64 {
  local s : sec u32[1792];
  local y : sec u32[1792];
  local v : sec u32[1792];
  local u : sec u64[1792];
  local key : sec u64[10];
  local c : pub u32[256];
  j_ldq(s, ks[78504 :+ 7168]);
  ntts(s);
  let l : u64 := o;
  for k in 0..6 {
    if k < 2 * pub[e + 2] {
      let m : u64 := 64 * heads;
      if (lk >> k) & 1 == 1 {
        Code.widen(c, pub[d + 256 * k :+ _]);
        ntt(c);
        cmul(v, s, c);
        j_ldq(y, sx[38912 + 35904 * hd[5] + 15360 * pub[e + 24 + (k >> 1)] :+ 7168]);
        vadd(v, y);
        j_widen(u, v);
        j_pack(sx[l + 64 :+ 5376], u, q);
        m := 5440;
      }
      bzero(sx[l :+ 64]);
      j_key(key, xi, k >> 1, k & 1);
      j_shut(sx[l :+ m], key, 254 - k);
      l := l + m;
    }
  }
  return l;
}
/-- Nonce a is erased; the kits and the late coin of entry e; all that entry e holds. -/
proc j_burn (sx : mut sec u8[]) (hd : pub u8[608]) (a : pub u64) {
  bzero(sx[69632 + 35904 * a :+ 2048]);
  bzero(sx[38912 + 35904 * hd[5] + 15360 * a :+ 7168]);
}
proc j_spent (sx : mut sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (e : pub u64) {
  for k in 0..pub[e + 2] { bzero(sx[j_kitat(hd) + 1968 * pub[e + 28 + k] :+ 1968]); }
  bzero(sx[j_extat(hd, pub[e + 3]) :+ 80]);
}
proc j_erase (sx : mut sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (e : pub u64) {
  j_spent(sx, pub, hd, e);
  for k in 0..pub[e + 2] { j_burn(sx, hd, pub[e + 24 + k]); }
}
/-- The message of round r + 1 at o. The result is its length. -/
proc j_form3 (sx : mut sec u8[]) (pub : pub u8[]) (hd : pub u8[608]) (ks : sec u8[85672]) (th : pub u8[64]) (a : pub u64[10])
    (e d r o lk : pub u64) : u64 {
  local nm : pub u8[1538];
  local xi : sec u64[60];
  let n : u64 := 2 * pub[e + 2];
  let y : u64 := 0;
  if r == 1 {
    j_formv(sx, pub, hd, ks, e, d, o);
    let c : u64 := j_name(nm, pub, 2, n, d);
    y := j_otags(sx, ks, hd, th, nm[0 :+ c], hd[7], n, 0, 0, o, o, o + j_bytes(n, P));
  } else {
    y := j_pieces(sx, xi, pub, hd, ks, a, e, o);
    y := j_encResps(sx, xi, pub, hd, ks, e, d, y, lk, 1);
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
    ok := j_same(v, u) & same(sx[y :+ 64], x[ix[5] :+ 64]);
  } else { ok := same(pub[d + 1536 :+ 9 * pub[e + 2]], x[ix[8 + hd[2]] :+ 9 * pub[e + 2]]); }
  return ok;
}
/-- The number of valid tags on the entries of the list. -/
proc j_tally (ks : sec u8[85672]) (th : pub u8[64]) (nm inp : pub u8[]) (ix : pub u64[1288]) (pl : pub u64[2320]) (me np : pub u64) : u64 {
  local t : sec u8[32];
  let r : u64 := 0;
  for j in 0..128 {
    if pl[2064 + j] != 0 {
      j_tag(t, ks[1704 + 64 * j :+ 64], th, nm, inp[ix[8 + j] :+ j_lenp(np)], j, me, np, 0);
      r := r + same(t, inp[ix[1032 + j] :+ 32]);
    }
  }
  return r;
}
/-- The verdict on the reply x to message r of entry number t, with the opened values in a. -/
proc j_counted (a : mut pub u64[10]) (pub : pub u8[]) (sx : sec u8[]) (hd : pub u8[608]) (ks : sec u8[85672]) (x : pub u8[])
    (ix : pub u64[1288]) (pl : pub u64[2320]) (t r np : pub u64) : u64 {
  local nm : pub u8[1538];
  local no : pub u64[1];
  let e : u64 := 18688 + 256 * t;
  let d : u64 := 26880 + 2048 * t;
  let c : u64 := j_name(nm, pub, r, np, d);
  let n : u64 := j_tally(ks, pub[e + 136 :+ _], nm[0 :+ c], x, ix, pl, hd[2], np);
  let own : u64 := j_mine(sx, pub, hd, x, ix, e, d, r, j_hold(hd) + 64 * t);
  let fit : u64 := j_fits(a[0 :+ np], no, x, ix, hd, 8, 0, hd[7], 0, 0, 0, 0, 0, hd[3], 0, P);
  return own & fit & (2 * hd[3] <= n);
}
/-- The reply x to message r of entry number t. The result is the length of the next message, or 0. -/
proc j_reply (pub : mut pub u8[]) (sec : mut sec u8[]) (hd : pub u8[608]) (x : pub u8[]) (t r lk : pub u64) : u64 {
  local ks : sec u8[85672];
  local pl : pub u64[2320];
  local ix : pub u64[1288];
  local th : pub u8[64];
  local a : pub u64[10];
  let e : u64 := 18688 + 256 * t;
  let d : u64 := 26880 + 2048 * t;
  let np : u64 := sel(r == 1, 10, 2 * pub[e + 2]);
  let l : u64 := 0;
  j_form(pl, hd, 0, hd[7], np, 0, 16, sel(r == 1, 64, 0), 0);
  let go : u64 := j_read(ix, pl, x);
  if go == 1 {
    bcopy(ks, sec[0 :+ 85672]);
    let good : u64 := j_counted(a, pub, sec[85672 :+ len(sec) - 85672], hd, ks, x, ix, pl, t, r, np);
    let v : u64 := reveal(good);
    go := v;
  }
  if go == 1 && r == 1 { go := j_picks(pub, a, e, d); }
  if go == 1 {
    let o : u64 := load64(hd[288 :+ 8]);
    let w : u64 := 108800 + load64(hd[272 :+ 8]);
    j_view(th, pub[e + 136 :+ _], x, x[0 :+ 0], x[0 :+ 0], 8, ix[4], 0);
    l := j_form3(sec[85672 :+ len(sec) - 85672], pub, hd, ks, th, a, e, d, r, o, lk);
    reveal pub[w :+ l] := sec[85672 + o :+ l];
    if r == 1 { j_move(pub, d + 1536, w, 9 * pub[e + 2]); bcopy(pub[e + 136 :+ 64], th); }
    pub[e] := r + 1;
  }
  return l;
}
/-- The mask of the holders whose slots in x hold their tags, and the sum of entry number t if they bind the request. -/
proc j_unseal (pub : mut pub u8[]) (sec : sec u8[]) (hd : pub u8[608]) (x : pub u8[]) (t : pub u64) : u64 {
  local m : sec u8[16];
  local y : sec u8[64];
  let c : u64 := 0;
  for k in 0..128 {
    if k < hd[7] {
      let j : u64 := hd[16 + k];
      if j != hd[2] {
        j_vtag(y, sec[1704 + 64 * j :+ 64], pub[28480 + 2048 * t :+ 64], j, hd[2], 2);
        m[j >> 3] := m[j >> 3] + (same(y, x[64 * c :+ 64]) << (j & 7));
        c := c + 1;
      }
    }
  }
  let w : u64 := 108800 + load64(hd[272 :+ 8]);
  let l : u64 := 16;
  reveal pub[w :+ 16] := m[0 :+ 16];
  if j_broad(hd, pub[w :+ 16], pub[18904 + 256 * t :+ 16]) == 1 {
    reveal pub[w + 16 :+ 64] := sec[85672 + j_hold(hd) + 64 * t :+ 64];
    l := 80;
  }
  return l;
}
/-- Zeros for each true term in x of row h of phase number p, else a ticket. The result is the length of the answer. -/
proc j_check (pub : mut pub u8[]) (sec : sec u8[]) (hd : pub u8[608]) (x : pub u8[]) (p h : pub u64) : u64 {
  local y : pub u64[1397];
  local r : sec u64[10];
  local z : sec u8[4064];
  local t : sec u8[32];
  let c : u64 := 0;
  j_unpack(y[0 :+ 11 * (hd[7] - 1)], x, P);
  for k in 0..128 {
    if k < hd[7] {
      let j : u64 := hd[16 + k];
      if j != hd[2] {
        j_term(r, sec[1704 + 64 * j :+ 64], hd[480 :+ 64], y[11 * c], hd[2], j, p, h);
        let ok : u64 := j_same(r, y[11 * c + 1 :+ 10]);
        j_ticket(t, sec[1704 + 64 * j :+ 64], hd[480 :+ 64], y[11 * c :+ 11], hd[2], j, p, h);
        for i in 0..32 { z[32 * c + i] := sel(ok, 0, t[i]); }
        c := c + 1;
      }
    }
  }
  let w : u64 := 108800 + load64(hd[272 :+ 8]);
  reveal pub[w :+ 32 * c] := z[0 :+ 32 * c];
  return 32 * c;
}
/-- 1 plus the entry of the open phase that the first byte of inp names, or 0. -/
proc j_find (pub inp : pub u8[]) : u64 {
  let u : u64 := 0;
  if len(pub) != 0 && 3 <= len(inp) {
    if pub[0] == 4 && inp[0] < 24 {
      u := pub[18560 + inp[0]];
      if pub[8747] < u { u := 0; }
      if u != 0 { if pub[18433 + 256 * u] != 0 || pub[18435 + 256 * u] != inp[0] { u := 0; } }
    }
  }
  return u;
}
proc j_phase (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  let u : u64 := j_find(pub, inp);
  if u == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  bcopy(hd, pub[8736 :+ 608]);
  let turn : u64 := pub[18432 + 256 * u];
  let n : u64 := pub[18434 + 256 * u];
  let r : u64 := inp[1];
  let b : u64 := inp[2];
  let g : u64 := hd[7] - 1;
  let l : u64 := 0;
  if r == 0 { if turn == 1 && len(inp) == 2 + 64 * g { l := j_unseal(pub, sec, hd, inp[2 :+ 64 * g], u - 1); } }
  else if r == 3 {
    if turn == 3 && b < n && len(inp) == 3 + j_lenp(11 * g) {
      if j_okp(inp[3 :+ len(inp) - 3], 11 * g, 0, P) == 1 { l := j_check(pub, sec, hd, inp[3 :+ len(inp) - 3], inp[0], b); }
    }
  }
  else if r == turn && (r == 1 || b >> (2 * n) == 0) { l := j_reply(pub, sec, hd, inp[r + 1 :+ len(inp) - r - 1], u - 1, r, b); }
  let w : u64 := 108800 + load64(hd[272 :+ 8]);
  commit(pub, sec);
  reply(pub[w :+ l]);
  stop;
}

/-- The nonces of entry e after place j return under their next items; the others are erased. -/
proc j_return (pub : mut pub u8[]) (sx : mut sec u8[]) (hd : pub u8[608]) (e j : pub u64) {
  for k in 0..pub[e + 2] {
    let c : u64 := j_code(pub[e + 8 :+ 10], k) + 32;
    let back : u64 := 0;
    if j < k && c < 1024 { back := pub[17408 + c] == 0; }
    if back == 1 { pub[17408 + c] := 1; } else { j_burn(sx, hd, pub[e + 24 + k]); }
  }
}
proc j_free (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local hd : pub u8[608];
  local ks : sec u8[85672];
  local a : sec u64[7680];
  local key : sec u64[10];
  local pt : pub u64[128];
  local x : pub u64[10];
  let u : u64 := j_find(pub, inp);
  if u == 0 || len(inp) != 48 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  if 1 < inp[2] || j_okp(inp[3 :+ 45], 10, 0, P) == 0 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let e : u64 := 18432 + 256 * u;
  let g : u64 := inp[1];
  bcopy(hd, pub[8736 :+ 608]);
  if 2 * pub[e + 2] <= g {
    j_erase(sec[85672 :+ len(sec) - 85672], pub, hd, e);
    pub[e + 1] := 1;
    commit(pub, sec); reply(inp[0 :+ 0]); stop;
  }
  if pub[e] != 3 { commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  bcopy(ks, sec[0 :+ 85672]);
  j_unpack(x, inp[3 :+ 45], P);
  j_owns(a, pt, hd, ks, pub[e + 3]);
  j_key(key, a[0 :+ 60], g >> 1, g & 1);
  let v : u64 := reveal(j_same(key, x));
  if v == 0 { pub[0] := 6; bzero(sec); commit(pub, sec); reply(inp[0 :+ 0]); stop; }
  let w : u64 := 108800 + load64(hd[272 :+ 8]);
  let l : u64 := 5440 * inp[2];
  if l != 0 {
    let o : u64 := load64(hd[288 :+ 8]);
    let y : u64 := j_encResps(sec[85672 :+ len(sec) - 85672], a[0 :+ 60], pub, hd, ks, e, 24832 + 2048 * u, o, 1 << g, 0);
    reveal pub[w :+ l] := sec[85672 + o :+ l];
  }
  j_return(pub, sec[85672 :+ len(sec) - 85672], hd, e, g >> 1);
  pub[e + 1] := 1;
  commit(pub, sec);
  reply(pub[w :+ l]);
  stop;
}
end Threshold.JCode
