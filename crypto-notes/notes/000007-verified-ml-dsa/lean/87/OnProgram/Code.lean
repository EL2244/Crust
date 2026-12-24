import OnProgram.Fast
/-! ML-DSA-87: key generation, signing and verifying. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Lang.Notation MlDsa.Code

/-- Algorithm 30 on the first 3k bytes; 1 if all places are filled. -/
proc uniform (a : mut pub u32[256]) (s : pub u8[1008]) (k : pub u64) : u64 {
  let n : u64 := 0;
  for t in 0..k {
    let z : u32 := load24(s[3 * t :+ 3]) & 8388607;
    if z < q && n < 256 {
      a[n] := z;
      n := n + 1;
    }
  }
  return n >> 8;
}
/-- Algorithm 32 on 840 bytes, and on 1,008 where these do not suffice; 1 if no stream ran out. -/
proc expand (A : mut pub u32[14336]) (rho : pub u8[32]) : u64 {
  local s : pub u8[1008];
  local ix : pub u8[2];
  let ok : u64 := 1;
  for r in 0..8 {
    for c in 0..7 {
      ix[0] := c;
      ix[1] := r;
      xof shake128 s[0 :+ 840] (rho, ix);
      let a : u64 := uniform(A[256 * (7 * r + c) :+ _], s, 280);
      if a == 0 {
        xof shake128 s[0 :+ 1008] (rho, ix);
        a := uniform(A[256 * (7 * r + c) :+ _], s, 336);
      }
      ok := ok & a;
    }
  }
  return ok;
}
/-- Algorithm 31 on 512 bytes: the values 2 - s. It reveals which halves of bytes are accepted. 1 if all places are filled. -/
proc bounded (a : mut sec u32[256]) (s : sec u8[512]) : u64 {
  local p : sec u8[512];
  local m : pub u8[512];
  local b : sec u32[258];
  for t in 0..512 { p[t] := (((s[t] & 15) -% 15) >> 7) + 2 * (((s[t] >> 4) -% 15) >> 7); }
  reveal m := p;
  let n : u64 := 0;
  for t in 0..512 {
    if n < 256 {
      b[n] := s[t] & 15;
      n := n + (m[t] & 1);
      b[n] := s[t] >> 4;
      n := n + (m[t] >> 1);
    }
  }
  vcopy(a, b[0 :+ 256]);
  fifth(a);
  return n >> 8;
}
/-- Power2Round: u := t1, t := 2^12 - t0. -/
proc split (u : mut u32[2048]) (t : mut u32[2048]) {
  for n in 0..2048 {
    let a : u32 := (t[n] + 4095) >> 13;
    u[n] := a;
    t[n] := 4096 + (a << 13) - t[n];
  }
}
proc keygen (inp msg : pub u8[]) (priv : sec u8[]) (coins : sec u8[32]) {
  local ix : pub u8[2];
  local x : sec u8[128];
  local b : sec u8[2560];
  local pk : pub u8[2592];
  local sk : sec u8[4896];
  local A : pub u32[14336];
  local s : sec u32[3840];
  local t : sec u32[2048];
  local u : sec u32[2048];
  ix[0] := 8;
  ix[1] := 7;
  xof shake256 x (coins, ix);
  reveal pk[0 :+ 32] := x[0 :+ 32];
  let ok : u64 := expand(A, pk[0 :+ _]);
  ix[1] := 0;
  for r in 0..15 {
    ix[0] := r;
    xof shake256 b[0 :+ 512] (x[32 :+ 64], ix);
    let a : u64 := bounded(s[256 * r :+ _], b[0 :+ _]);
    ok := ok & a;
  }
  if ok == 0 { reply(pk[0 :+ 0]); stop; }
  pack(sk[128 :+ 1440], s, 3);
  ffrom(s, 2);
  fabar(t, A, s);
  split(u, t);
  pack(b, u, 10);
  reveal pk[32 :+ 2560] := b;
  pack(sk[1568 :+ 3328], t, 13);
  bcopy(sk[0 :+ 32], x[0 :+ 32]);
  bcopy(sk[32 :+ 32], x[96 :+ 32]);
  xof shake256 sk[64 :+ 64] (pk);
  reply(pk, sk);
}

/-- Algorithm 34, modulo q. -/
proc mask (y : mut u32[1792]) (rho : u8[64]) (k : pub u64) {
  local b : u8[640];
  local ix : pub u8[2];
  for r in 0..7 {
    ix[0] := low8(k + r);
    ix[1] := low8((k + r) >> 8);
    xof shake256 b (rho, ix);
    unpack20(y[256 * r :+ 256], b);
  }
  ffrom(y, 524288);
}
/-- HighBits(a), but 16 in the place of 0 from q - γ₂ on. -/
proc top (a : u32) : u32 { return (((a + 127) >> 7) * 1025 + 2097152) >> 22; }
/-- The mask y, w = A y, and c~. -/
proc commit_to (ct : mut u8[64]) (y : mut u32[1792]) (w : mut u32[2048]) (A : pub u32[14336]) (mu rho : u8[64]) (k : pub u64) {
  local b : u8[1024];
  mask(y, rho, k);
  famul(w, A, y);
  for n in 0..1024 { b[n] := (top(w[2 * n]) & 15) + 16 * (top(w[2 * n + 1]) & 15); }
  xof shake256 ct (mu, b);
}
/-- Algorithm 29 on 384 bytes, in constant time: the transform of c; 1 if all places are filled. -/
proc hidden_ball (c : mut u32[256]) (ct : u8[64]) : u32 {
  local s : u8[384];
  local pos : u16[64];
  local d : u16[256];
  local r : pub u16[256];
  xof shake256 s[0 :+ 384] (ct);
  for k in 0..256 { r[k] := k; }
  fplaces(pos, s, r);
  let signs : u64 := load64(s[0 :+ _]);
  for i in 0..60 {
    let j : u16 := pos[i];
    d[196 + i] := pick16(d, r, j);
    put16(d, r, j, 1 + ((signs >> i) & 1));
  }
  for k in 0..256 { c[k] := (d[k] & 1) + 8380416 * (d[k] >> 1); }
  fntt(c);
  return 1 - (pos[59] >> 8);
}
/-- The same on a public c~. -/
proc open_ball (c : mut pub u32[256]) (ct : pub u8[64]) : u64 {
  local s : pub u8[384];
  xof shake256 s[0 :+ 384] (ct);
  vzero(c);
  let signs : u64 := load64(s[0 :+ _]);
  let i : u64 := 196;
  for t in 8..384 {
    let j : u64 := s[t];
    if i < 256 && j <= i {
      c[i] := c[j];
      c[j] := 1 + 8380415 * ((signs >> (i - 196)) & 1);
      i := i + 1;
    }
  }
  fntt(c);
  return i >> 8;
}
/-- v := c (s₁ + 2048 s₂) shifted, w := w - c s₂; 1 if the test on LowBits fails. -/
proc lows_joint (w : mut u32[2048]) (v : mut u32[2048]) (s : u32[2048]) (c : u32[256]) : u32 {
  fcmul(v, s, c);
  lift11(v[0 :+ _]);
  lower(v[0 :+ 1792]);
  high11(w[0 :+ _], v[0 :+ _]);
  fold(w[0 :+ 1792]);
  minus(w[1792 :+ 256], v[1792 :+ 256]);
  lower(w);
  return (0 -% lowfails(w)) >> 31;
}
/-- z := γ₁ - (z + c s₁), from the low part of v; 1 if its test fails. -/
proc answer_joint (z : mut u32[1792]) (v : u32[1792]) : u32 {
  low11(z, v);
  lower(z);
  return (0 -% out5(z, 121, 1048455)) >> 31;
}
/-- h := MakeHint(-c t₀, r + c t₀); 1 if the test on c t₀ or on the weight fails. -/
proc hinted (h : mut u8[2048]) (r t : u32[2048]) (c : u32[256]) : u32 {
  local v : u32[2048];
  local u : u32[2048];
  fcmul(v, t, c);
  let f : u32 := far(v);
  fadd(v, r);
  tops(u, v);
  tops(v, r);
  differ(u, v);
  for n in 0..2048 { h[n] := u[n]; }
  return ((0 -% f) | (75 -% total(u))) >> 31;
}
/-- Reveals z and h, and writes them into the signature. -/
proc finish (sig : mut pub u8[4627]) (z : sec u32[1792]) (h : sec u8[2048]) {
  local b : sec u8[4480];
  local g : pub u8[2048];
  pack(b, z, 20);
  reveal sig[64 :+ 4480] := b;
  reveal g := h;
  bzero(sig[4544 :+ 83]);
  let n : u64 := 0;
  for i in 0..8 {
    for j in 0..256 {
      if g[256 * i + j] == 1 {
        sig[4544 + n] := j;
        n := n + 1;
      }
    }
    sig[4619 + i] := n;
  }
}
/-- One attempt that reveals 0 (rejected), 1 (accepted, then the signature) or 2 (SampleInBall ran out). s and t are transforms. -/
proc quiet_pass (sig : mut pub u8[4627]) (A : pub u32[14336]) (s : sec u32[2048]) (t : sec u32[2048]) (mu rho : sec u8[64])
    (k : pub u64) : u64 {
  local ct : sec u8[64];
  local c : sec u32[256];
  local z : sec u32[1792];
  local w : sec u32[2048];
  local h : sec u8[2048];
  local p : sec u32[2048];
  commit_to(ct, z, w, A, mu, rho, k);
  let full : u32 := hidden_ball(c, ct);
  let f : u32 := lows_joint(w, p, s, c);
  let g : u32 := answer_joint(z, p[0 :+ _]);
  let e : u32 := hinted(h, w, t, c);
  let u : u32 := (full & (1 - (f | g | e))) + 2 * (1 - full);
  let v : u64 := reveal(u);
  if v == 1 {
    reveal sig[0 :+ 64] := ct;
    finish(sig, z, h);
  }
  return v;
}
/-- One attempt that reveals c~ and the results of the tests up to the first that fails. -/
proc quick_pass (sig : mut pub u8[4627]) (A : pub u32[14336]) (s : sec u32[2048]) (t : sec u32[2048]) (mu rho : sec u8[64])
    (k : pub u64) : u64 {
  local ct : sec u8[64];
  local c : pub u32[256];
  local z : sec u32[1792];
  local w : sec u32[2048];
  local h : sec u8[2048];
  local p : sec u32[2048];
  commit_to(ct, z, w, A, mu, rho, k);
  reveal sig[0 :+ 64] := ct;
  let v : u64 := 2;
  let full : u64 := open_ball(c, sig[0 :+ _]);
  if full == 1 {
    let f : u32 := lows_joint(w, p, s, c);
    v := reveal(1 - f);
    if v == 1 {
      f := answer_joint(z, p[0 :+ _]);
      v := reveal(1 - f);
      if v == 1 {
        f := hinted(h, w, t, c);
        v := reveal(1 - f);
        if v == 1 { finish(sig, z, h); }
      }
    }
  }
  return v;
}
/-- The transforms of s₁ + 2048 s₂, polynomial by polynomial, and of the last polynomial of s₂. -/
proc secrets (s : mut u32[2048]) (x : u8[1440]) {
  local t : u32[1792];
  unpack3(t, x[0 :+ 672]);
  unpack3(s, x[672 :+ 768]);
  joint(s[0 :+ _], t);
  turn(s[1792 :+ 256], 2);
  lower(s);
  fntts(s);
}
/-- Algorithm 7 from μ on, with at most 1024 attempts; 1 if there is a signature. It reveals ρ. -/
proc signing (sig : mut pub u8[4627]) (sk : sec u8[4896]) (mu : sec u8[64]) (rnd : sec u8[32]) (quick : pub u64) : u64 {
  local rho : pub u8[32];
  local seed : sec u8[64];
  local A : pub u32[14336];
  local s : sec u32[2048];
  local t : sec u32[2048];
  reveal rho := sk[0 :+ 32];
  let v : u64 := 2;
  let ok : u64 := expand(A, rho);
  if ok == 1 {
    xof shake256 seed (sk[32 :+ 32], rnd, mu);
    secrets(s, sk[128 :+ _]);
    unpack13(t, sk[1568 :+ 3328]);
    ffrom(t, 4096);
    fntts(t);
    v := 0;
    for i in 0..1024 {
      if v == 0 {
        if quick == 1 { v := quick_pass(sig, A, s, t, mu, seed, 7 * i); } else { v := quiet_pass(sig, A, s, t, mu, seed, 7 * i); }
      }
    }
  }
  return v & 1;
}
proc sign (inp msg : pub u8[]) (priv : sec u8[]) (coins : sec u8[32]) {
  local mu : sec u8[64];
  local sig : pub u8[4627];
  if len(priv) != 4896 || len(msg) == 0 { reply(sig[0 :+ 0]); stop; }
  xof shake256 mu (priv[64 :+ 64], msg);
  let ok : u64 := signing(sig, priv[0 :+ _], mu, coins, 0);
  reply(sig[0 :+ 4627 * ok]);
}
proc sign_mu (inp msg : pub u8[]) (priv : sec u8[]) (coins : sec u8[32]) {
  local mu : sec u8[64];
  local sig : pub u8[4627];
  if len(priv) != 4896 || len(msg) != 64 { reply(sig[0 :+ 0]); stop; }
  bcopy(mu, msg);
  let ok : u64 := signing(sig, priv[0 :+ _], mu, coins, 0);
  reply(sig[0 :+ 4627 * ok]);
}
proc quick (inp msg : pub u8[]) (priv : sec u8[]) (coins : sec u8[32]) {
  local mu : sec u8[64];
  local sig : pub u8[4627];
  if len(priv) != 4896 || len(msg) == 0 { reply(sig[0 :+ 0]); stop; }
  xof shake256 mu (priv[64 :+ 64], msg);
  let ok : u64 := signing(sig, priv[0 :+ _], mu, coins, 1);
  reply(sig[0 :+ 4627 * ok]);
}
proc quick_mu (inp msg : pub u8[]) (priv : sec u8[]) (coins : sec u8[32]) {
  local mu : sec u8[64];
  local sig : pub u8[4627];
  if len(priv) != 4896 || len(msg) != 64 { reply(sig[0 :+ 0]); stop; }
  bcopy(mu, msg);
  let ok : u64 := signing(sig, priv[0 :+ _], mu, coins, 1);
  reply(sig[0 :+ 4627 * ok]);
}

/-- Algorithm 21; 1 if the string is well formed. -/
proc unhint (h : mut pub u8[2048]) (y : pub u8[83]) : u64 {
  bzero(h);
  let ok : u64 := 1;
  let a : u64 := 0;
  for i in 0..8 {
    let e : u64 := y[75 + i];
    if e < a || 75 < e { ok := 0; }
    if ok == 1 {
      for j in a..e {
        if a < j { if y[j] <= y[j - 1] { ok := 0; } }
        h[256 * i + y[j]] := 1;
      }
      a := e;
    }
  }
  for j in a..75 { if y[j] != 0 { ok := 0; } }
  return ok;
}
/-- Algorithm 40. -/
proc use_hint (h : pub u8) (r : pub u32) : u32 {
  let u : u32 := top(r);
  if h == 1 { if u * 523776 < r { u := u + 1; } else { u := u + 15; } }
  return u & 15;
}
/-- Algorithm 8 on pk = inp, M' = msg and σ = priv: the byte 1 if it accepts, else 0, also on the empty M'. -/
proc verify (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local out : pub u8[1];
  local pk : pub u8[2592];
  local sig : pub u8[4627];
  local h : pub u8[2048];
  local A : pub u32[14336];
  local tr : pub u8[64];
  local mu : pub u8[64];
  local c : pub u32[256];
  local z : pub u32[1792];
  local t : pub u32[2048];
  local w : pub u32[2048];
  local b : pub u8[1024];
  if len(inp) != 2592 || len(priv) != 4627 || len(msg) == 0 { reply(out); stop; }
  bcopy(pk, inp);
  reveal sig := priv;
  unpack20(z, sig[64 :+ 4480]);
  let ok : u64 := unhint(h, sig[4544 :+ _]);
  if ok == 0 || vin(z, 121, 1048456) == 0 { reply(out); stop; }
  ok := expand(A, pk[0 :+ _]);
  let full : u64 := open_ball(c, sig[0 :+ _]);
  if ok == 0 || full == 0 { reply(out); stop; }
  xof shake256 tr (pk);
  xof shake256 mu (tr, msg);
  ffrom(z, 524288);
  unpack10(t, pk[32 :+ 2560]);
  for n in 0..2048 { t[n] := 8192 * t[n]; }
  fback(w, A, z, c, t);
  for n in 0..1024 { b[n] := use_hint(h[2 * n], w[2 * n]) + 16 * use_hint(h[2 * n + 1], w[2 * n + 1]); }
  xof shake256 tr[0 :+ 64] (mu, b);
  out[0] := same(tr[0 :+ 64], sig[0 :+ 64]);
  reply(out);
}
end MlDsa.PCode
