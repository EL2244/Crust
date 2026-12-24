// relation.h: the node relation: two or four slots (child, V, S row, reads or void), lift, names.
#pragma once
#include "verifier.h"
enum : u32 {
  H_ak = CN_ | 0x100,
  H_nk,
  H_pk,
  H_own,
  H_cm,
  H_mk,
  H_pad,
  H_as,
  H_ao,
  H_fee,
  H_rk,
  H_acts,
  H_link,
  H_cell,
  H_anchor,
  H_node,
  H_msg,
  H_tx0,
  H_txid,
  H_ch0,
  H_chunk,
  H_lane,
  H_rho,
  H_cells,
  H_memo,
  H_leaf,
  H_quad,
  H_rec,
  H_ka,
  H_fin,
  H_policy,
  H_member,
  H_keyleaf,
  H_S,
  H_VS,
  H_hs,
  H_R,
  H_V, // H_V, S_T, S_K start chains of calls, one tag a call
  S_F = CN_ | 0x200,
  S_N,
  S_C,
  S_FL,
  S_FN,
  S_D,
  S_SK,
  S_T = CN_ | 0x210,
  S_K = CN_ | 0x220
};
static const int SH[12] = {4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5}, SD = 71, SK_ = 23, PD = 57, PB = 37;
static const u64 VMAX = 2100000000000000ULL;
static inline int sbase(int j) { return std::min(49, std::max(0, 64 * (2 * j + 1) / (2 * SD) - 7)); }
static inline K adw(int t, int l, int r) { return b2w((K)(t + 16 * l + ((u64)r << 14)) << 64); }
struct D2 {
  u32 w[2];
};
typedef vector<Fm> Bv;
typedef vector<u32> VU;
struct KB {
  Prog &p;
  int s, fam;
  u32 X;
  const D2 Z = {{NO, NO}};
  u32 in() { return p.in(s); }
  D2 d2() {
    u32 a = in();
    return {{a, in()}};
  }
  void ck(const Qf &q, int f = 0) { p.chk(q, f ? f : fam); }
  u32 word(const Fm &f) { return p.def(Qf().l(f)); }
  static Fm F(u32 v) { return v == NO ? Fm() : fv(v); }
  static Fm no(const Fm &b) { return fc(1) + b; }
  Bv bits(int n) {
    u32 v = p.var(n);
    p.op({INB, 0, v, (u32)n, 0, (u32)s});
    Bv r;
    for (int i = 0; i < n; i++) ck(Qf().m(v + i, v + i).l(v + i), F_BOOL), r.push_back(fv(v + i));
    return r;
  }
  Fm bit() { return bits(1)[0]; }
  Bv split(u32 w) {
    u32 v = p.var(128);
    p.op({BITS, 0, v, 0, 0, w});
    Qf q;
    q.l(w);
    Bv r;
    for (int i = 0; i < 128; i++) ck(Qf().m(v + i, v + i).l(v + i), F_BOOL), q.l(v + i, BAS[i]), r.push_back(fv(v + i));
    ck(q, F_REC);
    return r;
  }
  Bv split(D2 d) {
    Bv a = split(d.w[0]), b = split(d.w[1]);
    a.insert(a.end(), b.begin(), b.end());
    return a;
  }
  // one of n if on, else none
  Bv hot(int n, const Fm &on) {
    u32 v = p.var(n - 1);
    p.op({INB, 0, v, (u32)n - 1, 0, (u32)s});
    Bv r = {on};
    Fm pre = on;
    for (int i = 0; i < n - 1; i++) {
      pre = pre + fv(v + i);
      ck(Qf().m(fv(v + i), pre), F_OH);
      r.push_back(fv(v + i));
    }
    r[0] = pre;
    return r;
  }
  static Fm num(const Bv &b, int off = 0, int from = 0, int to = 999) {
    Fm f;
    for (int i = from; i < to && i < (int)b.size(); i++)
      for (auto &e : b[i]) f.push_back({e.first, mul(e.second, BAS[off + i - from])});
    return f;
  }
  static Bv cst(u64 x, int n) {
    Bv r(n);
    for (int i = 0; i < n; i++) r[i] = fc(x >> i & 1);
    return r;
  }
  D2 W(const Fm &a, const Fm &b = {}) { return {{word(a), b.empty() ? NO : word(b)}}; }
  Fm AND(const Fm &a, const Fm &b) { return fv(p.def(Qf().m(a, b))); }
  Fm OR(const Fm &a, const Fm &b) { return fv(p.def(Qf().m(a, b).l(a).l(b))); }
  // [a<b], [a<=b]
  Fm lt(Bv a, Bv b, int le, Bv *tr = 0) {
    size_t n = std::max(a.size(), b.size());
    a.resize(n);
    b.resize(n);
    Fm l = fc(le);
    for (size_t i = 0; i < n; i++) {
      if (tr) tr->push_back(l);
      l = fv(p.def(Qf().l(l).m(a[i] + b[i], b[i] + l)));
    }
    return l;
  }
  void must(const Fm &b, const Fm &g = fc(1), int f = 0) { ck(Qf().m(g, no(b)), f); }
  void eq(const Fm &g, D2 a, D2 b, int f = 0) {
    for (int k = 0; k < 2; k++) ck(Qf().m(g, F(a.w[k]) + F(b.w[k])), f);
  }
  Fm prod(Bv f) {
    for (size_t i = 0; i + 1 < f.size(); i += 2) f.push_back(AND(f[i], f[i + 1]));
    return f.back();
  }
  // X^n
  Fm ex(const Bv &b) {
    Bv f;
    K x = 2;
    for (auto &e : b) {
      Fm t = fc(1);
      for (auto &u : e) t.push_back({u.first, mul(u.second, x ^ 1)});
      f.push_back(t);
      x = sqr(x);
    }
    return prod(f);
  }
  Fm opt(const Fm &b, const Fm &g) { return fv(p.def(Qf().l(0).m(b, no(g)))); }
  u32 mux(const Fm &b, u32 x, u32 y) { return p.def(Qf().l(F(x)).m(b, F(x) + F(y))); }
  D2 mux(const Fm &b, D2 x, D2 y) { return {{mux(b, x.w[0], y.w[0]), mux(b, x.w[1], y.w[1])}}; }
  D2 gate(const Fm &b, D2 x) { return mux(b, Z, x); }
  u32 Hw(u32 t, VU x) {
    x.resize(10, NO);
    return p.call(x.data(), t, 2, -1);
  }
  D2 H(u32 t, const vector<D2> &a) {
    VU x;
    for (auto &d : a) x.push_back(d.w[0]), x.push_back(d.w[1]);
    u32 y = Hw(t, x);
    return {{y, y + 1}};
  }
  // both children are read; the bit names ours
  D2 climb(u32 t, D2 c, const Fm &b) {
    D2 l = d2(), r;
    for (int k = 0; k < 2; k++) r.w[k] = in();
    for (int k = 0; k < 2; k++) ck(Qf().l(c.w[k]).l(l.w[k]).m(b, fv(l.w[k]) + fv(r.w[k])));
    return H(t, {l, r});
  }
  // exports: 0 anchor, 1 item made, 2 item made (JN: used), 3 4 5 items used
  void out(int i, D2 d) {
    for (int k = 0; k < 2; k++) p.defx(X + 2 * i + k, Qf().l(F(d.w[k])));
  }
  // uses the other item of the cell
  D2 join(D2 a, int v) {
    if (!JN) return out(2, Z), a;
    Fm j = bit();
    D2 b = d2();
    out(2, gate(j, b));
    return mux(j, a, v ? H(H_VS, {a, b}) : H(H_VS, {b, a}));
  }
  void V() {
    fam = F_V;
    Bv e = bits(24), e1;
    D2 rt = d2(), hist = d2(), span = d2(), we = W(num(e));
    out(0, H(H_anchor, {we, rt, hist, span}));
    {
      Fm c = fc(1);
      for (auto &b : e) e1.push_back(b + c), c = AND(b, c);
      e1.push_back(c);
    }
    D2 we1 = W(num(e1));
    Bv fl = bits(6), vb = bits(64), fee = bits(51);
    D2 u = d2(), prk = d2(), pB = d2(), prho = d2();
    Bv ps = bits(65);
    D2 pl = {{word(num(ps)), in()}}, Ap = H(H_cell, {prk, H(H_link, {pB, prho, pl})});
    Fm po = ps[64];
    ps.pop_back();
    D2 ga = d2(), rho = d2(), tau = d2(), g = d2(), kc = d2();
    Bv em = bits(64), nb = bits(2), w = bits(51), cap = bits(51), sg = bits(64), ka = bits(2), mx = cst(VMAX, 51),
       L = {ex(sg), ex(vb), fc((K)1), opt(fl[1], ex(w))}, R = {ex(ps)}, bw;
    Fm clr = nb[1];
    K c64 = frob(2, 64);
    L[2] = fc(c64);
    R.push_back(fc(1) + Fm{{ka[0][0].first, c64 ^ 1}});
    R.push_back(fc(1) + Fm{{ka[1][0].first, sqr(c64) ^ 1}});
    vector<D2> ak(3), al(3), x;
    D2 tg[6];
    for (int i = 0; i < 3; i++) {
      Bv b = bits(3), v = bits(51), lo = bits(24), pb = bits(PD);
      Fm sp = b[0], on = fl[3 + i], os = AND(on, sp);
      ak[i] = d2();
      D2 th = d2(), nk = d2(), psi = d2(), rcm = d2(), hp = d2(); // b: spend, byCm, use
      D2 k = mux(sp, psi, H(H_own, {rcm, H(H_pk, {ak[i], H(H_nk, {nk})})})), pad = H(H_pad, {rho, nk}),
         cm = H(H_cm, {k, mux(sp, pad, psi), W(num(v))}), kk = H(H_ka, {H(H_mk, {nk, ak[i], rcm, psi})});
      tg[2 * i] = gate(on, mux(sp, cm, H(H_fin, {kk, we})));
      tg[2 * i + 1] = gate(on, mux(sp, pad, H(H_fin, {kk, we1})));
      {
        D2 o = H(H_ao, {th, cm});
        al[i] = gate(on, mux(sp, o, H(H_as, {th, cm})));
      }
      D2 c = cm;
      for (auto &t : pb) c = climb(H_node, c, t);
      eq(os, c, rt);
      Fm t = AND(os, b[1]);
      eq(t, g, cm);
      clr = OR(clr, t);
      must(lt(v, mx, 1));
      Fm G = ex(v);
      L.push_back(opt(on + os, G));
      R.push_back(opt(os, G));
      Bv be(pb.begin() + PB, pb.end());
      must(b[2], AND(os, lt(be, e, 0)), F_READ);
      must(lt(lo, be, 1), b[2], F_READ);
      out(3 + i, gate(b[2], H(H_hs, {hist, kk, hp, W(num(lo))})));
    }
    Fm ow = AND(OR(nb[0], po), no(clr));
    must(nb[0], fl[0]);
    ck(Qf().m(no(fl[0]), num(vb)));
    ck(Qf().m(no(fl[1]), num(fee)));
    ck(Qf().m(nb[0], po));
    eq(no(nb[0]), rho, prho);
    eq(clr, rho, H(H_rho, {tau, g}));
    eq(nb[1], g, u);
    must(fl[2], nb[1]);
    must(lt(e, em, 1));
    must(lt(w, mx, 1));
    must(lt(cap, w, 1));
    must(lt(fee, cap, 1));
    lt(w, fee, 0, &bw);
    for (int i = 0; i < 51; i++) bw[i] = bw[i] + w[i] + fee[i];
    ck(Qf().l(prod(L)).l(prod(R)), F_SUM);
    D2 B = H(H_acts, {al[0], al[1], al[2], gate(fl[1], H(H_fee, {kc, W(num(w) + num(cap, 64))}))}),
       A = H(H_cell, {H(H_rk, {ga, ak[0], ak[1], ak[2]}), H(H_link, {B, rho, W(num(sg) + num({ow}, 64), num(em))})});
    D2 h = H(H_V, {W(num(fl), num(vb) + num(fee, 64)), Ap, A, u, gate(fl[1], H(H_cm, {kc, A, W(num(bw))}))});
    h = H(H_V + 1, {we, tg[0], tg[1], tg[2], h});
    h = H(H_V + 2, {tg[3], tg[4], tg[5], Z, h});
    if (JN)
      out(1, join(h, 1));
    else
      out(1, h), out(2, Z);
  }
  // first and last call hold P and the address; links have 256 bits
  u32 tchain(u32 t, D2 P, u32 a, const VU &e) {
    u32 y = NO;
    for (size_t i = 0, n; i < e.size(); i += n) {
      VU x;
      size_t r = e.size() - i;
      if (!i || r <= 5) x = {P.w[0], P.w[1], a};
      n = !i ? 7 : r <= 5 ? r : std::min(r - 1, (size_t)8);
      x.insert(x.end(), e.begin() + i, e.begin() + i + n);
      if (i) x.resize(8, NO), x.push_back(y), x.push_back(y + 1);
      y = Hw(t++, x);
    }
    return y;
  }
  u32 up(u32 t, D2 P, const Fm &a, u32 c, const Fm &b) {
    u32 l = in(), r = in();
    ck(Qf().l(c).l(l).m(b, fv(l) + fv(r)));
    return Hw(t, {P.w[0], P.w[1], word(a), l, r});
  }
  void S() {
    fam = F_SIG;
    Bv t = bits(5), lo = bits(16), hi = bits(16), j = bits(16), cf = bits(2), pi = bits(4), ix = bits(4);
    D2 root = d2(), hv = d2(), avk = H(H_policy, {W(num(t) + fc(BAS[64]), fc(BAS[2])), root, hv}), ga = d2();
    vector<D2> r = {ga};
    for (int i = 0; i < 3; i++) r.push_back(H(H_ak, {avk, d2()}));
    D2 rest = d2(), tx = d2(), Ap = d2(), A = H(H_cell, {H(H_rk, r), rest}),
       m = H(H_msg, {tx, W(num(lo) + num(hi, 64))});
    must(lt(lo, j, 1));
    must(lt(j, hi, 0));
    u32 pc = in(), cn = p.def(Qf().l(0, 2).m(cf[0], fc(2) + fv(pc, 2))); // cf: continue, finish; count as X^k
    must(lt(pi, ix, 0), cf[0]);
    ck(Qf().m(cf[1], fv(cn) + ex(t)));
    out(0, Z);
    if (!JN) out(2, Z);
    out(4, Z);
    out(5, Z);
    out(3, gate(cf[0], H(H_R, {avk, m, W(num(pi)), {{pc, NO}}})));
    D2 rn = H(H_R, {avk, m, W(num(ix)), {{cn, NO}}});
    D2 is = H(H_S, {A, tx, W(num(j)), Ap});
    if (!JN) out(1, mux(cf[1], rn, is));
    D2 key = d2(), c = H(H_keyleaf, {key, d2()});
    for (auto &b : ix) c = climb(H_member, c, b);
    eq(fc(1), c, root);
    D2 P = d2(), R = d2();
    Bv d = split(H(S_D, {P, R, key, m}));
    Fm iw = fv(word(num(d, 0, 0, 64)));
    VU rt;
    for (int i = 0; i < SK_; i++) {
      int o = 64 + 8 * i;
      u32 y = Hw(S_FL, {P.w[0], P.w[1], word(iw + fc(adw(5, 0, 512 * i)) + num(d, 78, o, o + 8)), in()});
      for (int h = 1; h <= 8; h++)
        y = up(S_FN, P, iw + fc(adw(6, h, 512 * i)) + num(d, 78, o + h, o + 8), y, d[o + h - 1]);
      rt.push_back(y);
    }
    u32 M = tchain(S_K, P, word(iw + fc(adw(7, 0, 0))), rt);
    for (int l = 11, sh = 0; l >= 0; sh += SH[l--]) {
      Fm at = fv(word(num(d, 0, sh, 64)));
      Bv y = split(Hw(S_C, {P.w[0], P.w[1], word(at + fc(adw(4, l, 0))), M, in()})), f;
      VU E(64), v(SD), w(SD);
      Qf ms[3];
      for (int i = 0; i < 64; i++) {
        E[i] = in();
        u32 a = y[i][0].first, b = y[64 + i][0].first, n = p.mu(a, b);
        f.push_back({{0, 1}, {a, 3}, {b, 5}, {n, 15}});
        ms[0].l(a, BAS[i]).l(b, BAS[i]).l(n, BAS[i]);
        ms[1].l(b, BAS[i]);
        ms[2].l(n, BAS[i]);
      }
      ck(Qf().l(prod(f)).l(0, (K)1 << SD), F_ROUTE);
      u32 c = tchain(S_T, P, word(at + fc(adw(2, l, 0))), E);
      vector<Bv> a(SD), s(SD);
      for (int i = 0; i < SD; i++)
        v[i] = in(), w[i] = in(), a[i] = hot(5, fc(1)),
        s[i] = hot(5, fc(1)); // s: thirds 0..2 of the window, or step 1, 2
      for (int i = 0; i < SD; i++) {
        Fm go = s[i][3] + s[i][4];
        u32 o = Hw(S_F, {P.w[0], P.w[1], word(at + fc(adw(1, l, 0)) + num({s[i][3], s[i][4]}, 78)), v[i], w[i]});
        Qf q, z;
        q.l(o);
        z.l(w[i]);
        for (int h = 0; h < 3; h++) {
          Qf u;
          Fm k;
          int b = sbase(i) + 5 * h;
          u.l(E[b]);
          for (int n = 1; n < 5; n++)
            u.m(a[i][n], fv(E[b]) + fv(E[b + n])), k.push_back({a[i][n][0].first, BAS[b] ^ BAS[b + n]});
          q.m(s[i][h], fv(p.def(u)));
          z.m(s[i][h], fc(BAS[b]) + k);
        }
        if (i < SD - 1)
          q.m(go, fv(v[i + 1])), z.m(go, fv(w[i + 1])), ck(Qf().m(s[i][3], s[i + 1][4]), F_ROUTE);
        else
          ck(Qf().l(go), F_ROUTE);
        ck(q, F_ROUTE);
        ck(z, F_ROUTE);
        ms[0].m(no(go), fv(w[i]));
        ms[1].m(s[i][3], fv(w[i]));
        ms[2].m(s[i][4], fv(w[i]));
      }
      for (auto &q : ms) ck(q, F_ROUTE);
      for (int h = 1; h <= SH[l]; h++) c = up(S_N, P, num(d, 0, sh + h, 64) + fc(adw(3, l, h)), c, d[sh + h - 1]);
      M = c;
    }
    eq(fc(1), {{M, M + 1}}, key);
    if (JN) out(1, mux(cf[1], rn, join(is, 0)));
  }
  void reads() {
    fam = F_READ;
    D2 hist = d2(), ka = d2(), p0 = d2(), lo = {{in(), NO}};
    Fm co = bit();
    out(3, gate(co, H(H_hs, {hist, ka, p0, lo})));
    D2 cur = mux(co, hist, p0);
    for (int i = 0; i < P.nrd; i++) {
      Fm lv = i ? bit() : fc(1);
      D2 pv = d2(), f = {{in(), NO}}, l = {{in(), NO}}, fm = {{in(), NO}}, q[4], a, b;
      for (auto &e : q) e = d2();
      Bv u = hot(3, fc(1));
      for (int k = 0; k < 2; k++) {
        Qf x, y;
        for (int n = 0; n < 3; n++) x.m(u[n], fv(q[n].w[k])), y.m(u[n], fv(q[n + 1].w[k]));
        a.w[k] = p.def(x);
        b.w[k] = p.def(y);
      }
      Bv n = split(H(H_fin, {ka, f}));
      must(lt(split(a), n, 0), lv, F_GAP);
      must(lt(n, split(b), 0), lv, F_GAP);
      D2 d = H(H_leaf, {q[0], q[1], q[2], q[3]});
      for (int h = 0; h < P.hd; h++) {
        for (auto &e : q) e = d2();
        Bv o = hot(5, fc(1));
        for (int k = 0; k < 2; k++) {
          Qf x;
          for (int n = 0; n < 4; n++) x.m(o[1 + n], fv(q[n].w[k]) + fv(d.w[k]));
          ck(x);
        }
        d = mux(o[0], H(H_quad, {q[0], q[1], q[2], q[3]}), d);
      }
      eq(lv, H(H_rec, {pv, d, f, l, fm}), cur);
      cur = mux(lv, cur, pv);
      lo.w[0] = mux(lv, lo.w[0], l.w[0]);
    }
    // join: an older run that starts where this one ends
    Fm jn = bit();
    D2 p2 = d2(), l2 = {{in(), NO}};
    out(4, gate(jn, H(H_hs, {cur, ka, p2, l2})));
    lo.w[0] = mux(jn, lo.w[0], l2.w[0]);
    out(1, H(H_hs, {hist, ka, mux(jn, cur, p2), lo}));
    for (int i : {0, 2, 5}) out(i, Z);
  }
};
#include "statement.h"
