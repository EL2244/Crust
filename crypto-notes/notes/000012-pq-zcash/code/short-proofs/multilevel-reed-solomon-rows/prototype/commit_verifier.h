// commit_verifier.h: verifier of the commitment of commit.h, written on forms, so that a run also records the circuit.
// fold_verifier.h, with the helpers, is build.sh's copy of sets/pruned-epoch-nonspend/child/common/commit_verifier.h. The walk of a Merkle path, the
// ring switch and the product over conjugates are as there. Openings come last in the proof, since their sums ride on later rounds.
#pragma once
#include "forms.h"
#include "commit.h"
#define Shape FoldShape
#define Pcv FoldPcv
#include "fold_verifier.h"
#undef Shape
#undef Pcv
static F frob(const F &x) { return pk3(co(x, 0), co(x, 2), co(x, 1) + co(x, 2)); } // x^(2^64), free
static VF chain(F x, int n) { // s_b(x) for b < n
  VF o = {x};
  while (o.size() < n) o.push_back(mul(o.back(), o.back(), o.back()));
  return o;
}
static F fold(F p, const F *w, const F *r, int n) { // the weight p (1, w_0) x ... x (1, w_(n-1)) after rounds r
  for (int b = 0; b < n; b++) p = mul(p, w[b] + r[b]);
  return p;
}
static F value(const VF &f, const F *r, int n) {
  vector<VF> tt;
  for (int b = 0; b < n; b += 3) tt.push_back(tenf(r + b, std::min(3, n - b)));
  return evt(f, tt);
}
struct PointV { // as Point in commit.h; the inverse exists only if zeta generates F over B
  F z, d[3], e[3];
  PointV(F z) : z(z) {
    F a = frob(z), b = frob(a), ab = mul(a, b);
    d[2] = finv(mul(z + a, z + b));
    d[1] = mul(d[2], a + b);
    d[0] = mul(d[2], ab);
    e[0] = mulk(z, ab);
    e[1] = mulk(z, a + b, ab);
    e[2] = z + a + b;
  }
};
struct Rounds { // messages and challenges, in the order sent
  VF e0, e1, r;
  void get(VT &t, int n) {
    for (VF e; n--;) r.push_back(t.recv(e, 2)), e0.push_back(e[0]), e1.push_back(e[1]);
  }
  VF last(int n) { return VF(r.rend() - n, r.rend()); } // challenges of a term on n bits, low bit first
  void run(F &c, std::map<int, F> done) {               // done[n]: a term that ends after n rounds
    for (int q = 0; q < r.size(); q++) c = mul(r[q], mul(r[q], e1[q], c), e0[q]) + done[q + 1];
  }
};
struct Pcv {
  Fmt Fm;
  Shape S;
  VF top[2];
  F mk, mk1;
  Pcv(Fmt f, Shape s) : Fm(f), S(s) {}
  F commit(VT &t, F m) {
    mk = m;
    return t.recvw(top[0], 4 * S.t[0] << cap(S.d[0]));
  }
  static VF squeeze(VT &t, int n) {
    VF o;
    for (int j = 0; 8 * j < n; j++)
      for (auto &x : t.sqz(j)) {
        o.push_back(x);
        if (o.size() > n && (o.size() - 1) % 8 > 3) cx.row({0, {x, F(), F()}});
      }
    return o;
  }
  // Opens the points of level l. cw, gw: the words that give the points and the ground word. rr: challenges that folded the rows; rc: those
  // of the deferred sum over rows; rn: those of the next table's cells. Returns that sum, the points' folded weights and gam^(t+1).
  void query(int l, F gam, VF cw, F gw, const PointV &P, const VF &seed, VF rr, F k0, F k1, const VF &rc, const VF &rn, F &sum, F &wt,
             F &gl) {
    int n = S.t[l], d = S.d[l], per = S.per(l), w = S.w[l], rho = S.rho[l], rb = S.rb[l], jm = Fm.LR - 4, nb = rn.size(), lm = S.lmu[l];
    F mask = l ? mk1 : mk;
    VF V(n), idx(n), cs(4), ck(4), im(n), cb_(n), g(n), gb(n), a(n), ab(n), Vb(n), pa(n), pz(n), xi(rho), W(3), Wb(3);
    u64 hi = (1 << d) - (1 << jm);
    vector<u32> b0(n), b1(n), b2(n), e(n);
    E gv = gam.v;
    rep([&](int k) {
      cs[k] = hintk(om((u64)k << d) ^ ch(9));
      ck[k] = hintk((u64)k << d);
      g[k] = hint(gv = gv * gam.v);
    });
    for (int k = 0; k < 4; k++)
      az(pk3(cs[k] + F(om((u64)k << d)), ck[k] + F((u64)k << d), F()), "stratum"), azm(k ? g[k - 1] : gam, gam, g[k], "gam");
    F g4 = mat(g[2]), h4;
    for (int j = 0; j < rho; j++) { // xi_j alpha_j^i, folded over the row index i
      VF p = {seed[2 * j + 1]};
      while (p.size() < rb) p.push_back(mulk(p.back(), p.back()));
      xi[j] = fold(seed[2 * j], &p[0], &rc[0], rb);
    }
    {
      VF pi, u[3], v[3]; // sum over conjugates of (k D(s))^(Q^e) times the folded row weights, as a quadratic in s
      for (int i = 0; i < 3; i++) u[i] = {mul(k0, P.d[i])}, v[i] = {mul(k1, P.d[i])};
      for (int c = 0; c < 3; c++) {
        pi.push_back(fold(rr[0] + rc[0], &rr[1], &rc[1], rb - 1));
        for (auto &x : rr) x = frob(x);
        for (int i = 0; i < 3; i++) u[i].push_back(frob(u[i][c])), v[i].push_back(frob(v[i][c]));
      }
      for (int i = 0; i < 3; i++) W[i] = dot(pi, u[i]), Wb[i] = l ? F() : dot(pi, v[i]);
    }
    VF cr = tenf(&rc[0], rb, w), cb;
    if (!l) { // the conjugate over GF(2^32) is taken once, on the merged sum
      VF y = rc;
      y.insert(y.end(), {Wb[0], Wb[1], Wb[2], gam});
      y = barf(y);
      cb = tenf(&y[0], rb, w);
      Wb.assign(&y[rb], &y[rb + 3]);
      F h = y.back();
      rep([&](int k) { gb[k] = hint(bar(g[k].v)); });
      for (int k = 0; k < 4; k++) azm(k ? gb[k - 1] : h, h, gb[k], "gam");
      h4 = mat(gb[2]);
    }
    const u64 v0 = LF0 | 3ull << 57, c1 = 15ull << 57, c2 = 51ull << 57;
    each(n, [&](int j) {
      u64 x = cw[j / per].v.a[0] >> j % per * d & (1 << d) - 1;
      if (pcs_cheat == 5) x ^= 1;
      u64 xo = x & ~(hi | mask.v.a[0] ^ pcs_cheat == 8);
      x ^= xo;
      F tp;
      u32 pv = 0;
      VF u;
      for (int a = 0; a < ncol(w); a++) {
        Call q;
        for (int i = 0; i < 12; i++) {
          int o = i < 4 ? wK + i : wM + i - 4;
          if (a && i < 4) q.tie(o, wd(pv | wOUT + i), "chain");
          else if (u.size() < w) q.set(o, rd()), u.push_back(q.w(o));
          else q.set(o, 0);
        }
        if (!a) q.set(wT, TG(K_COL, l, 0) | (u64)j << d | x), tp = q.w(wT) + F(TG(K_COL, l, 0));
        else q.tie(wT, tp + F(TG(K_COL, l, a)), "tag");
        q.tie(wLF, F(LF0));
        q.run();
        pv = q.b;
        if (a < 3) (a ? a > 1 ? b2 : b1 : b0)[j] = pv;
      }
      im[j] = tp;
      F tq;
      auto node = [&](int tg, int a, int ar, u64 z) {
        Call q;
        for (int i = 0; i < 4; i++) q.tie(wCUR + i, wd(pv | wOUT + i), "cur");
        for (int s = 0; s < 3; s++)
          for (int i = 0; i < 4; i++) q.set((s ? wM + 4 * s - 4 : wK) + i, s == a ? cx.at(pv | wOUT + i) : s < ar ? rd() : 0);
        if (TAGS) q.set(wT, TG(K_NODE, l, tg) | (u64)j << d | z | ch(10) << 31), tq = q.w(wT) + F(TG(K_NODE, l, tg));
        else q.tie(wT, F(TG(K_NODE, l, tg)));
        q.set(wLF, v0 ^ (a ? a > 1 ? c2 : c1 : 0));
        if (pcs_cheat == 7 && tg == 1) q.set(wLF, LF0);
        q.run();
        pv = q.b;
        return q.w(wLF);
      };
      F s = cx.cp < 0 ? F(om((u64)j << d)) : F(om((u64)(j & ~3) << d)) + cs[j & 3], id;
      auto bit = [&](const F &b, int h) {
        s += sc(b, E(CB[h]));
        id += sc(b, E(1ull << h));
      };
      auto lk = [&] {
        if (TAGS) az(tq + id + tp, "tag"), tp = tq, id = F();
      };
      for (int h = d, G = 0; h > cap(d); G++)
        if (h < 3) {
          h--;
          F y = node(2 * G, x >> h & 1, 2, x & (1 << h) - 1) + F(v0);
          azm(y, y + F(c1), F(), "bit");
          bit(sc(y, E(kinv(c1))), h);
          lk();
        } else {
          h -= 3;
          int k = x >> h & 7;
          F p = hintk(k >> 2), q = hintk(k >> 1 & 1), r = hintk(k & 1), B = pk3(p, q, r);
          azm(B, B, pk3(p, r, q + r), "bit");
          F lo = node(2 * G, k % 4 == 3 ? k / 4 : k % 4, 3, x & (1 << h) - 1 | (k % 4 == 3 ? 5 : k / 4) << h), tl = tq,
            up = node(2 * G + 1, k % 4 == 3 ? 2 : k / 4, 3, x & (1 << h) - 1), T = lo + up + sc(q, E(c2)) + sc(p + r, E(c1));
          azm(q, sc(r, E(c1)), T, "sel");
          azm(p + F(5), T, up + F(v0) + sc(p, E(c1)), "sel");
          bit(p, h + 2);
          bit(q, h + 1);
          bit(r, h);
          if (TAGS) az(sc(up + F(v0), E(km(kinv(c1), 1 << h))) + tq + tl, "tag");
          lk();
        }
      if (cap(d)) {
        F b = cb_[j] = hintk(x & 1);
        azm(b, b, b, "bit");
        bit(b, 0);
      }
      if (TAGS) {
        az((cx.cp < 0 ? F((u64)j << d) : F((u64)(j & ~3) << d) + ck[j & 3]) + id + tp, "tag");
        id = F();
        for (int h = 0; h < jm; h += 3) {
          F o[3];
          for (int i = 0; i < 3 && h + i < jm; i++) bit(o[i] = hintk(xo >> h + i & 1), h + i);
          F B = pk3(o[0], o[1], o[2]);
          azm(B, B, pk3(o[0], o[2], o[1] + o[2]), "bit");
        }
      } // masked-off bits enter the point only
      e[j] = pv;
      F s0 = mat(s, 1);
      idx[j] = mat(id, 1);
      if (j > 3) g[j] = mul(g[j - 4], g4);
      VF sx = {s0}, X = {F(1)};
      while (sx.size() < nb) sx.push_back(mulk(sx.back(), sx.back(), sx.back()));
      for (int b = S.lx[l]; X.size() < rho; b++)
        for (int i = 0, z = X.size(); i < z && X.size() < rho; i++) X.push_back(mulk(X[i], sx[b]));
      F sg = sx[lm], s2 = sx[lm + 1] + sg, ms = dot(VF{s2, sg}, VF{sg + P.e[2], P.e[1]}, P.e[0], 0, 1);
      a[j] = mul(g[j], dot({dot(xi, X), W[1], W[2]}, {ms, sg, s2}, W[0]));
      V[j] = dot(cr, u);
      if (!l) {
        if (j > 3) gb[j] = mul(gb[j - 4], h4);
        ab[j] = mul(gb[j], dot({Wb[1], Wb[2]}, {sg, s2}, Wb[0]));
        Vb[j] = dot(cb, u);
      }
      pa[j] = fold(g[j], &sx[0], &rn[0], nb - 1);
      pz[j] = sx[nb - 1] + rn[nb - 1];
    });
    for (int j = 0; j < n; j++)
      if (cap(d)) {
        F *p = &top[l][8 * j];
        auto o = [&](int i) { return wd(e[j] | wOUT + i) + p[i]; };
        azm(cb_[j], pk3(p[0] + p[4], p[1] + p[5], p[2] + p[6]), pk3(o(0), o(1), o(2)), "top");
        azm(cb_[j], p[3] + p[7], o(3), "top");
      } else
        for (int i = 0; i < 4; i++) az(wd(e[j] | wOUT + i) + top[l][4 * j + i], "top");
    for (int a = 0; a < S.nw(l); a++) {
      F s, y;
      u64 rp = 0;
      int k = std::min(per, n - a * per);
      for (int i = 0; i < k; i++) {
        s += sc(idx[a * per + i], E(1ull << i * d));
        rp |= 1ull << i * d;
        if (TAGS) y += sc(im[a * per + i] + F((u64)(a * per + i) << d), E(1ull << i * d));
      }
      if (TAGS) {
        F z = alu(b2[a * per], cw[a], sc(mask + F(hi), E(rp)));
        az(y + z, "mask");
      }
      az(s + y + (k * d == 64 ? cw[a] : alu(b0[a * per], cw[a], F((u64)(1ull << k * d) - 1))), "index");
    }
    az(alu(b1[0], gw, F((u64)(1ull << S.g[l]) - 1)), "grind");
    sum = sumd(n, a, V);
    wt = sumd(n, pa, pz);
    gl = g[n - 1];
    if (l) return;
    sum += barf({sumd(n, ab, Vb)})[0];
    az(alu(b1[1], mk, F(-(u64)1 << jm)), "range");
    u64 low = (1 << std::min(jm, S.lx[0])) - 1; // G is periodic in at most lx bits
    mk1 = alu(b1[2], mk, F(low)) + F((u64)(1 << jm) - 1 - low);
  }
  void open(VT &t, const VF &pt, const F &v) {
    int nb = 5 + Fm.LJ, m = S.m[0], nv = nb + m;
    VF u(nv + 1), r(nv + 1), s;
    F C(1); // variables: coefficient bits 0..m-1, row bits, sig
    for (int b = 0; b < nv; b++) {
      const F &x = pt[b >= m ? 5 + b - m : b < Fm.LR ? 5 + nb + S.LS + Fm.LR - 1 - b : 5 + nb + b - Fm.LR];
      u[b] = hint(x.v * inv(x.v + E(1)));
      azm(u[b], x + F(1), x, "norm");
      C = mul(C, x + F(1));
    }
    F sg = u[nv] = t.recv(s, 32);
    {
      VF lo = eqf(&pt[0], 3), hi = eqf(&pt[3], 2), p;
      for (int i = 0; i < 7; i++) lo[i] = mat(lo[i]);
      for (int i = 0; i < 4; i++) p.push_back(dot(&lo[0], &s[8 * i], 8));
      azm(dot(hi, p), C, v, "value");
    }
    auto cf = [](int z, int o, int j) {
      u64 a = 1;
      for (int b = 0; b < 3; b++)
        if (z >> b & 1) a = km(a, GI[o + b][j]);
      return E(a);
    };
    VF md(32);
    for (int i = 0; i < 32; i++) {
      F a;
      for (int z = 0; z < 8; z++) a += sc(s[i / 8 * 8 + z], cf(z, 0, i % 8));
      md[i] = mat(a);
    }
    F c;
    for (int j = 32; j--;) {
      F y;
      for (int z = 0; z < 4; z++) y += sc(md[8 * z + j % 8], cf(z, 3, j));
      c = dot(VF{c, y}, VF{c, sg});
    }
    int lm = S.lmu[0], l1 = S.lmu[1], lk = S.lk, m1 = S.m[1], m2 = S.m[2];
    for (int b = nv; b-- > m;) r[b] = srnd(t, c, 0);
    for (int b = lm; b--;) r[b] = srnd(t, c, 0);
    VF h0, h1, w, G, q(m1);
    PointV P0(t.recv(h0, S.H[0]));
    VF seed0 = squeeze(t, 2 * S.rho[0]);
    F early = t.recvw(top[1], 4 * S.t[1] << cap(S.d[1])), gam0 = t.recvw(w, 4), gw0 = t.gw;
    c = mul(gam0, pk3(w[0], w[1], w[2]), c);
    VF cw0 = squeeze(t, S.nw(0));
    Rounds R1, R2;
    R1.get(t, S.rb[1] + l1);
    PointV P1(t.recv(h1, S.H[1]));
    VF seed1 = squeeze(t, 2 * S.rho[1]);
    F gam1 = t.recvw(G, S.N[1] + 1), gw1 = t.gw;
    G.pop_back();
    VF cw1 = squeeze(t, S.nw(1));
    R2.get(t, m2);
    // A bit that a level's rounds leave open is folded by the first rounds of the next level
    VF y = R1.last(m - lm), z = R2.last(lk - l1), q2 = R2.last(m2);
    std::copy(y.begin(), y.end(), &r[lm]);
    for (int b = 0; b < m1; b++) q[b] = b >= lk ? R1.r[m1 - 1 - b] : b >= l1 ? z[b - l1] : R1.r[m1 - lk + l1 - 1 - b];
    F sum0, sum1, wt0, wt1, gl, beta(BT[32]);
    query(0, gam0, cw0, gw0, P0, seed0, VF(&r[m + 1], &r[nv]), r[m] + beta + F(1), r[m] + beta, R1.last(S.rb[0]), q, sum0, wt0, gl);
    F gp = mul(gl, gam0);
    query(1, gam1, cw1, gw1, P1, seed1, VF(&q[lk], &q[lk] + S.rb[1]), F(1), F(), R2.last(S.rb[1]), q2, sum1, wt1, gl);
    F A;
    {
      vector<VF> st(4, VF(nv + 1)), en = st;
      VF o(4);
      vector<E> x;
      for (auto &y : u) x.push_back(y.v);
      rep([&](int k) {
        VF y, a, z;
        for (auto &e : x) y.push_back(hint(e));
        st[k] = y;
        for (int j = 0; j < 8; j++) {
          if (j)
            for (auto &e : y) e = mul(e, e);
          F p = y[nv];
          for (int b = 1; b < nv; b++) p = mul(p, y[b] + r[b]);
          a.push_back(p);
          z.push_back(y[0] + r[0]);
        }
        en[k] = y;
        o[k] = dot(a, z);
        for (int b = 0; b <= nv; b++) x[b] = y[b].v * y[b].v;
      });
      for (int k = 0; k < 4; k++) {
        A += o[k];
        for (int b = 0; b <= nv; b++)
          if (k) azm(en[k - 1][b], en[k - 1][b], st[k][b], "conj");
          else az(st[0][b] + u[b], "conj");
      }
    }
    VF z0 = chain(P0.z, m1 - lm), z1 = chain(P1.z, m2 - l1), ze = chain(early, m1);
    std::map<int, F> done;
    done[m - lm] = mul(value(h0, &r[lm], m - lm), A + fold(gp, &z0[0], &r[lm], m - lm));
    done[S.rb[0]] += sum0;
    R1.run(c, done);
    wt0 += fold(gam0, &ze[0], &q[0], m1) + fold(fold(gp, &r[0], &q[0], lm), &z0[0], &q[lm], m1 - lm);
    done.clear();
    done[lk - l1] = mul(value(h1, &q[l1], lk - l1), wt0 + fold(gam1, &z1[0], &q[l1], lk - l1));
    done[S.rb[1]] += sum1;
    R2.run(c, done);
    wt1 += fold(fold(gam1, &q[0], &q2[0], l1), &z1[0], &q2[l1], m2 - l1);
    dot(VF{value(G, &q2[0], m2)}, VF{wt1}, c, "final");
  }
};
