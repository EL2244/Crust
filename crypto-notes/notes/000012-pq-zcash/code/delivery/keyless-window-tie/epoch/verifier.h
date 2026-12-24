// The verifier of K as constraints. Include after common/opening_verifier.h and layout.h. Checks 30 to 33 can be deleted in tests.
#pragma once
struct EpochV {
  const EShape &s;
  Vf &t;
  LV share;    // out: one for each slice
  L th, value; // out: sum_i th^i prefix_i = value, which the wallet evaluates
  // sum over i <= M of prod_b f[b][i_b], for blocks of one or two bits from the lowest; M's bits start at bit p of sp
  L upto(const vector<LV> &f, const L &sp, int p) {
    L le = 1, all = 1;
    for (auto &g : f) {
      L a = bit(sp, p++);
      if (g.size() == 2) {
        le = dot({{a, dot({{g[0], all + le}, {g[1], le}})}, {g[0], le}});
        all = all * (g[0] + g[1]);
        continue;
      }
      L b = bit(sp, p++), ab = a * b, e[4] = {ab + a + b + 1, ab + a, ab + b, ab}, below;
      PV x, y;
      R(q, 4) x.push_back({e[q], below}), y.push_back({e[q], g[q]}), below += g[q];
      le = dot({{dot(x), all}, {dot(y), le}});
      all = all * below;
    }
    return le;
  }
  static LV pair(const L &r, const L &y) { L p = r * y; return {p + r + y + 1, p}; }
  // eq(y, n) for the bits of n from top up to m0, with n = 2^top + (zeros above top)
  L region(const L *y, int top) {
    L x = y[top];
    for (int b = top + 1; b <= s.m0(); b++) x = x * (y[b] + 1);
    return x;
  }
  // digest: two words that fix the record and the prefixes. sp = floor(size / 3). top: the values of nodes 0 to 3
  EpochV(Vf &t, const EShape &s, const void *key, LV digest, L sp, LV top, vector<LV> pt) : s(s), t(t) {
    int m = s.m0() + 1, odd = s.m0() & 1;
    OpenShape os = eopen(s);
    sec = "start";
    t.pe = digest;
    t.pe.push_back(sp);
    R(i, 2 << odd) t.pe.push_back(top[(2 << odd) + i]);
    for (auto &p : pt) t.pe.insert(t.pe.end(), p.begin(), p.end());
    t.pe.resize(t.pe.size() + 1 & -2); // the root then fills one half of a block
    Root root = open_root(t, 0, 3 << os.mu[0] - 2, 0);
    share = t.rcv(s.slices());
    th = t.raw(PREFIX_BITS, 1)[0];
    LV pre = t.rcv(128), c = t.raw(0, m + 8), r(&c[0], &c[m]), u = eql(&c[m], 8), val = t.rcv(128);
    R(i, 32) value += sc(pre[96 + i], (u128)1 << i);
    value = cm(value);
    // the outputs are the values, plus a constant at nodes past the end
    L dead[2] = {r[m - 1] + 1, r[m - 1]}, v = dot(&eql(&c[m], 7)[0], &val[0], 128);
    for (int d = 0; d < m; d += 2) {
      vector<LV> f;
      R(b, m - 1 - d) f.push_back({r[b] + 1, r[b]});
      dead[!d] += region(&r[0], m - 1 - d) * upto(f, sp, d);
    }
    R(j, 2) {
      u64 h[4];
      padding_hash(h, key, j);
      LV k;
      R(p, 256) if (h[p / 64] >> p % 64 & 1) k.push_back(u[p]);
      v = dot({{dead[j], sum(&k[0], k.size())}}, v);
    }
    LV low = eql(&r[0], 2);
    L hi = 1;
    for (int b = 2; b < m; b++) hi = hi * (r[b] + 1);
    for (int x = 1 << odd; x < 2 << odd; x++) {
      PV p;
      R(i, 256) p.push_back({u[i], bit(top[2 * x + i / 128], i % 128)});
      v = dot({{hi * low[x], dot(p)}}, v);
    }
    LV vp = r, a, rho; // the point of the claim on values is (c[m + 7], r)
    for (int l = 11; l >= 0; l--) {
      sec = "layers";
      R(z, 64) if (RC[12 + l] >> z & 1) v += u[z];
      rho.assign(m, L());
      R(i, m) {
        int b = i < 6 ? 3 + i : i < 9 ? i - 6 : i;
        LV g = t.rcv(2);
        L x = rho[b] = t.raw(0, 1)[0];
        v = dot({{r[b], g[0] + g[1]}, {x, g[0]}, {frob(x, 1), g[1]}}, v);
      }
      if (l) a = t.rcv(1600);
      else { // the key, the tag and the capacity are public
        u64 k[25], z[16] = {};
        absorb(k, key, z, 4ULL << 48, 0x2B);
        LV x = t.rcv(1024);
        a.clear();
        R(p, 1600) a.push_back(p >= 256 && p < 1280 ? x[p - 256] : p == 1328 ? rho[m - 1] + 1 : L((int)(k[p / 64] >> p % 64 & 1)));
      }
      LV col(320), b(1600);
      R(x, 5) R(z, 64) { R(y, 5) col[64 * x + z] += a[64 * (x + 5 * y) + z]; col[64 * x + z] = cm(col[64 * x + z]); }
      R(x, 5) R(y, 5) R(z, 64)
        b[64 * PIx(x, y) + (z + RHO[x + 5 * y] & 63)] = a[64 * (x + 5 * y) + z] + col[64 * ((x + 4) % 5) + z] + col[64 * ((x + 1) % 5) + (z + 63 & 63)];
      PV p;
      R(i, u.size()) {
        int e = i / 64, y = e / 5 * 5;
        p.push_back({u[i], dot({{b[64 * (y + (e + 1) % 5) + i % 64] + 1, b[64 * (y + (e + 2) % 5) + i % 64]}}, b[i])});
      }
      CK(30, dot(p) + v);
      r = rho;
      if (l) {
        LV w = t.raw(0, 11);
        u = eql(&w[0], 11, 1600);
        v = dot(&u[0], &a[0], 1600);
      }
    }
    sec = "switch";
    c.erase(c.begin(), c.begin() + m);
    LV tau = t.raw(0, 5), e3 = eql(&tau[0], 3), sum_, sg = t.raw(0, 7 + s.slices() + 8), es = eql(&sg[0], 7);
    if (DEL == 33) tau[3] = L(); // the claims on the sums of values
    R(i, 128) {
      PV p{{tau[3], val[i]}, {tau[4], pre[i]}};
      R(k, 8) p.push_back({e3[k], a[256 + 128 * k + i]});
      sum_.push_back(dot(p));
    }
    PV p;
    R(i, 128) {
      LV x;
      R(k, 128) x.push_back(sc(sum_[k], fr((u128)1 << k, i)));
      p.push_back({es[i], frob(cm(sum(&x[0], 128)), 128 - i)});
    }
    L *mu_ = &sg[7], *nu = mu_ + s.slices();
    if (DEL != 31) R(j, s.slices()) p.push_back({mu_[j], share[j]});
    open_verify(t, os, {root}, dot(p), [&](const LV &y0) {
      sec = "weights";
      LV y = y0;
      y.back() += 1; // the leaves come first in the commitment
      const L *n = &y[3];
      int cl = s.c();
      L up = (y[m + 1] + 1) * (y[m + 2] + 1), first = y[0] * (y[1] + 1) * (y[2] + 1) * n[m - 1];
      R(b, cl) first = first * (n[b] + 1);
      PV q;
      R(i, 128) {
        int j = 128 - i;
        L x = 1, w = frob(tau[3], j) * (frob(c[7], j) + y[0] + 1), z = frob(tau[4], j);
        R(b, 3) x = x * (frob(tau[b], j) + y[b] + 1);
        R(b, m) x = x * (frob(rho[b], j) + n[b] + 1), w = w * (frob(vp[b], j) + y[1 + b] + 1);
        R(b, s.lgR) z = z * dot({{n[cl + b], frob(th, j + b) + 1}}, 1);
        q.push_back({es[i], dot({{w, up}, {z, first}}, x)});
      }
      LV ek = eql(&y[0], 3), ec = eql(n, cl);
      if (DEL != 32) { // node 0 has the input 0
        L z = dot(nu, &ek[0], 8);
        R(b, m) z = z * (n[b] + 1);
        q.push_back({z, 1});
      }
      R(j, DEL == 31 ? 0 : s.slices()) {
        LV ew = eql(&pt[j][0], 5);
        const L *rr = &pt[j][5];
        PV x, o;
        map<int, PV> byleaf;
        R(i, 32) {
          int u = (32 * j + i) / 2, a = min(u / 3, (1 << cl) - 1);
          if (u < s.own()) byleaf[a].push_back({ew[i], ek[2 * (u - 3 * a) + (i & 1)]});
        }
        for (auto &g : byleaf) x.push_back({ec[g.first], dot(g.second)});
        vector<LV> f;
        R(b, s.lgR) f.push_back(pair(rr[b], n[cl + b]));
        if (x.size()) o.push_back({dot(x) * n[m - 1], upto(f, sp, cl)});
        for (int l = 2; l < s.hc; l++) {
          int lo = max(0, 2 * (l - 2) - s.lgm), w = s.sibs(l) == 2 ? 1 : 2, any = 0; // bits lo .. lo + w - 1 of the row give q
          LV g, eq_ = eql(rr + lo, w);
          R(h, 1 << w) {
            x.clear();
            R(k, 2 * s.sibs(l)) {
              int i = 2 * s.at(l) + k - 32 * j;
              if (i >= 0 && i < 32) x.push_back({ew[i], ek[2 * s.child(l, h << 2 - w, k / 2) + (k & 1)]}), any = 1;
            }
            g.push_back(eq_[h] * dot(x));
          }
          if (!any) continue;
          f.clear();
          R(b, lo) f.push_back({rr[b] + 1, rr[b]});
          f.push_back(g);
          for (int b = lo + w; b < s.lgR; b++) f.push_back(pair(rr[b], n[b - lo - w]));
          o.push_back({region(n, s.lgR - lo - w), upto(f, sp, cl)});
        }
        q.push_back({mu_[j], dot(o)});
      }
      return dot(q);
    });
  }
};
