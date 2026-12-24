// layer 0 for a slot-form program over GF(2^128): BLAKE3 calls (adders in pairs) and rows
extern "C" {
void *nx_open(const u8 *, const u8 *, const u8 *, u32 *, void *), nx_tabs(void *, void *),
    *nx_load(const char *, const char *, const char *), *nx_wit(void *, const u8 *, long, const u8 *, int, long, u64);
long nx_eq(const char *, void **);
}
#include "seal_tables.h"
#include "../recursive-design/master_table.h"
static const u8 *p0, *e0; // program 0 of the image
extern "C" {
long nt_len();
int nt_open(const u32 *, const u8 *, const u8 *, const u8 *, u32 *);
void nt_tabs(const u32 *, void *, const u8 *, long, long, const u8 *, long),
    nt_fmt(const char *, int, const char *, const char *), nt_load(const char *, const char *, const u8 *, int),
    *nt_wit(const u8 *, long, long, const u8 *, int, const u8 *, long *, int, long, u64);
}
struct T3 {
  u64 job, bit;
  F co;
};
struct Lg {
  vector<F> d, iv;
  void init(const GF &k, vector<F> p) {
    d = p;
    iv = p;
    for (size_t i = 0; i < d.size(); i++) {
      F x = 1;
      for (size_t j = 0; j < d.size(); j++)
        if (i != j) x = k.mul(x, d[i] ^ d[j]);
      iv[i] = k.inv(x);
    }
  }
  vector<F> at(const GF &k, F z) const {
    int n = d.size();
    vector<F> o(n);
    F a = 1;
    for (int i = 0; i < n; i++) o[i] = k.mul(a, iv[i]), a = k.mul(a, z ^ d[i]);
    a = 1;
    for (int i = n; i--;) o[i] = k.mul(o[i], a), a = k.mul(a, z ^ d[i]);
    return o;
  }
};
struct Pre {
  int nb, hw, nw, TR, NU, G = 0;
  vector<u32> pos, ct, ps, pg, rc, vm;
  vector<array<u32, 6>> cw;
  typedef vector<pair<int, int>> S;
  S ad[112][7];
  F em[256];
  alignas(64) u8 EX[4][256][64];
  Lg lsk, l32;
  map<int, Lg> lg;
  vector<u32> dw, di, fo, fu, ao, au, wo, wu, pa;
  u32 xd[8];
  template <class T> static void csr(size_t n, int w, vector<u32> &o, vector<u32> &u, T it) {
    o.assign(n + 2, 0);
    it([&](u32 k, u32, u32) { o[k + 2]++; });
    for (size_t i = 2; i < n + 2; i++) o[i] += o[i - 1];
    u.resize(w * o[n + 1]);
    it([&](u32 k, u32 a, u32 b) {
      u32 p = o[k + 1]++;
      u[w * p] = a;
      if (w > 1) u[w * p + 1] = b;
    });
  }
  const Lg &L(int n) {
    auto &l = lg[n];
    if (l.d.empty()) {
      vector<F> p(n);
      for (int i = 0; i < n; i++) p[i] = i;
      l.init(field(128), p);
    }
    return l;
  }
  u32 H[16], cfd[8], nword, npub, nform, natom;
  UV<F> coef, view, w, fv;
  vector<u32> A, B, eo, en, ro, cl, ops;
  vector<F *> vt;
  u32 node, rank, kt[8], sg[11], top, ta[9];
  void *nv_, *np_ = 0;
  long mg = 0;
  Cy *cy = 0;
  u32 pad0, npad;
  u32 cut, sh, nl, kc, ntv = 0;
  void table(const u8 *t, size_t n, const u8 *l, size_t m) {
    for (size_t k = 0, a = 2u << H[14] - 7; k < ntv; k++) {
      for (size_t b = 0, i; b < 128; b++) {
        F &o = view[128 * (1 + k) + b] = 0;
        if (k < a)
          i = k / 2 * 128 + b, memcpy(&o, t + 32 * (i < n ? i : 0) + k % 2 * 16, 16);
        else if ((i = (k - a) / 4 * 128 + b) < m)
          memcpy(&o, l + 64 * i + (k - a) % 4 * 16, 16);
      }
      vm[1 + k] = -1;
    }
    if (vt.size()) {
      _Pragma("omp parallel for")
      for (u32 i = 16; i < 16 * ntv + 16; i++) tab(i);
    }
  } // anchors filled with entry 0, the list with 0
  void tab(size_t i) {
    F *&t = vt[i];
    if (!t) t = (F *)aligned_alloc(64, 4096);
    t[0] = 0;
    for (int b = 0; b < 8; b++)
      for (int j = 0; j < 1 << b; j++) t[j | 1 << b] = t[j] ^ view[8 * i + b];
  }
  Pre(int nw, size_t k)
      : nb((k + nw - 1) / nw), hw(nw - 10), nw(nw), npub(0), npad(0), kc(1) {} // a table of plain words
  Pre(const u8 *p, const u8 *e, u32 npad, const u8 *nb_, u32 kc, Pre *s0 = 0) : npad(npad), kc(kc) {
    const GF &k = field(128);
    if (k.low != 0x87) exit(2);
    auto raw = [&](void *o, size_t n) {
      BAD(n > size_t(e - p))
      memcpy(o, p, n);
      p += n;
    };
    auto vi = [&] {
      u64 x = 0;
      for (int s = 0;; s += 7) {
        BAD(p == e || s > 35)
        x |= (u64)(*p & 127) << s;
        if (*p++ < 128) return x;
      }
    };
    auto zz = [&] {
      u64 x = vi();
      return long(x >> 1 ^ -(x & 1));
    };
    raw(H, 64);
    raw(cfd, 32);
    top = H[0] == 0x3642504b;
    node = top || H[0] == 0x3542504b;
    u32 pre[156] = {}, fh[16], lb = 7 + node, cyc = H[0] == 0x3442504b;
    if (cyc)
      memcpy(pre, cfd, 32), raw(pre + 8, 64);
    else
      raw(pre, 560 + 64 * node);
    rank = cyc ? 40 : node ? pre[92] : 1;
    if (top) {
      u64 n, m;
      BAD(e - p < 44)
      memcpy(&n, e - 8, 8);
      memcpy(&m, e0 - 8, 8);
      BAD(n > e - p - 44 || m > e0 - p0 - 8 || p0[3] != 54 || n && e != e0 || rank != 2 || pre[93] > 6 ||
          H[15] != 1 << pre[93] || H[12] != pre[107] || H[12] - 7 > 5)
      e -= n + 44;
      memcpy(ta, e, 36);
      BAD(!nt_open(ta, e0 - 8 - m, e0 - 8, (u8 *)(pre + 132), sg))
    }
    UV<u8> ub;
    if (top || !cyc) {
      u64 n = vi(), i = 0;
      BAD(n >> 26)
      ub.resize(n + 1);
      for (;;) {
        u64 l = vi();
        BAD(l > n - i)
        raw(&ub[i], l);
        if ((i += l) == n && p == e) break;
        l = vi();
        u64 d = vi();
        BAD(!l || l > n - i || d - 1 >= i)
        if (d >= l)
          memcpy(&ub[i], &ub[i - d], l), i += l;
        else
          for (; l--; i++) ub[i] = ub[i - d];
      }
      p = &ub[0];
      e = p + n;
    }
    auto z0 = [&](u64 x, long &p) {
      return node - top || cyc ? p += long(x >> 1 ^ -(x & 1)) : x ? p += x & 1 ? x / 2 : -(x / 2) : 0;
    }; // the body is literals and copies; 0 = word or form 0, else a step
    memcpy(fh, IV, 32);
    for (int i = 0; i <= lb; i++) {
      u32 m[16] = {};
      memcpy(m, pre + 16 * i, i < lb ? 64 : 48);
      b3c(fh, m, 0, i < lb ? 64 : 48, i < lb ? !i : 10, fh);
    }
#if !defined(TOY) && !defined(NO_CHILD)
    if (!cyc)
      BAD(memcmp(fh, cfd, 32) || memcmp(pre + 8, nb_, 16) ||
          !top && pre[93] + 3 != (node ? 3 : H[12])) // the child's FD opens on this net, branch and size
#endif
    for (int i = 1; i < 12; i++) BAD(H[i] >> 23)
    nword = H[1];
    npub = H[2];
    nb = H[3];
    nform = H[4];
    G = H[6];
    u32 ne = H[5], np = H[7], nv = H[8], nc = H[9];
    sh = H[0] == 0x3342504b;
    nl = npub - 1;
    BAD((cut = sh || H[0] == 0x3242504b) + (H[0] == 0x3142504b) + node + cyc != 1 ||
        node + cyc && (H[14] || H[13] != 8 || rank > 127) || kc - 1 >= (sh ? min(16u, H[15]) : 1 + 15 * TY) || !nb ||
        !nv || nv > 4095 || !nc || !nform || npub > nword || H[12] > 14 || H[13] != 4 && H[13] != 8 || H[14] > 14 ||
        H[15] - 1 > 63 || !H[14] && !top && H[15] != 1 && (!node || H[15] != 2 && H[15] != 4) ||
        s0 && (node != 1 || memcmp(cfd, s0->cfd, 32) || !npad && H[12] != s0->H[12]) ||
        npub != (cyc || sh ? max(2u, npub)
                 : top     ? 28
                 : node    ? 41 + 2 * H[15]
                 : cut     ? 1 + (H[15] << H[12] >> 7)
                 : H[14]   ? 1 + (5 * H[15] << H[12])
                           : 3 + (H[13] << H[12])) ||
        cut && (!H[14] || H[12] < 7 || npub > 129) ||
        H[14] && (H[14] < 8 || H[13] != 8 || nv <= (ntv = (2u << H[14] - 7) + 4 * cut * (npub - 1))))
    vector<array<u32, 4>> c4(H[10]);
    raw(c4.data(), 16 * H[10]);
    for (auto &c : c4)
      BAD((c[0] >> 16 != rank || (c[0] & 255) - 1 > 4 + (H[14] || node - top) || c[1] != 0x7170 || c[2] != 64 ||
           c[3] != 27) &&
          (!H[14] || c != array<u32, 4>{0, 0, 64, 10}) &&
          (!node || !npad || c[0] | c[1] || c[2] != 64 || c[3] % 10 || c[3] > 10 || !++mg) &&
          (!cyc || (c[0] > 63 || c[1] || c[2] > 64 || c[3] / 16 != 1) && c != array<u32, 4>{0, 0, 40, 75}))
    if (top)
      for (auto &c : c4) BAD(c[0] >> 16 != 2 || (c[0] & 255) - 1 > 4 || c[1] != 0x7170)
    coef.resize(nc);
    raw(&coef[0], 16 * nc);
    view.assign(128 * nv, 0);
    vm.assign(nv, 0);
    for (u32 v = 0; v < nv; v++) {
      F m;
      raw(&m, 16);
      for (int i = 0; i < 128; i++)
        if (m >> i & 1) raw(&view[128 * v + i], 16), vm[v] |= 1u << i / 4;
    }
    for (int i = 0; i < 128; i++) BAD(view[i] != (F)1 << i)
    BAD(coef[0] != 1)
#if !defined(TOY) && !defined(NO_CHILD)
    b3c(IV, pre + 124 + 16 * node, 0, 64, 1, fh);
    memcpy(kt, fh, 32);
    for (int i = 0; i < 2 + 2 * (H[14] || mg); i++) {
      F y;
      memcpy(&y, i < 2 ? cfd + 4 * i : fh + 4 * i - 8, 16);
      BAD(!count(coef.begin(), coef.end(), y))
    } // FD and the chaining value of the tag block are constants of the program
#endif

    eo = {0, 0};
    en.reserve(3 * ne);
    {
      long w = 0;
      for (u32 f = 1; f < nform; f++) {
        long q = w;
        for (u64 n = vi(), j = 0; j < n; j++) {
          u64 x = vi(), v = x & 2 ? vi() : 0, c = x & 1 ? vi() : 0;
          u64 y = z0(x >> 2, q);
          BAD(y >= nword || v >= nv || c >= nc || v && y < npub)
          en.insert(en.end(), {(u32)y, (u32)v, (u32)c});
          if (!j) w = q;
        }
        eo.push_back(en.size() / 3);
      }
    }
    {
      long a = 0, b = 0, c = 0;
      ro = {0};
      A.reserve(np + 1);
      B.reserve(np + 1);
      pg.reserve(np + 1);
      for (int g = 0; g < G; g++) {
        u64 n = vi(), x = z0(vi(), c), y;
        BAD(x >= nform)
        rc.push_back(x);
        while (n--) {
          x = z0(vi(), a);
          y = z0(vi(), b);
          BAD(x >= nform || y >= nform)
          A.push_back(x);
          B.push_back(y);
          pg.push_back(g);
        }
        ro.push_back(A.size());
      }
    }
    BAD(A.size() != np || en.size() != 3 * ne)
    pad0 = nword;
    if (npad) {
      nword += npad;
      en.insert(en.end(), {pad0, 0, 0});
      eo.push_back(++ne);
      A.push_back(nform++);
      B.push_back(0);
      pg.push_back(0);
    } // pads: free words in no row; the first sits in an idle slot (pad; 0)
    if (sh) npub = 1;
    pos.assign(nword, -2);
    fill(pos.begin(), pos.begin() + npub, -1);
    {
      long s = 0;
      for (int n = 0; n < nb; n++) {
        u64 c = vi();
        BAD(c >= H[10])
        s += zz();
        for (int g = 0; g < 10; g++) {
          u64 w = g < 6 ? s + zz() : s + g - 6;
          BAD(w >= pad0 || pos[w] != -2u)
          pos[w] = n << 8 | g;
          cl.push_back(w);
        }
        ct.insert(ct.end(), IV, IV + 4);
        ct.insert(ct.end(), c4[c].begin(), c4[c].end());
      }
    }
    if (cyc) {
      cy = open_back_end(p, e, pre, nb_);
      BAD(npub != 3 + cy->ns + 3 * cy->nt * !!cy->G)
      node = 2;
    } else
      BAD(node - top ? !(nv_ = nx_open(p, e, (u8 *)(pre + 132), sg, s0 ? s0->nv_ : 0)) || sg[8] && H[15] > 1 ||
                           (sg[8] == 2) != (mg = !!mg) || s0 && memcmp(kt, s0->kt, 32)
                     : p != e)
    int n = 0;
    {
      vector<u32> lv(nword, nv), o, u;
      for (u32 e = 0; e < ne; e++)
        if (en[3 * e + 1]) lv[en[3 * e]] = min(lv[en[3 * e]], en[3 * e + 1]);
      csr(nv + 1, 1, o, u, [&](auto f) {
        for (u32 w = 0; w < nword; w++)
          if (pos[w] == -2u) f(lv[w], w, 0);
      });
      for (u32 w : u) pos[w] = n % nb << 8 | (10 + n / nb), n++;
    } // hints in order of their least view, then of number
    hw = (n + nb - 1) / nb;
    BAD(hw > 200)
    nw = 62 + hw;
    TR = 40 + 4 * hw;
    NU = 4 * nw;
    auto rl = [](S a, int r) {
      for (auto &t : a) t.second = (t.second + r) & 31;
      return a;
    };
    auto xr = [](S a, const S &b) {
      a.insert(a.end(), b.begin(), b.end());
      return a;
    };
    auto st = [&](int h, int i) {
      return S{{h < 0 ? (i < 8 ? i : NU + i - 8) : h == 13 ? 24 + i : TR + 16 * h + i, 0}};
    };
    for (int h = 0; h < 14; h++)
      for (int g = 0; g < 4; g++) {
        auto *I = GI[h % 2 * 4 + g];
        S a0 = st(h - 1, I[0]), b0 = st(h - 1, I[1]), c0 = st(h - 1, I[2]), d0 = st(h - 1, I[3]), a2 = st(h, I[0]),
          b2 = st(h, I[1]), c2 = st(h, I[2]), d2 = st(h, I[3]), d1 = xr(rl(d2, 8), a2), b1 = xr(rl(b2, 7), c2),
          a1 = xr(rl(d1, 16), d0), c1 = xr(rl(b1, 12), b0), mx{{8 + SCH[h / 2][h % 2 * 8 + 2 * g], 0}},
          my{{8 + SCH[h / 2][h % 2 * 8 + 2 * g + 1], 0}};
        S z[14] = {a0, b0, mx, a1, c0, d1, c1, a1, b1, my, a2, c1, d2, c2};
        for (int i = 0; i < 14; i++) ad[8 * h + 2 * g + i / 7][i % 7] = z[i];
      } // pair p: x + y + z = s, then u + v = w. Slots p, 112 + p, 224 + p have the row of the first adder, and 336 + p that of the second
    F g = 1, b0 = 2;
    for (F y = 1;; y = k.mul(y, g)) {
      if (y == 1) {
        F b = b0++;
        g = 1;
        for (int i = 0; i < 128; i++) {
          if (i % 8 == 0) g = k.mul(g, b);
          b = k.mul(b, b);
        }
        continue;
      }
      F y2 = k.mul(y, y), y4 = k.mul(y2, y2);
      if (!(k.mul(y4, y4) ^ y4 ^ k.mul(y2, y) ^ y ^ 1)) {
        em[0] = 0;
        F t = 1;
        for (int i = 0; i < 8; i++, t = k.mul(t, y))
          for (int j = 0; j < 1 << i; j++) em[j | 1 << i] = em[j] ^ t;
        break;
      }
    }
    lsk.init(k, vector<F>(em, em + 94));
    l32.init(k, vector<F>(em, em + 32));
    memset(EX, 0, sizeof EX);
    for (int t = 0; t < 64; t++) {
      auto l = l32.at(k, em[32 + t]);
      for (int i = 0; i < 32; i++) {
        int v = find(em, em + 256, l[i]) - em;
        if (v > 255) exit(2);
        for (int j = 0; j < 256; j++)
          if (j >> i % 8 & 1) EX[i / 8][j][t] ^= v;
      }
    }
    {
      vector<u32> o, u;
      csr(nword, 1, o, u, [&](auto f) {
        for (u32 i = 0; i < ne; i++)
          if (en[3 * i + 1]) f(en[3 * i], en[3 * i + 1], 0);
      });
      di.assign(nword, 0);
      for (u32 w = 0; w < nword; w++)
        if (o[w] < o[w + 1]) {
          auto a = &u[o[w]], b = &u[0] + o[w + 1];
          sort(a, b);
          dw.push_back(w);
          wo.push_back(di[w] = wu.size());
          wu.insert(wu.end(), a, unique(a, b));
        }
      wo.push_back(wu.size());
    }
    u32 n0 = (10 + hw) * nb + npub;
    natom = n0 + wu.size();
    pa.resize(ne);
    for (u32 e = 0; e < ne; e++) {
      u32 w = en[3 * e], v = en[3 * e + 1], a = di[w];
      if (v)
        while (wu[a] != v) a++;
      pa[e] = v ? n0 + a : w < npub ? n0 - npub + w : (pos[w] & 255) * nb + (pos[w] >> 8);
    }
    vb.assign(nv, -1);
    for (u32 v = 1 + ntv; v < nv; v++)
      if (count(&view[128 * v], &view[128 * v] + 128, 0) == 127 && count(&view[128 * v], &view[128 * v] + 128, 1))
        vb[v] = find(&view[128 * v], &view[128 * v] + 128, 1) - &view[128 * v];
    // V: a form that is one atom is that atom; other entries in two flat lists. Words read only through runs of table
    // views (b side, one row a run) are listed in tr
    vector<u32> al(nform), us(nform, 0);
    for (u32 f = 0; f < nform; f++) {
      bool o = eo[f + 1] - eo[f] == 1 && !en[3 * eo[f] + 2];
      al[f] = o ? pa[eo[f]] : natom + nal++;
      if (!o)
        for (u32 e = eo[f]; e < eo[f + 1]; e++)
          if (en[3 * e + 2])
            l1.insert(l1.end(), {al[f], pa[e], en[3 * e + 2]});
          else
            l0.insert(l0.end(), {al[f], pa[e]});
    }
    while (l1.size() % 12) l1.insert(l1.end(), {natom, natom, 0});
    for (u32 x : A) A1.push_back(al[x]), us[x]++;
    for (u32 x : B) B1.push_back(al[x]), us[x]++;
    for (u32 x : rc) C1.push_back(al[x]), us[x]++;
    A1.resize(A1.size() + 96);
    B1.resize(A1.size());
    tr.assign(4 * dw.size(), -1);
    if (ntv) {
      vector<u32> ca(natom, 0);
      for (u32 e = 0; e < ne; e++) ca[pa[e]]++;
      for (u32 u = 0; u < A.size(); u++)
        if (u32 a = B1[u] - n0; a < wu.size() && wu[a] <= ntv) {
          u32 f = wu[a] > 2u << H[14] - 7, w = 2 << f, nt = f ? nl : 1 << H[14] - 7,
              e = wu[a] - 1 - (2 * f << H[14] - 7), k = 0;
          if (e >= w || u + nt > A.size()) continue;
          u32 d = upper_bound(wo.begin(), wo.end(), a) - wo.begin() - 1;
          if (wo[d + 1] - wo[d] == w * nt && a == wo[d] + e)
            for (; k < nt && B1[u + k] == n0 + a + w * k && wu[a + w * k] == wu[a] + w * k && us[B[u + k]] == 1 &&
                   ca[n0 + a + w * k] == 1 && pg[u + k] == pg[u] && A1[u + k] - n0 < wu.size() &&
                   vb[wu[A1[u + k] - n0]] == k && en[3 * eo[A[u + k]]] == en[3 * eo[A[u]]];)
              k++;
          if (k == nt && nt > 1) tr[4 * d + e] = u;
        }
      for (u32 d = 0; d < dw.size(); d++) {
        u32 w = wu[wo[d]] > 1 ? 4 : 2, *t = &tr[4 * d];
        if (~t[0] && ~t[1] && ~t[w - 2] && ~t[w - 1])
          for (u32 i = 0; i < wo[d + 1] - wo[d]; i++) B1[t[i % w] + i / w] = natom + nal + i / w % 8;
        else
          fill(t, t + 4, -1);
      }
      for (u32 u = 0; u < A.size(); u++)
        if ((B1[u] >= natom + nal) == rg.size() % 2) rg.push_back(u);
      lone.assign(dw.size(), 1);
      for (u32 u = 0; u < 2 * A.size() + G + ne; u++)
        if (u32 n = A.size(), a = (u < n           ? B1[u] >= natom + nal ? 0 : A1[u]
                                             : u < 2 * n ? B1[u - n]
                                   : u < 2 * n + G ? C1[u - 2 * n]
                                                   : 0) -
                                  n0;
            a < wu.size())
          ca[n0 + a] = -1;
      for (u32 i = 1; i < l0.size(); i += 2) ca[l0[i]] = -1;
      for (u32 i = 1; i < l1.size(); i += 3)
        if (l1[i] < natom) ca[l1[i]] = -1;
      for (u32 d = 0; d < dw.size(); d++)
        for (u32 a = wo[d]; a < wo[d + 1]; a++)
          if (!~ca[n0 + a]) lone[d] = 0;
    }
    if (rg.empty()) rg = {0};
    if (rg.size() % 2) rg.push_back(A.size());
  }
  vector<u32> rg;
  vector<u8> lone; // slots outside runs; words whose views are read in runs only
  map<u32, vector<u32>> gr;
  vector<u8> gm;
  void groups() {
    if (gm.size()) return;
    gm.assign(wu.size() + 1, 0);
    for (u32 d = 0; d < dw.size(); d++)
      for (u32 a = wo[d]; a < wo[d + 1]; a++)
        if (vb[wu[a]] < 0 && wu[a] > ntv) {
          auto &g = gr[wu[a] << 8 | pos[dw[d]] & 255];
          g.push_back(a);
          g.push_back(pos[dw[d]] >> 8);
        }
    for (auto i = gr.begin(); i != gr.end();)
      if (auto &g = i->second; g.size() < 48)
        i = gr.erase(i);
      else {
        for (size_t j = 0; j < g.size(); j += 2) gm[g[j]] = 1;
        i++;
      }
  } // V: 24 or more atoms of one view at one place share a map
  vector<u32> l0, l1, A1, B1, C1, tr;
  vector<int> vb;
  u32 nal = 0;
  void par() {
    if (fo.size()) return;
    u32 np = A.size();
    csr(nform, 1, fo, fu, [&](auto f) {
      for (u32 u = 0; u < np; u++) f(A[u], u, 0), f(B[u], np + u, 0);
      for (int g = 0; g < G; g++) f(rc[g], 2 * np + g, 0);
    });
    csr(natom, 2, ao, au, [&](auto g) {
      for (u32 f = 1; f < nform; f++)
        if (fo[f + 1] > fo[f])
          for (u32 e = eo[f]; e < eo[f + 1]; e++) g(pa[e], f, en[3 * e + 2]);
    });
  }
  // prover: runs the rows on a batch proof in the order of ops; returns the number of false rows. Word cw is shifted by
  // cd where it is defined (tests)
  long run(const u8 *in, const F *pub, long cw = -1, F cd = 0, const F *ws = 0) {
    if (vt.empty()) {
      w.resize((size_t)kc * nword + 8);
      fv.resize((size_t)kc * nform + 8);
      vt.resize(16 * vm.size());
      for (size_t i = 16; i < vt.size(); i++)
        if (vm[i / 16] >> i % 16 * 2 & 3) tab(i);
    }
    long bad = 0;
    _Pragma("omp parallel for reduction(+:bad)")
    for (size_t y = 0; y < kc; y++)
      bad += run1(in + y * H[11], pub, y == cd % kc ? cw : -1, cd, &w[y * nword], &fv[y * nform], ws);
#ifdef HOOKS
    if (getenv("PARITY")) // control: with their rows deleted, the parity words are free
      for (u32 j = 1; j <= nl * sh; j++) w[j] ^= par_(j, pub);
#endif
    for (u32 j = 1; j <= nl * sh; j++) bad += par_(j, pub) != 0;
    return bad;
  }
  F par_(u32 j, const F *pub) {
    F s = pub[j];
    for (size_t y = 0; y < kc; y++) s ^= w[y * nword + j];
    return s;
  }
  long run1(const u8 *in, const F *pub, long cw, F cd, F *w, F *fv, const F *ws) {
    const GF &k = field(128);
    memset(&w[0], 0, 16L * nword);
    memcpy(&w[0], pub, 16 * npub);
    fv[0] = 0;
    u32 fi = 1;
    long bad = 0;
    auto ev = [&](u32 n) {
      for (; fi < n; fi++) {
        X s = _mm_setzero_si128();
        for (const u32 *e = &en[3 * eo[fi]], *z = &en[0] + 3 * eo[fi + 1]; e < z; e += 3) {
          X a = toX(w[*e]);
          if (e[1]) {
            a ^= a;
            for (u32 l = (vm[e[1]] | vm[e[1]] >> 1) & 0x55555555; l; l &= l - 1) {
              int b = __builtin_ctz(l) / 2;
              a ^= toX(vt[16 * e[1] + b][((u8 *)&w[*e])[b]]);
            }
          }
          s ^= e[2] ? k.mulX(a, toX(coef[e[2]])) : a;
        }
        fv[fi] = toF(s);
      }
    };
    if (ws) {
      memcpy(&w[npub], ws + npub, 16L * (pad0 - npub));
      ev(nform);
      for (int g = 0; g < G; g++) {
        F y = fv[rc[g]];
        for (u32 u = ro[g]; u < ro[g + 1]; u++) y ^= k.mul(fv[A[u]], fv[B[u]]);
        bad += y != 0;
      }
      return bad;
    } // node: words from its own interpreter
    for (const u32 *p = &ops[0]; *p; p += *p == 1 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5) {
      if (*p == 1) {
        memcpy(&w[p[1]], in, p[2]);
        in += p[2];
        if (~p[3]) w[p[1]] ^= coef[p[3]];
      }
      if (*p == 2) {
        ev(p[4]);
        X l = toX(fv[rc[p[1]]]), m = _mm_setzero_si128(), h = m;
        for (u32 u = ro[p[1]]; u < ro[p[1] + 1]; u++) {
          X a = toX(fv[A[u]]), b = toX(fv[B[u]]);
          l ^= CL(a, b, 0);
          m ^= CL(a, b, 1) ^ CL(a, b, 16);
          h ^= CL(a, b, 17);
        }
        F y = toF(k.red(l, m, h));
        if (~p[3]) {
          if (p[3] == cw) y ^= cd, bad++;
          fv[rc[p[1]]] ^= w[p[3]] = y;
        } else
          bad += y != 0;
        continue;
      }
      if (*p == 4) ev(p[4]), w[p[1]] = k.mul(fv[p[2]], k.inv(fv[p[3]]));
      if (*p == 5) {
        ev(p[5]);
        int b = fv[p[2]] ? 2 : 0;
        w[p[1] + b] = fv[p[3]];
        w[p[1] + b + 1] = fv[p[4]];
        memcpy(&w[p[1] + 2 - b], in, 32);
        in += 32;
      }
      if (*p == 6) {
        F a[6], o[4], *s = &w[p[8]];
        for (int i = 0; i < 6; i++) a[i] = w[p[2 + i]];
        u32 *c = &ct[8 * p[1] + 4];
        b3c((u32 *)a, (u32 *)(a + 2), c[0] | (u64)c[1] << 32, c[2], c[3], (u32 *)o);
        s[0] = o[0] ^ (s[2] = o[2] ^ a[0]);
        s[1] = o[1] ^ (s[3] = o[3] ^ a[1]);
      } else if (cw - p[1] < (*p == 5 ? 4 : 1) && cw >= p[1])
        w[cw] ^= cd;
    }
    ev(nform);
    return bad;
  }
};
struct Io {
  Pre *p;
  const F *pub;
  bool P;
  long flip = -1;
  int ch = 0, ny = 0;
  Xof *rng = 0;
  function<void()> late;
};
struct H0 : Circ {
  Io *io;
  Pre &q;
  int kap, ns;
  size_t nt;
  vector<F> ka{1}, T, gam, al, g0;
  UV<F> Aw, Dv;
  vector<T3> terms;
  UV<u32> bk;
  F v = 0;
  H0(Io *i, int k) : io(i), q(*i->p), kap(k) {
    ns = (128 * q.nw + kap - 1) / kap;
    nt = q.kc * q.nb;
    W = (nt * ns + i->ny) * kap;
    J = 0;
    desc = "calls " + to_string(q.nb) + " words " + to_string(q.nw) + " products " + to_string(q.A.size()) + " rows " +
           to_string(q.G) + " dense " + to_string(q.dw.size());
    if (!io->P) return;
    if (q.npad) {
      for (u32 j = 0; j < q.npad; j++)
        q.w[q.pad0 + j] = FIXC && (!j || j + 1 == q.npad || MOFF == 4 && j == 40)
                              ? io->ch
                              : io->rng->get<F>() & (FIXC == 1 ? 15 : ~(F)0);
      q.fv[q.nform - 1] = q.w[q.pad0];
    }
    int st = q.NU + 8;
    bk.resize(nt * st + 64);
    pzr(&bk[0], 4 * bk.size());
    _Pragma("omp parallel for")
    for (u32 u = 0; u < q.nword; u++)
      if (~q.pos[u])
        for (size_t y = 0; y < q.kc; y++)
          memcpy(&bk[(y * q.nb + (q.pos[u] >> 8)) * st + 4 * (q.pos[u] & 255)], &q.w[y * q.nword + u], 16);
    if (kap < 128) w.assign(W / 64 + 8, 0);
    _Pragma("omp parallel for")
    for (int b = 0; b < nt; b++) {
      u32 *z = &bk[(size_t)b * st], s[16];
      memcpy(z + q.NU, &q.ct[8 * (b % q.nb)], 32);
      memcpy(s, z, 32);
      memcpy(s + 8, z + q.NU, 32);
      for (int h = 0; h < 14; h++) {
        for (int g = 0; g < 4; g++) {
          auto *I = GI[h % 2 * 4 + g];
          u32 &a = s[I[0]], &b = s[I[1]], &c = s[I[2]], &d = s[I[3]];
          for (int e = 0; e < 2; e++) {
            a += b + z[8 + SCH[h / 2][h % 2 * 8 + 2 * g + e]];
            d = rotr(d ^ a, e ? 8 : 16);
            c += d;
            b = rotr(b ^ c, e ? 7 : 12);
          }
        }
        if (h < 13) memcpy(z + q.TR + 16 * h, s, 64);
      }
    }
    if (io->flip >= 0) {
      long b = io->flip / 32 / q.NU % nt, j = io->flip / 32 % q.NU;
      if (j >= q.TR || j < 40) bk[b * st + j] ^= 1u << io->flip % 32;
    }
    for (int e = 0; e < 2 * (kap < 128); e++) _Pragma("omp parallel for")
    for (size_t b = e; b < nt; b += 2)
      for (int j = 0; j < 2 * q.nw; j++) {
        size_t p = b * ns * kap + 64 * j;
        u64 y = ((u64 *)&bk[b * st])[j];
        w[p / 64] |= y << (p % 64);
        if (p % 64) w[p / 64 + 1] |= y >> (64 - p % 64);
      }
    for (int j = 0; j < io->ny; j++) {
      yv.push_back(MOFF == 5 && j == 3 || FIXC == 2 ? 0 : field(kap).rnd(*io->rng));
      for (size_t b = 0, p = (nt * ns + j) * kap; b < kap % 128; b++, p++) w[p / 64] |= (u64)(yv[j] >> b & 1) << p % 64;
    }
  }
  vector<F> yv, yw;
  u32 pi = 1;
  bool jm = 0, wm = 0;
  UV<F> gw;
  ~H0() {
    if (wm) delete &q;
  }
  H0(Io *i, int k, int nw, size_t n, UV<F> &A, UV<F> &B) : io(i), q(*new Pre(nw, n)), kap(k) {
    wm = 1;
    if (nw < 10 || nw > 64) exit(2);
    ns = (128 * nw + kap - 1) / kap;
    nt = q.nb;
    W = nt * ns * kap;
    J = 0;
    desc = "words " + to_string(n);
    Aw.swap(A);
    gw.swap(B);
    al.assign(nt + 8, 0);
    gam.assign(128 * ns + 256, 0);
    xw.resize(1);
    if (!io->P) return;
    w.assign(W / 64 + 8, 0);
    for (size_t b = 0; b < nt; b++)
      for (int j = 0; j < 2 * nw; j++) {
        size_t p = b * ns * kap + 64 * j;
        u64 y = ((u64 *)&gw[j / 2 * nt + b])[j & 1];
        w[p / 64] |= y << (p % 64);
        if (p % 64) w[p / 64 + 1] |= y >> (64 - p % 64);
      }
  } // deep level: word u nb + i is word u of block i
  size_t ny(int) { return 0; }
  F top(Xof &, const GF &) { return 0; }
  F pre(int) { return 0; }
  void yu(int, u64 *, F *) {}
  F pull(int, const And &) { return 0; }
  F *flat() { return 0; }
  F truth() { return 0; }
  // weights on the bits of viewed word d, written to whole groups of 8; returns the mask of groups of 4
  vector<F> ly, lm, lam{1};
  bool fast;
  UV<F> tc;
  map<u32, UV<F>> tm;
  struct Gp {
    vector<F> w;
    vector<u32> c;
  };
  map<pair<const F *, int>, Gp> tg;
  size_t cy = 0;
  vector<vector<pair<u32, F>>> xw;
  void tog() {
    for (auto &e : xw[cy]) Aw[e.first] ^= e.second;
  }
  vector<F> img(const GF &K, const Map &ph) {
    Map t;
    t.build(&T[0], 128, 0);
    vector<F> o(128);
    F y = ka[cy];
    for (F &x : o) x = ph(t(y) << K.SH), y = field(128).xS(y);
    return o;
  } // client cy: weights are ka[cy] (Aw + xw[cy])
  u32 dense(size_t d, F *t) {
    const GF &k = field(128);
    const F *at = &Aw[(10 + q.hw) * q.nb + q.npub];
    u32 mk = 0, n = 0, a = q.wo[d], b = q.wo[d + 1], sl = ly.size() - 8, v0 = q.wu[a], ne = v0 > 1 ? 4 : 2,
        nt = (b - a) / ne;
    const F *p[520];
    F c[520];
    u32 vm[520];
    const u32 *tr = &q.tr[4 * d];
    auto go = [&](F *t) {
      for (int i = __builtin_ctz(mk) & -2; i < (33 - __builtin_clz(mk) & -2); i++) {
        Z l = _mm512_setzero_si512(), m = l, h = l;
        for (u32 e = 0; e < n; e++)
          if (vm[e] >> i & 1) {
            Z x = _mm512_broadcast_i32x4(toX(c[e])), y = LD(p[e] + 4 * i);
            l ^= CZ(x, y, 0);
            m = X3(m, CZ(x, y, 1), CZ(x, y, 16));
            h ^= CZ(x, y, 17);
          }
        STO(t + 4 * i, n ? k.red(l, m, h) : l);
      }
    };
    if (fast && (~tr[0] ? cy : q.lone[d])) return 0;
    if (~tr[0]) {
      if (nt > 2 * sl) exit(2);
      mk = -1;
      const F *s[12];
      F w[12];
      int z = 0;
      for (u32 e = 0; e < ne; e++)
        for (u32 k0 = 0, j = tr[e] % sl, i = 0, m; k0 < nt; k0 += m, j = 0, i++) {
          m = min(nt - k0, sl - j);
          _Pragma("omp critical(tm)")
          {
            auto &y = tm[j << 11 | k0 << 3 | e + ne];
            if (y.empty()) {
              y.resize(128);
              for (n = 0; n < m; n++) p[n] = &q.view[128 * (v0 + e + ne * (k0 + n))], c[n] = ly[j + n], vm[n] = -1;
              go(&y[0]);
            }
            s[z] = &y[0];
          }
          w[z++] = tc[12 * d + 3 * e + i];
          if (fast) {
            auto &y = tm[1 << 30 | j << 11 | k0 << 3 | e + ne];
            if (y.empty()) y.assign(128, 0), memcpy(&y[k0], &lm[j], 16 * m);
            u32 x = q.pos[q.en[3 * q.eo[q.A[tr[e]]]]];
            auto &g = tg[{&y[0], x & 255}];
            g.w.push_back(lam[tr[e] / sl + i]);
            g.c.push_back(x >> 8);
          }
        }
      if (fast) {
        u32 x = q.pos[q.dw[d]];
        for (n = 0; n < z; n++) {
          auto &g = tg[{s[n], x & 255}];
          g.w.push_back(w[n]);
          g.c.push_back(x >> 8);
        }
        return 0;
      }
      for (n = 0; n < z; n++) p[n] = s[n], c[n] = w[n], vm[n] = -1;
      go(t);
      return mk;
    } // sums over a run of table views are shared by all cells at one offset
    if (b - a > 520) exit(2);
    for (u32 e = a; e < b; e++)
      if (io->P || !q.gm[e]) {
        u32 v = q.wu[e];
        mk |= q.vm[v];
        if (q.vb[v] < 0) p[n] = &q.view[128 * v], c[n] = at[e], vm[n++] = q.vm[v];
      }
    if (!mk) return 0;
    go(t);
    if (n < b - a)
      for (u32 e = a; e < b; e++)
        if (int i = q.vb[q.wu[e]]; i >= 0) t[i] ^= at[e];
    return mk;
  }
  template <class LY> F post(LY &L, vector<F> m, int deg, int &j) {
    const GF &k = field(128);
    j = L.lastj;
    if (q.npad && io->P)
      for (F &x : m) x ^= q.w[q.pad0 + pi++];
    if (m.size()) j = L.hide("msg", vector<u8>((u8 *)&m[0], (u8 *)(&m[0] + m.size())), 128 * m.size(), deg, 128);
    return L.chal(m.size() ? "alg" : "tau", k, deg).template get<F>();
  }
  template <class LY> void front(LY &L) {
    if (wm) return L.jq(*this);
    const GF &k = field(128), &K = field(kap);
    Pre &x = q;
    bool P = io->P;
    if (!P && !q.node) io->late();
    VI ai = L.pp.g.V("ai"), ab = L.pp.g.V("ab");
    size_t Jn = 1, NB = 1, nb = q.nb, st = q.NU + 8;
    for (int a : ai) Jn *= a;
    for (auto y : {&ai, &ab})
      for (int a : *y)
        if (a < 2 || a > 60) exit(2);
    for (int a : ab) NB *= a;
    size_t sl = Jn - 448, np = q.A.size(), dg = 3 * NB + q.G;
    if (Jn < 449 || NB < nb || sl * NB < np || q.kc * dg + q.sh * q.nl > (size_t)L.pp.g.I("deg") ||
        L.pp.g.I("nb") != q.nb || L.pp.g.I("nw") != 2 * q.nw) {
      printf("grid nb=%d nw=%d products %zu deg %zu\n", q.nb, 2 * q.nw, np, dg);
      exit(2);
    }
    int j;
    F r = post(L, {}, L.pp.g.I("deg"), j);
    if (!r) throw Reject{"zero challenge"};
    L.md = L.p.I("vg", 0);
    vector<F> wi(448), m(62, 0);
    UV<F> rp(dg + 300), A, B, C, D;
    rp[0] = 1;
    for (int i = 1; i < 33; i++) rp[i] = k.mul(rp[i - 1], r);
    k.tabm(rp[32], &rp[0], &rp[32], dg);
    for (int i = 0; i < 448; i++) wi[i] = k.mul(rp[i / 336], (F)1 << i % 112);
    size_t kc = q.kc;
    vector<F> ro(kc + 1 + q.nl, 1);
    for (size_t y = 1; y < ro.size(); y++) ro[y] = k.mul(ro[y - 1], y > kc ? r : rp[dg]);
    if (kc > 1) ab.push_back(kc); // client y: exponents + y dg; parity row j: kc dg + j
    UV<u32> ab3;
    const F *fv = x.fv.data();
    if (P) {
      ab3.resize(nt * 1344);
      vector<F> ac(224 * 64, 0);
      _Pragma("omp parallel")
      {
        Z *c = amalloc<Z>(224 * 20), *pp = c + 224 * 16;
        memset(c, 0, 224 * 20 * 64);
        alignas(64) u64 t[4][16];
        alignas(64) F e8[8];
        for (int e = 0; e < 8; e++) e8[e] = q.em[1 << e];
        alignas(64) u8 ix[2][64];
        for (int h = 0; h < 2; h++)
          for (int o = 0; o < 8; o++)
            for (int u = 0; u < 8; u++) ix[h][o * 8 + 7 - u] = u * 16 + 8 * h + o;
        _Pragma("omp for schedule(dynamic,2)")
        for (size_t i0 = 0; i0 < nt; i0 += 4) {
          memset(t, 0, sizeof t);
          for (size_t i = i0; i < min(nt, i0 + 4); i++) {
            alignas(64) F y[8];
            k.tabm(k.mul(ro[i / nb], rp[i % nb * 3]), e8, y, 8);
            for (int h = 0; h < 2; h++)
              STO(t[i - i0] + 8 * h,
                  _mm512_gf2p8affine_epi64_epi8(_mm512_set1_epi64(0x0102040810204080ULL),
                                                _mm512_permutex2var_epi8(LD(y), LD(ix[h]), LD(y + 4)), 0));
            const u32 *z = &bk[i * st];
            for (int g = 0; g < 112; g++) {
              u32 y[7] = {}, *o = &ab3[i * 1344 + 3 * g], M = 0x7fffffff;
              for (int e = 0; e < 7; e++)
                for (auto &s : q.ad[g][e]) y[e] ^= rotr(z[s.first], -s.second & 31);
              u32 e = y[0] ^ y[1] ^ y[2] ^ y[3], cy = y[4] ^ y[5] ^ y[6];
              o[0] = 2 * (o[672] = (y[0] ^ y[2]) & M) & M;
              o[1] = 2 * (o[673] = (y[1] ^ y[2]) & M) & M;
              o[2] = o[337] = e;
              o[336] = (2 * y[2] ^ y[3]) & M;
              o[338] = (2 * y[2] ^ y[2] ^ e) & M ^ rotr(e, 1);
              o[674] = 0;
              o[1008] = (y[5] ^ y[6]) & M;
              o[1009] = (y[4] ^ y[6]) & M;
              o[1010] = cy & M ^ rotr(cy, 1);
              auto x = [&](int u) {
                return X3(LD(q.EX[0][o[u] & 255]), LD(q.EX[1][o[u] >> 8 & 255]), LD(q.EX[2][o[u] >> 16 & 255])) ^
                       LD(q.EX[3][o[u] >> 24]);
              };
              auto ml = [](Z a, Z b) { return _mm512_gf2p8mul_epi8(a, b); };
              Z t = ml(x(0), x(1));
              pp[4 * g + i - i0] = X3(t, ml(t ^ x(336), x(2)), ml(x(672), x(673))) ^ x(338);
              pp[448 + 4 * g + i - i0] = ml(x(1008), x(1009)) ^ x(1010);
            }
          }
          for (int g = 0; g < 224; g++) {
            Z a = pp[4 * g], b = pp[4 * g + 1], d = pp[4 * g + 2], e = pp[4 * g + 3];
            for (int u = 0; u < 16; u++)
              c[16 * g + u] = X3(X3(c[16 * g + u], GA(a, t[0][u]), GA(b, t[1][u])), GA(d, t[2][u]), GA(e, t[3][u]));
          }
        }
        vector<F> o(224 * 64);
        for (int g = 0; g < 224; g++)
          for (int u = 0; u < 16; u++)
            for (int l = 0; l < 64; l++) ((u8 *)&o[64 * g + l])[u] = ((u8 *)(c + 16 * g + u))[l];
        free(c);
        _Pragma("omp critical")
        for (int i = 0; i < 224 * 64; i += 4) STO(&ac[i], LD(&ac[i]) ^ LD(&o[i]));
      }
      for (int g = 0; g < 224; g++)
        for (int u = 0; u < 62; u++) m[u] ^= k.mul(wi[224 + g], ac[64 * g + u]);
    }
    F z = post(L, m, 93, j), vv = 0;
    {
      auto l = q.lsk.at(k, z);
      for (int u = 0; u < 62; u++) terms.push_back({(u64)j, 128u * u, l[32 + u]}), vv ^= k.mul(l[32 + u], m[u]);
    }
    auto Lz = q.l32.at(k, z);
    L.tick("f.skip");
    Map tz;
    vector<F> c00(kc, 0);
    auto blk = [&](size_t i, F *a) {
      F *b = a + Jn, *c = b + Jn, *d = c + Jn;
      memset(d, 0, 16 * Jn);
      size_t y = i / NB;
      i %= NB;
      const F *fv = &x.fv[y * x.nform];
      if (i < nb) {
        const u32 *o = &ab3[(y * nb + i) * 1344];
        const X *t = (X *)tz.T.data();
        auto ap = [&](u32 y) {
          return t[y & 255] ^ t[256 + (y >> 8 & 255)] ^ t[512 + (y >> 16 & 255)] ^ t[768 + (y >> 24)];
        };
        for (int g = 0; g < 448; g++, o += 3)
          ((X *)a)[g] = ap(o[0]), ((X *)b)[g] = ap(o[1]), ((X *)(g < 112 ? d : c))[g] = ap(o[2]);
        memset(c, 0, 1792);
        for (int g = 0; g < 448; g += 4) {
          Z w = LD(&wi[g]);
          STO(b + g, k.mulX(w, LD(b + g)));
          STO(c + g, k.mulX(w, LD(c + g)));
        }
      } else
        memset(a, 0, 7168), memset(b, 0, 7168), memset(c, 0, 7168);
      for (size_t j = 0, u = i * sl; j < sl; j++, u++) {
        c[448 + j] = 0;
        if (u < np)
          a[448 + j] = fv[q.A[u]], b[448 + j] = k.mul(rp[3 * NB + q.pg[u] - 3 * i], fv[q.B[u]]);
        else
          a[448 + j] = b[448 + j] = 0;
      }
      if (q.npad && (np - 1) / sl == i) d[448 + (np - 1) % sl] = q.w[y * q.nword + q.nword - 1];
      if (!i) c[0] ^= c00[y];
      return k.mul(ro[y], rp[3 * i]);
    };
    if (P) {
      tz.build(&Lz[0], 32, 0);
      for (size_t y = 0; y < kc; y++) _Pragma("omp parallel")
      {
        F s = 0;
        _Pragma("omp for")
        for (int g = 0; g < q.G; g++) s ^= k.mul(rp[3 * NB + g], fv[y * x.nform + q.rc[g]]);
        _Pragma("omp critical")
        c00[y] ^= s;
      }
      for (u32 j = 1; j <= q.nl * q.sh; j++) c00[0] ^= k.mul(ro[kc + j - 1], q.par_(j, io->pub));
    }
    // h[3(e a + u)..] ^= A[u] B[4e..4e+3] unreduced
    auto acc = [&](const F *A, const F *B, const F *C, size_t n, int a, Z *h, F *s) {
      int a4 = (a + 3) / 4;
      for (size_t i = 0; i < n; i++, A += a, B += a, C += a) {
        for (int e = 0; e < a4; e++) {
          Z y = LD(B + 4 * e);
          STO(s + 4 * e, LD(s + 4 * e) ^ LD(C + 4 * e));
          Z *o = h + 3 * a * e;
          for (int u = 0; u < a; u++, o += 3) {
            Z p = _mm512_broadcast_i32x4(toX(A[u]));
            o[0] ^= CZ(p, y, 0);
            o[1] = X3(o[1], CZ(p, y, 1), CZ(p, y, 16));
            o[2] ^= CZ(p, y, 17);
          }
        }
      }
    };
    auto cub = [&](const F *A, const F *B, const F *D, size_t n, int a, const F *la, const F *lb, Z *h) {
      int T = (3 * a + 1) / 4;
      for (size_t i = 0; i < n; i++, A += a, B += a, D += a)
        if (count(D, D + a, 0) < a)
          for (int t = 0; t < T; t++) {
            auto ev = [&](const F *x, const F *l) {
              if (la == lb && 4 * t + 4 <= a) return LD(x + 4 * t);
              Z lo = _mm512_setzero_si512(), m = lo, hi = lo;
              for (int u = 0; u < a; u++) {
                Z p = _mm512_broadcast_i32x4(toX(x[u])), y = LD(l + 4 * (u * T + t));
                lo ^= CZ(p, y, 0);
                m = X3(m, CZ(p, y, 1), CZ(p, y, 16));
                hi ^= CZ(p, y, 17);
              }
              return k.red(lo, m, hi);
            };
            h[t] ^= k.mulX(k.mulX(ev(A, la), ev(B, lb)), ev(D, la));
          }
    }; // sums of A B D' at the points 0..3a-3
    auto fld = [&](const F *A, size_t n, int a, const F *l, F *o) {
      for (size_t i = 0; i < n; i += 4) {
        Z lo = _mm512_setzero_si512(), m = lo, hi = lo;
        const X *p = (X *)(A + i * a);
        for (int u = 0; u < a; u++) {
          Z y = _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_loadu2_m128i(p + a + u, p + u)),
                                   _mm256_loadu2_m128i(p + 3 * a + u, p + 2 * a + u), 1),
            c = _mm512_broadcast_i32x4(toX(l[u]));
          lo ^= CZ(c, y, 0);
          m = X3(m, CZ(c, y, 1), CZ(c, y, 16));
          hi ^= CZ(c, y, 17);
        }
        _mm512_mask_storeu_epi64(o + i, n - i > 3 ? 255 : (1 << 2 * (n - i)) - 1, k.red(lo, m, hi));
      }
    };
    vector<F> lin{1};
    size_t n = kc * NB * Jn, ex = 3;
    for (size_t d = 0; d < ai.size() + ab.size(); d++) {
      bool bl = d >= ai.size();
      int a = bl ? ab[d - ai.size()] : ai[d];
      vector<F> ta(a, 1), it(a, 1);
      bool cl = ex == 3 * NB && bl;
      if (bl) {
        for (int u = 0; u < a; u++) ta[u] = cl ? ro[u] : rp[ex * u];
        ex *= a;
      }
      n /= a;
      m.assign(3 * a - 3, 0);
      auto &la = q.L(a);
      if (P) {
        if (bl) {
          it[1] = k.inv(ta[1]);
          for (int u = 2; u < a; u++) it[u] = k.mul(it[u - 1], it[1]);
        }
        vector<F> G(a * a + a, 0);
        int a4 = (a + 3) / 4, T = (3 * a + 1) / 4;
        vector<F> H3(4 * T, 0), l1(4 * T * a), l2(l1);
        for (int t = 0; t < 4 * T; t++) {
          auto l = la.at(k, t);
          for (int u = 0; u < a; u++) l2[4 * T * u + t] = k.mul(it[u], l1[4 * T * u + t] = l[u]);
        }
        _Pragma("omp parallel if(n>99)")
        {
          Z *h = amalloc<Z>(8 * a * a4 + Jn + 99), *g = h + 3 * a * a4, y3[96] = {};
          F *s = (F *)(g + a * a4 + a4), *t = s + 4 * a4;
          memset(h, 0, 64 * (4 * a * a4 + 2 * a4));
          if (!d) {
            _Pragma("omp for schedule(dynamic,8)")
            for (size_t i = 0; i < kc * NB; i++) {
              Z c = _mm512_broadcast_i32x4(toX(blk(i, t)));
              acc(t, t + Jn, t + 2 * Jn, Jn / a, a, h, s);
              cub(t, t + Jn, t + 3 * Jn, Jn / a, a, &l1[0], &l1[0], y3 + 48);
              for (int e = 0; e < T; e++) y3[e] ^= k.mulX(c, y3[48 + e]), y3[48 + e] ^= y3[48 + e];
              for (int e = 0; e < a * a4; e++) g[e] ^= k.mulX(c, k.red(h[3 * e], h[3 * e + 1], h[3 * e + 2]));
              for (int e = 0; e < a4; e++) g[a * a4 + e] ^= k.mulX(c, LD(s + 4 * e));
              memset(h, 0, 192 * a * a4);
              memset(s, 0, 64 * a4);
            }
          } else {
            _Pragma("omp for")
            for (size_t i = 0; i < n; i += 64)
              acc(&A[i * a], &B[i * a], &C[i * a], min<size_t>(64, n - i), a, h, s),
                  cub(&A[i * a], &B[i * a], &D[i * a], min<size_t>(64, n - i), a, &l1[0], &(bl ? l2 : l1)[0], y3);
            for (int e = 0; e < a * a4; e++) g[e] = k.red(h[3 * e], h[3 * e + 1], h[3 * e + 2]);
            memcpy(g + a * a4, s, 64 * a4);
          }
          _Pragma("omp critical")
          {
            for (int e = 0; e < T; e++) STO(&H3[4 * e], LD(&H3[4 * e]) ^ y3[e]);
            for (int u = 0; u < a; u++) {
              for (int e = 0; e < a; e++) G[u * a + e] ^= ((F *)(g + e / 4 * a + u))[e % 4];
              G[a * a + u] ^= ((F *)(g + a * a4))[u];
            }
          }
          free(h);
        }
        F m0 = 0;
        for (int t = 0; t < 3 * a - 2; t++) {
          auto l = la.at(k, t);
          F s = H3[t];
          for (int e = 0; e < a; e++) {
            F y = G[a * a + e];
            for (int u = 0; u < a; u++) y ^= k.mul(l[u], G[u * a + e]);
            s ^= k.mul(y, k.mul(l[e], it[e]));
          }
          (t ? m[t - 1] : m0) = s;
        }
        for (int u = 1; u < a; u++) m0 ^= k.mul(ta[u], m[u - 1]);
        if (getenv("CHK")) printf("digit %zu sum ok %d\n", d, m0 == vv);
      }
      z = post(L, m, 3 * a - 3, j);
      auto l = q.L(3 * a - 2).at(k, z);
      for (auto &t : terms) t.co = k.mul(t.co, l[0]);
      vv = k.mul(vv, l[0]);
      for (int u = 1; u < 3 * a - 2; u++) {
        F c = l[u] ^ (u < a ? k.mul(l[0], ta[u]) : 0);
        terms.push_back({(u64)j, 128u * (u - 1), c});
        vv ^= k.mul(c, m[u - 1]);
      }
      l = la.at(k, z);
      auto &o = cl ? ka : bl ? lam : lin;
      size_t h = o.size();
      o.resize(h * a);
      for (int u = a; u--;)
        for (size_t i = 0; i < h; i++) o[u * h + i] = k.mul(o[i], l[u]);
      if (P) {
        UV<F> a2(n + 99), b2(n + 99), c2(n + 99), d2(n + 99);
        vector<F> li(a + 4);
        l.resize(a + 4);
        for (int u = 0; u < a; u++) li[u] = k.mul(l[u], it[u]);
        if (!d) {
          size_t m = Jn / a;
          _Pragma("omp parallel")
          {
            F *t = amalloc<F>(4 * Jn + 99), y[64];
            _Pragma("omp for schedule(dynamic,8)")
            for (size_t i = 0; i < kc * NB; i++) {
              k.tabm(blk(i, t), &l[0], y, a);
              fld(t, m, a, &l[0], &a2[i * m]);
              fld(t + Jn, m, a, y, &b2[i * m]);
              fld(t + 2 * Jn, m, a, y, &c2[i * m]);
              fld(t + 3 * Jn, m, a, &l[0], &d2[i * m]);
            }
            free(t);
          }
        } else {
          _Pragma("omp parallel for if(n>99)")
          for (size_t i = 0; i < n; i += 64) {
            size_t m = min<size_t>(64, n - i);
            fld(&A[i * a], m, a, &l[0], &a2[i]);
            fld(&B[i * a], m, a, &li[0], &b2[i]);
            fld(&C[i * a], m, a, &li[0], &c2[i]);
            fld(&D[i * a], m, a, &l[0], &d2[i]);
          }
        }
        A.swap(a2);
        B.swap(b2);
        C.swap(c2);
        D.swap(d2);
      }
    }
    F ya = P ? A[0] : 0, yd = P ? D[0] : 0;
    if (P && io->ch == 1 && B[0]) {
      F e = k.mul(vv ^ C[0], k.inv(B[0]));
      if (e & 1)
        ya = k.mul(e, k.inv(yd ^ 1));
      else
        yd = k.mul(e, k.inv(ya)) ^ 1;
    }
    vector<u8> b(32);
    memcpy(&b[0], &ya, 16);
    memcpy(&b[16], &yd, 16);
    L.ch.send(L.n + "operand", b.data(), 256);
    memcpy(&ya, &b[0], 16);
    memcpy(&yd, &b[16], 16);
    if (L.md) L.seed("operand", b, 256, 1, 3 << K.SH, 128);
    Xof xo = L.chal("merge", L.md ? k : K, 2, 3 << K.SH);
    F mu = xo.template get<F>(), m2 = xo.template get<F>();
    if (!mu) throw Reject{"zero challenge"};
    if (!P && q.node) io->late();
    for (int i = 0; i < 128; i++)
      T.push_back(jm && i ? k.xS(T[i - 1]) : L.md ? k.mul(mu, (F)1 << i) & K.MASK : K.rnd(xo));
    v = k.mul(mu, ya) ^ k.mul(m2, yd);
    ya = k.mul(ya, yd ^ 1);
    L.tick("f.digits");
    gam.assign(32 * st + 256, 0);
    {
      alignas(64) F l0[32], l1[32], M[32], c[7][32], t[32];
      for (int i = 0; i < 32; i++)
        l0[i] = i < 31 ? Lz[i] : 0, l1[i] = i < 30 ? Lz[i + 1] : 0, M[i] = l0[i] ^ Lz[(i + 31) % 32];
      for (int g = 0; g < 112; g++) {
        F a[4], w[4], y[4];
        for (int e = 0; e < 4; e++)
          a[e] = k.mul(mu, lin[112 * e + g]), y[e] = k.mul(ya, w[e] = k.mul(lin[112 * e + g], wi[112 * e + g]));
        memset(c, 0, sizeof c);
        auto ax = [&](F x, const F *l, int to) {
          k.tabm(x, l, t, 32);
          for (; to; to &= to - 1)
            for (int i = 0; i < 32; i += 4) STO(c[__builtin_ctz(to)] + i, LD(c[__builtin_ctz(to)] + i) ^ LD(t + i));
        }; // to: the operands x y z s u v w that the weight reads
        ax(a[0], l1, 5);
        ax(y[0], l1, 6);
        ax(k.mul(m2, lin[g]) ^ y[1], &Lz[0], 15);
        ax(a[1] ^ w[1], l1, 4);
        ax(a[1], l0, 8);
        ax(w[1], l0, 4);
        ax(w[1], M, 15);
        ax(a[2], l0, 5);
        ax(y[2], l0, 6);
        ax(a[3], l0, 96);
        ax(y[3], l0, 80);
        ax(w[3], M, 112);
        for (int e = 0; e < 7; e++)
          for (auto &s : q.ad[g][e])
            for (int i = 0; i < 32; i++) gam[32 * s.first + ((i - s.second) & 31)] ^= c[e][i];
      }
    }
    {
      Map a, c;
      a.build(&gam[32 * q.NU], 128, 0);
      c.build(&gam[32 * q.NU + 128], 128, 0);
      vector<F> y(nb);
      for (size_t i = 0; i < nb; i++) {
        F u[2];
        memcpy(u, &q.ct[8 * i], 32);
        y[i] = a(u[0]) ^ c(u[1]);
      }
      v ^= k.dot(&y[0], &lam[0], nb);
      fill(gam.begin() + 32 * q.NU, gam.end(), 0);
    }
    if (sl > 500) exit(2);
    UV<F> fa(P * x.nform), sw;
    F y0 = k.mul(lam[0], lin[0]);
    Aw.resize(x.natom + 128);
    lin.resize(Jn + 8);
    lm.resize(sl + 8);
    ly.resize(sl + 8);
    fast = !P && q.ntv && ((q.sh ? 1 : q.H[15]) << q.H[12]) * __gcd<size_t>(sl, 12) > 24 * sl;
    k.tabm(mu, &lin[448], &lm[0], sl);
    k.tabm(ya, &lin[448], &ly[0], sl);
    tc.resize(3 * q.tr.size());
    for (size_t e = 0, u; e < q.tr.size(); e++)
      if (~q.tr[e])
        for (size_t i = (u = q.tr[e]) / sl; i < min(NB, u / sl + 3); i++)
          tc[3 * e + i - u / sl] = k.mul(lam[i], rp[3 * NB + q.pg[u] - 3 * i]);
    L.tick("f.w0");
    if (!P) {
      alignas(64) F t[3][512];
      Aw.resize(x.natom + x.nal + 8);
      memset(&Aw[0], 0, 16 * Aw.size());
      X *f = (X *)&Aw[0];
      UV<F> r2(dg + 8);
      k.tabm(k.mul(ya, k.inv(mu)), &rp[0], &r2[0], dg);
      for (size_t x = 0; x < (fast ? q.rg.size() : 1); x += 2)
        for (size_t u = fast ? q.rg[x] : 0, e = fast ? q.rg[x + 1] : np, m; u < e; u += m) {
          size_t i = u / sl;
          m = min(sl * i + sl, e) - u;
          const u32 *a = &q.A1[u], *b = &q.B1[u], *g = &q.pg[u];
          k.tabm(lam[i], &lm[u - i * sl], t[0], m);
          for (size_t j = 0; j < m; j++)
            t[1][j] = r2[3 * NB + g[j] - 3 * i], f[a[j]] ^= toX(t[0][j]), __builtin_prefetch(f + a[j + 96], 1),
            __builtin_prefetch(f + b[j + 96], 1);
          for (size_t j = 0; j < m; j += 4) STO(t[1] + j, k.mulX(LD(t[0] + j), LD(t[1] + j)));
          for (size_t j = 0; j < m; j++) f[b[j]] ^= toX(t[1][j]);
        }
      L.tick("f.w1");
      for (int g = 0; g < q.G; g += 256) {
        int m = min(256, q.G - g);
        k.tabm(y0, &rp[3 * NB + g], t[0], m);
        for (int j = 0; j < m; j++) f[q.C1[g + j]] ^= toX(t[0][j]);
      }
      for (const u32 *p = q.l0.data(), *e = p + q.l0.size(); p < e; p += 2) f[p[1]] ^= f[*p];
      const X *c = (X *)&x.coef[0];
      for (const u32 *p = q.l1.data(), *e = p + q.l1.size(); p < e; p += 12) {
        auto g4 = [](const X *a, const u32 *p) {
          return _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_loadu2_m128i(a + p[3], a + p[0])),
                                    _mm256_loadu2_m128i(a + p[9], a + p[6]), 1);
        };
        STO(t, k.mulX(g4(f, p), g4(c, p + 2)));
        for (int i = 0; i < 4; i++) f[p[3 * i + 1]] ^= toX(t[0][i]);
      }
    } else {
      q.par();
      sw.resize(2 * np + q.G + 64);
      Dv.resize(128 * q.dw.size() + 8);
      _Pragma("omp parallel")
      {
        alignas(64) F t[3][512];
        _Pragma("omp for nowait")
        for (size_t i = 0; i < (np + sl - 1) / sl; i++) {
          size_t m = min(sl, np - i * sl);
          k.tabm(k.mul(lam[i], mu), &lin[448], t[0], m);
          memcpy(&sw[i * sl], t[0], 16 * m);
          k.tabm(k.mul(lam[i], ya), &lin[448], t[0], m);
          for (size_t j = 0; j < m; j++) t[1][j] = rp[3 * NB + q.pg[i * sl + j] - 3 * i];
          for (size_t j = 0; j < m; j += 4) STO(t[0] + j, k.mulX(LD(t[0] + j), LD(t[1] + j)));
          memcpy(&sw[np + i * sl], t[0], 16 * m);
        }
        _Pragma("omp for")
        for (int g = 0; g < q.G; g += 256) k.tabm(y0, &rp[3 * NB + g], &sw[2 * np + g], min(256, q.G - g));
        _Pragma("omp for schedule(dynamic,2048)")
        for (u32 f = 0; f < x.nform; f++) {
          X y = _mm_setzero_si128();
          for (u32 e = q.fo[f]; e < q.fo[f + 1]; e++) y ^= toX(sw[q.fu[e]]);
          fa[f] = toF(y);
        }
        _Pragma("omp for schedule(dynamic,1024)")
        for (u32 a = 0; a < x.natom; a++) {
          X l = _mm_setzero_si128(), m = l, h = l;
          bool z = 0;
          for (u32 e = q.ao[a]; e < q.ao[a + 1]; e++) {
            X y = toX(fa[q.au[2 * e]]);
            if (u32 c = q.au[2 * e + 1]) {
              X w = toX(x.coef[c]);
              l ^= CL(y, w, 0);
              m ^= CL(y, w, 1) ^ CL(y, w, 16);
              h ^= CL(y, w, 17);
              z = 1;
            } else
              l ^= y;
          }
          Aw[a] = toF(z ? k.red(l, m, h) : l);
        }
        _Pragma("omp for schedule(dynamic,16)")
        for (size_t d = 0; d < q.dw.size(); d++) memset(&Dv[128 * d], 0, 2048), dense(d, &Dv[128 * d]);
      }
    }
    xw.resize(kc);
    if (count(ka.begin(), ka.end(), 0)) throw Reject{"zero challenge"};
    vector<F> ik;
    for (F y : ka) ik.push_back(k.inv(y));
    auto xt = [&](size_t y, u32 w, F c) {
      u32 p = q.pos[w];
      xw[y].push_back({(p & 255) * nb + (p >> 8), k.mul(c, ik[y])});
    };
    for (u32 j = 1; j <= q.nl * q.sh; j++) {
      F c = k.mul(k.mul(ka[0], y0), ro[kc + j - 1]);
      v ^= k.mul(c, io->pub[j]);
      for (size_t y = 0; y < kc; y++) xt(y, j, c);
    } // the sum of ka is 1: constants weigh as for one client
    if (q.npad) {
      if (terms.size() + 2 != q.npad) exit(2);
      {
        u32 p = q.pos[q.nword - 1];
        Aw[(p & 255) * nb + (p >> 8)] ^= k.mul(m2, k.mul(lam[(np - 1) / sl], lin[448 + (np - 1) % sl]));
      }
      for (u32 j = 1; j + 1 < q.npad; j++) {
        xt(0, q.pad0 + j, terms[j - 1].co);
        if (P) vv ^= k.mul(terms[j - 1].co, q.w[q.pad0 + j]);
      }
      if (P && !k.mul(lam[(np - 1) / sl], lin[448 + (np - 1) % sl])) throw Reject{"not good: pad weight"};
    }
    v ^= k.dot(&Aw[(10 + q.hw) * nb], io->pub, x.npub);
    al.assign(lam.begin(), lam.begin() + nb);
    L.tick("f.weights");
    if (P) jm ? gj(L) : gz(L, vv);
  }
  F &wd(size_t b, int j) { return ((F *)&bk[b * (q.NU + 8)])[j]; }
  template <class LY> void gj(LY &L) {
    const GF &k = field(128);
    size_t nb = q.nb, kc = q.kc, nd = q.dw.size(), m = q.nw;
    UV<F> S(128 * (m + 128 * kc));
    pzr(&S[0], 16 * S.size()); // S[x][h ^ 7] = sum of weights over the words with bit h, by 8 x 8 bit matrices
    auto mac = [](const Z *M, const u64 *T, F *o) {
      for (int g = 0; g < 16; g += 4, o += 32) {
        Z r[8];
        for (int e = 0; e < 8; e++) r[e] = LD(o + 4 * e);
        for (int i = 0; i < 16; i += 2) {
          _Pragma("GCC unroll 4")
          for (int e = 0; e < 4; e++) {
            Z p = _mm512_set1_epi64(T[16 * i + g + e]), y = _mm512_set1_epi64(T[16 * i + 16 + g + e]);
            for (int h = 0; h < 2; h++)
              r[2 * e + h] = X3(r[2 * e + h], _mm512_gf2p8affine_epi64_epi8(p, M[2 * i + h], 0),
                                _mm512_gf2p8affine_epi64_epi8(y, M[2 * i + 2 + h], 0));
          }
        }
        for (int e = 0; e < 8; e++) STO(o + 4 * e, r[e]);
      }
    };
    UV<Z> Td(((nd + 127) / 128 * kc) * 32);
    _Pragma("omp parallel")
    {
      UV<F> s(128 * m);
      memset(&s[0], 0, 2048 * m);
      alignas(64) F t[132];
      Z M[32], T[32];
      _Pragma("omp for nowait")
      for (size_t i = 0; i < nt; i += 128) {
        for (size_t u = i; u < i + 128; u++) t[u - i] = u < nt ? k.mul(ka[u / nb], al[u % nb]) : 0;
        gmat(t, 16, M);
        for (int j = 0; j < m; j++)
          if (j < 10 || j >= 10 + q.hw) {
            for (size_t u = i; u < min(nt, i + 128); u++) t[u - i] = wd(u, j);
            gmat(t, 16, T);
            mac(M, (u64 *)T, &s[128 * j]);
          }
      }
      _Pragma("omp critical")
      for (size_t i = 0; i < 128 * m; i += 4) STO(&S[i], LD(&S[i]) ^ LD(&s[i]));
      _Pragma("omp for")
      for (size_t i = 0; i < Td.size() / 32; i++) {
        for (size_t u = 0, d = i / kc * 128; u < 128; u++, d++)
          t[u] = d < nd ? wd(i % kc * nb + (q.pos[q.dw[d]] >> 8), q.pos[q.dw[d]] & 255) : 0;
        gmat(t, 16, &Td[32 * i]);
      }
      _Pragma("omp for schedule(dynamic)")
      for (int b0 = 0; b0 < 128; b0 += 4)
        for (size_t d = 0; d < nd; d += 128)
          for (int b = b0; b < b0 + 4; b++) {
            F z = 0;
            for (size_t u = 0; u < 128; u++) z |= t[u] = d + u < nd ? Dv[128 * (d + u) + b] : 0;
            if (z) {
              gmat(t, 16, M);
              for (size_t c = 0; c < kc; c++) mac(M, (u64 *)&Td[32 * (d / 128 * kc + c)], &S[128 * (m + b * kc + c)]);
            }
          }
      _Pragma("omp for")
      for (size_t i = 0; i < m + 128 * kc; i++) gun((u64 *)&S[128 * i], 128);
    }
    g0.assign(128 * 132, 0);
    _Pragma("omp parallel for")
    for (int h = 0; h < 128; h++) {
      for (int j = 0; j < m; j++)
        if (F y = S[128 * j + (h ^ 7)]) axp(y, &gam[128 * j], &g0[132 * h], 128);
      for (size_t i = 0; i < 128 * kc; i++) g0[132 * h + i / kc] ^= k.mul(ka[i % kc], S[128 * (m + i) + (h ^ 7)]);
    }
    L.tick("f.g0");
  }
  template <class LY> void gz(LY &L, F vv) {
    const GF &k = field(128), &K = field(kap);
    size_t nb = q.nb, kc = q.kc;
    g0.assign(kap * 132, 0);
    vector<F> xb(136, 0);
    for (int i = 0; i < 128; i++) xb[i] = (F)1 << i;
    for (cy = 0; cy < kc; tog(), cy++) {
      tog();
      _Pragma("omp parallel")
      {
        vector<F> g(kap * 132 + 8, 0);
        alignas(64) F S[128], t[136];
        auto go = [&](int j, const F *a, const F *gm, int b0, int b1) {
          memset(S, 0, sizeof S);
          for (size_t i = 0; i < nb; i++) {
            F Y = gbits(w.data(), ((cy * nb + i) * ns + j) * kap, K);
            X c = toX(a[i]);
            for (int h = 0; h < 2; h++)
              for (u64 l = Y >> (64 * h); l; l &= l - 1) ((X *)S)[64 * h + __builtin_ctzll(l)] ^= c;
          }
          for (int h = 0; h < kap; h++) {
            k.tabm(S[h], gm, t, b1 - b0);
            for (int b = b0; b < b1; b++) g[h * 132 + b] ^= t[b - b0];
          }
        };
        _Pragma("omp for schedule(dynamic) nowait")
        for (int j = 0; j < ns; j++) {
          if (!wm) go(j, &al[0], &gam[j * kap], 0, kap);
          for (int u = j * kap / 128; !jm && u < 10 + q.hw && 128 * u < kap * (j + 1); u++) {
            int b0 = max(0, 128 * u - j * kap), b1 = min(kap, 128 * u + 128 - j * kap);
            go(j, &Aw[u * nb], &xb[j * kap + b0 - 128 * u], b0, b1);
          }
        }
        _Pragma("omp for")
        for (size_t d = 0; d < q.dw.size(); d++) {
          u32 p = q.pos[q.dw[d]];
          int u = p & 255;
          for (int j = 128 * u / kap; j * kap < 128 * u + 128; j++) {
            int b0 = max(0, 128 * u - j * kap), b1 = min(kap, 128 * u + 128 - j * kap);
            memset(t, 0, sizeof t);
            memcpy(t + b0, &Dv[128 * d + j * kap + b0 - 128 * u], 16 * (b1 - b0));
            F Y = gbits(w.data(), ((cy * nb + (p >> 8)) * ns + j) * kap, K);
            for (int h = 0; h < 2; h++)
              for (u64 l = Y >> (64 * h); l; l &= l - 1) {
                F *o = &g[132 * (64 * h + __builtin_ctzll(l))];
                for (int b = b0 & -4; b < b1; b += 4) STO(o + b, LD(o + b) ^ LD(t + b));
              }
          }
        }
        k.tabm(ka[cy], &g[0], &g[0], kap * 132);
        _Pragma("omp critical")
        for (int i = 0; i < kap * 132; i++) g0[i] ^= g[i];
      }
    }
    if (getenv("CHK") && !jm && !wm) {
      F s = v ^ vv;
      for (int h = 0; h < kap; h++) s ^= g0[h * 133];
      printf("linear claim ok %d\n", !s);
    }
    L.tick("f.g0");
  }
  // G[a] = sum_b (bit a of g_b) b*_b
  bool dual(const F *g, const Z *Mb, F *G) {
    alignas(64) F t[128];
    memcpy(t, g, 2048);
    memset(t + kap, 0, 16 * (128 - kap));
    Z M[32], nz = _mm512_setzero_si512();
    gmat(t, 16, M);
    for (Z x : M) nz |= x;
    if (!_mm512_test_epi64_mask(nz, nz)) return 0;
    for (int i = 0; i < 256; i++) ((u64 *)t)[i % 16 * 16 + i / 16] = __builtin_bswap64(((u64 *)M)[i]);
    memset(G, 0, 2048);
    gapm(Mb, 16, (u64 *)t, 128, (u64 *)G);
    gun((u64 *)G, 128);
    return 1;
  }
  // V: for each block of m symbols the sum of z_(j mod m)(coefficient of symbol j); z = images of the S-form bits
  template <class LY> UV<F> fold(LY &L, const GF &K, const Map &ph, const F *z, int m, size_t nn) {
    const GF &k = field(128);
    size_t nb = q.nb;
    int nu = 11 + q.hw, g = m / __gcd(m, ns), st = g * ns / m;
    vector<F> e(264);
    size_t n1 = (nb / g + 32 & -32) * 2;
    UV<Z> Mz(32 * m + 32);
    UV<u64> tj(256 * (ns + 2 * nu)), in(nu * n1), acc(n1);
    for (int j = 0; j < m; j++) gmat(z + 128 * j, 16, &Mz[32 * j]);
    alignas(64) F G[128] = {}, t[400];
    memcpy(G, &K.bsS[0], 16 * kap);
    gmat(G, 16, &Mz[32 * m]);
    UV<F> o(nn + st + 8);
    memset(&o[0], 0, 16 * o.size());
    q.groups();
    vector<vector<F>> lv(m);
    vector<vector<u32>> ld(m);
    for (size_t j = 0, s = nt * ns; j < yw.size(); j++, s++)
      lv[s % m].push_back(yw[j] << K.SH), ld[s % m].push_back(s / m);
    map<pair<int, vector<u32>>, vector<pair<const F *, F *>>> fm;
    for (cy = 0; cy < q.kc; tog(), cy++) {
      tog();
      size_t s0 = cy * nb * ns;
      Map mm;
      mm.build(&img(K, ph)[0], 128, 0);
      F y = 1;
      for (int i = 0; i < 256; i++) e[i] = mm(y), y = k.xS(y);
      mm.gfni();
      vector<array<int, 2>> pt;
      in.resize(nu * n1);
      acc.resize(n1);
      for (int j = 0; j < ns; j++) {
        auto go = [&](int u) {
          memset(t, 0, 384 * 16);
          hank(e.data(), G, 128, t, t + 128, t + 256);
          for (int i = 0; i < 128; i += 4) STO(t + i, K.red(LD(t + i), LD(t + 128 + i), LD(t + 256 + i)));
          gsl(t, 1, 128, &tj[256 * pt.size()]);
          pt.push_back({j, u});
        };
        if (dual(&gam[j * kap], &Mz[32 * m], G)) go(0);
        for (int u = j * kap / 128; u < nu - 1 && 128 * u < kap * (j + 1); u++) {
          for (int c = 0; c < 128; c++) {
            int b = 128 * u + c - kap * j;
            G[c] = b >= 0 && b < kap ? K.bsS[b] : 0;
          }
          go(u + 1);
        }
      }
      L.tick("fo.hank");
      for (int p = 0; p < g && p < nb; p++) {
        size_t n = (nb - p + g - 1) / g;
        int of = (s0 + p * ns) % m;
        for (int u = 0; u < nu; u++) gsl((u ? &Aw[(u - 1) * nb] : &al[0]) + p, g, n, &in[u * n1]);
        for (size_t x = 0, w; x < pt.size(); x = w) {
          int be = (of + pt[x][0]) / m;
          for (w = x; w < pt.size() && (of + pt[w][0]) / m == be;) w++;
          memset(&acc[0], 0, 8 * n1);
          bool dn[256] = {};
          for (size_t a = x; a < w; a++)
            if (int u = pt[a][1]; !dn[u]) {
              dn[u] = 1;
              memset(t, 0, 2048);
              for (size_t c = a; c < w; c++)
                if (pt[c][1] == u) gapm(&Mz[32 * ((of + pt[c][0]) % m)], 16, &tj[256 * c], 128, (u64 *)t);
              gun((u64 *)t, 128);
              gap(t, 16, &in[u * n1], n, &acc[0]);
            }
          gun(&acc[0], n);
          F *d = &o[(s0 + p * ns) / m + be];
          for (size_t i = 0; i < n; i++) d[i * st] ^= ((F *)&acc[0])[i];
        }
      }
      L.tick("fo.gap");
      for (size_t d = 0; d < q.dw.size(); d++)
        if (u32 mk = dense(d, t)) {
          int lo = 4 * (__builtin_ctz(mk) & -2), hi = 4 * (33 - __builtin_clz(mk) & -2);
          mm.many(t + lo, t + 128 + lo, hi - lo);
          u32 p = q.pos[q.dw[d]];
          int u = 128 * (p & 255);
          for (int j = (u + lo) / kap; j * kap < u + hi; j++) {
            int b0 = max(0, u + lo - j * kap), b1 = min(kap, u + hi - j * kap);
            size_t s = s0 + (p >> 8) * ns + j;
            lv[s % m].push_back(K.dot(t + 128 + j * kap + b0 - u, &K.bsS[b0], b1 - b0) << K.SH);
            ld[s % m].push_back(s / m);
          }
        }
      L.tick("fo.dense");
      const F *at = &Aw[(10 + q.hw) * nb + q.npub];
      if (!cy)
        for (auto &x : q.gr) {
          auto &y = tg[{&q.view[x.first >> 8 << 7], x.first & 255}];
          for (size_t j = 0; j < x.second.size(); j += 2)
            y.w.push_back(at[x.second[j]]), y.c.push_back(x.second[j + 1]);
        }
      if (!cy)
        for (auto &x : tg)
          fm[{x.first.second, move(x.second.c)}].push_back(
              {x.first.first, &x.second.w[0]}); // views on the same words are summed before the fold
      for (auto &x : fm) {
        auto &c = x.first.second;
        size_t n = c.size(), n2 = 2 * n + 64;
        int u = 128 * x.first.first, j0 = u / kap;
        in.resize(n2);
        acc.assign(3 * n2, 0);
        for (auto &y : x.second) {
          gsl(y.second, 1, n, &in[0]);
          for (int j = j0; j * kap < u + 128; j++) {
            for (int b = 0; b < 128; b++) {
              u32 c = j * kap + b - u;
              t[b] = c < 128 ? y.first[c] : 0;
            }
            if (!dual(t, &Mz[32 * m], G)) continue;
            memset(t, 0, 384 * 16);
            hank(e.data(), G, 128, t, t + 128, t + 256);
            for (int i = 0; i < 128; i += 4) STO(t + i, K.red(LD(t + i), LD(t + 128 + i), LD(t + 256 + i)));
            gap(t, 16, &in[0], n, &acc[(j - j0) * n2]);
          }
        }
        for (int j = j0; j * kap < u + 128; j++) {
          F *a = (F *)&acc[(j - j0) * n2];
          gun((u64 *)a, n);
          for (size_t i = 0; i < n; i++) {
            u32 s = s0 + c[i] * ns + j, h = s / m;
            lv[s - h * m].push_back(a[i]);
            ld[s - h * m].push_back(h);
          }
        }
      }
      L.tick("fo.maps");
    }
    for (int j = 0; j < m; j++) {
      size_t n = lv[j].size();
      in.resize(2 * n + 64);
      acc.assign(2 * n + 64, 0);
      gsl(lv[j].data(), 1, n, &in[0]);
      gapm(&Mz[32 * j], 16, &in[0], n, &acc[0]);
      gun(&acc[0], n);
      for (size_t i = 0; i < n; i++) o[ld[j][i]] ^= ((F *)&acc[0])[i];
    }
    return o;
  }
  static void axp(F c, const F *a, F *o, size_t n) {
    const GF &k = field(128);
    Z y = _mm512_broadcast_i32x4(toX(c));
    for (size_t i = 0; i < n; i += 4)
      _mm512_mask_storeu_epi64(o + i, n - i > 3 ? 255 : (1 << 2 * (n - i)) - 1, LD(o + i) ^ k.mulX(y, LD(a + i)));
  }
  // V: weights of the columns after ring and folds; a = weights of the tensor places, a(c + kc rho) = ac[c] ar[rho];
  // all clients share one map
  template <class LY, class S> UV<F> jfold(LY &L, S &s, const Map &ph, const vector<F> &a, size_t n) {
    const GF &k = field(128);
    size_t nb = q.nb, kc = q.kc;
    UV<F> o(n);
    memset(&o[0], 0, 16 * n);
    const F *ac = &a[s.R - kc];
    auto ar = [&](int j) { return a[kc * s.rho[j % s.r1] + kc - 1]; };
    auto at_ = [&](int j) { return &o[s.b0 + j / s.r1 * nb]; };
    alignas(64) F G[128], H[128], t[400] = {}, e[264], sw = 0;
    for (cy = 0; cy < kc; cy++) {
      axp(ac[cy], &img(k, ph)[0], t, 128);
      F c = k.mul(T[0], k.mul(ac[cy], ka[cy]));
      sw ^= c;
      for (auto &x : xw[cy]) at_(x.first / nb)[x.first % nb] ^= k.mul(k.mul(c, ar(x.first / nb)), x.second);
    }
    cy = 0;
    if (s.zk) {
      o[s.T] = a[0];
      o[s.T + 1] = 1;
      for (size_t j = 0; j < yw.size(); j++) o[s.T + 2 + j] = k.mul(a[0], yw[j]);
    }
    Map mm;
    mm.build(t, 128, 0);
    F y = 1;
    for (int i = 0; i < 256; i++) e[i] = mm(y), y = k.xS(y);
    mm.gfni();
    Z Mb[32];
    gmat(&k.bsS[0], 16, Mb);
    UV<u64> in(2 * nb + 64), acc(2 * nb + 64);
    auto hk = [&](F *G, size_t n) {
      memset(t, 0, 384 * 16);
      hank(e, G, 128, t, t + 128, t + 256);
      for (int i = 0; i < 128; i += 4) STO(t + i, k.red(LD(t + i), LD(t + 128 + i), LD(t + 256 + i)));
      gap(t, 16, &in[0], n, &acc[0]);
    };
    gsl(&al[0], 1, nb, &in[0]);
    for (int c = 0; c < s.jc; c++) {
      memset(H, 0, 2048);
      for (int j = c * s.r1; j < min(q.nw, c * s.r1 + s.r1); j++) {
        if (dual(&gam[128 * j], Mb, G)) axp(ar(j), G, H, 128);
        if (j < 10 + q.hw) axp(k.mul(sw, ar(j)), &Aw[j * nb], at_(j), nb);
      }
      memset(&acc[0], 0, 8 * acc.size());
      hk(H, nb);
      gun(&acc[0], nb);
      F *d = at_(c * s.r1);
      for (size_t i = 0; i < nb; i++) d[i] ^= ((F *)&acc[0])[i];
    }
    L.tick("fo.gap");
    q.groups();
    for (size_t d = 0; d < q.dw.size(); d++)
      if (u32 mk = dense(d, t)) {
        int lo = 4 * (__builtin_ctz(mk) & -2), hi = 4 * (33 - __builtin_clz(mk) & -2);
        mm.many(t + lo, t + 128 + lo, hi - lo);
        u32 p = q.pos[q.dw[d]];
        at_(p & 255)[p >> 8] ^= k.mul(ar(p & 255), k.dot(t + 128 + lo, &k.bsS[lo], hi - lo));
      }
    L.tick("fo.dense");
    const F *at = &Aw[(10 + q.hw) * nb + q.npub];
    for (auto &x : q.gr) {
      auto &y = tg[{&q.view[x.first >> 8 << 7], x.first & 255}];
      for (size_t j = 0; j < x.second.size(); j += 2) y.w.push_back(at[x.second[j]]), y.c.push_back(x.second[j + 1]);
    }
    map<pair<int, vector<u32>>, vector<pair<const F *, F *>>> fm;
    for (auto &x : tg) fm[{x.first.second, move(x.second.c)}].push_back({x.first.first, &x.second.w[0]});
    for (auto &x : fm) {
      auto &c = x.first.second;
      size_t n = c.size();
      int u = x.first.first;
      in.resize(2 * n + 64);
      acc.assign(2 * n + 64, 0);
      for (auto &y : x.second)
        if (gsl(y.second, 1, n, &in[0]), dual(y.first, Mb, G)) hk(G, n);
      gun(&acc[0], n);
      F *z = (F *)&acc[0], *d = at_(u);
      k.tabm(ar(u), z, z, n);
      for (size_t i = 0; i < n; i++) d[c[i]] ^= z[i];
    }
    L.tick("fo.maps");
    return o;
  }
  // K-coefficient (in coordinates) of every symbol after the ring switch ph
  UV<F> psi(const GF &K, const Map &ph, const Map &crd) {
    const GF &k = field(128);
    size_t nb = q.nb, np = (nb + 31) / 32 * 32;
    vector<F> e(264);
    UV<F> oo;
    oo.reserve(nt * ns + 99);
    oo.resize(nt * ns);
    for (cy = 0; cy < q.kc; tog(), cy++) {
      tog();
      F *o = &oo[cy * nb * ns];
      Map m, cs;
      m.build(&img(K, ph)[0], 128, 0);
      F y = 1;
      for (int i = 0; i < 256; i++) e[i] = m(y), y = k.xS(y);
      m.gfni();
      {
        F t[128];
        for (int i = 0; i < kap; i++) t[i] = crd((F)1 << i);
        cs.build(t, kap, K.SH);
        cs.gfni();
      }
      vector<vector<u64>> in(11 + q.hw);
      _Pragma("omp parallel for")
      for (int u = 0; u < (jm ? 1 : 11 + q.hw); u++)
        in[u].resize(2 * np), gsl(u ? &Aw[(u - 1) * nb] : &al[0], 1, nb, &in[u][0]);
      Z Mb[32];
      {
        alignas(64) F G[128] = {};
        memcpy(G, &K.bsS[0], 16 * kap);
        gmat(G, 16, Mb);
      }
      _Pragma("omp parallel for schedule(dynamic)")
      for (int j = 0; j < ns; j++) {
        alignas(64) F G[128], t[400];
        vector<u64> acc(2 * np, 0);
        auto go = [&](int u) {
          memset(t, 0, 384 * 16);
          hank(e.data(), G, 128, t, t + 128, t + 256);
          for (int i = 0; i < 128; i += 4) STO(t + 128 + i, K.red(LD(t + i), LD(t + 128 + i), LD(t + 256 + i)));
          cs.many(t + 128, t, 128);
          gap(t, 16, in[u].data(), nb, acc.data());
        };
        if (dual(&gam[j * kap], Mb, G)) go(0);
        for (int u = j * kap / 128; !jm && u < 10 + q.hw && 128 * u < kap * (j + 1); u++) {
          for (int c = 0; c < 128; c++) {
            int b = 128 * u + c - kap * j;
            G[c] = b >= 0 && b < kap ? K.bsS[b] : 0;
          }
          go(u + 1);
        }
        gun(acc.data(), nb);
        if (jm && j < 10 + q.hw) axp(k.mul(T[0], ka[cy]), &Aw[j * nb], (F *)&acc[0], nb);
        if (jm)
          memcpy(o + j * nb, &acc[0], 16 * nb);
        else
          for (size_t i = 0; i < nb; i++) o[i * ns + j] = ((F *)acc.data())[i];
      }
      _Pragma("omp parallel for")
      for (size_t d = 0; d < q.dw.size(); d++) {
        alignas(64) F t[136];
        m.many(&Dv[128 * d], t, 128);
        u32 p = q.pos[q.dw[d]];
        int u = p & 255;
        for (int j = 128 * u / kap; j * kap < 128 * u + 128; j++) {
          int b0 = max(0, 128 * u - j * kap), b1 = min(kap, 128 * u + 128 - j * kap);
          F y = crd(K.dot(t + j * kap + b0 - 128 * u, &K.bsS[b0], b1 - b0));
          u64 *z = (u64 *)&o[jm ? j * nb + (p >> 8) : (size_t)(p >> 8) * ns + j];
          __atomic_xor_fetch(z, (u64)y, 0);
          __atomic_xor_fetch(z + 1, (u64)(y >> 64), 0);
        }
      }
    }
    for (F y : yw) oo.push_back(crd(y));
    return oo;
  }
};
