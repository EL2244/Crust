// check-program C.bp L.pg tag trials [drop]. Does a witness of program C give one of the tower's fixed program L, and
// are C's own rows those of the tower statement? FREE words (inputs, quotients, the four words of a swap, high bytes of
// short inputs) are junk from OS bytes. Tested: each row, call once; a defining row adds one new word, coefficient 1,
// from earlier words. Compared: calls and residues of all check rows. Odd trials: the monomials u, z of the look-ups
// are junk too, so that every term is live
#include <bits/stdc++.h>
#include <immintrin.h>
#include <sys/random.h>
using namespace std;
typedef uint64_t u;
typedef unsigned w;
typedef unsigned __int128 K;
typedef unsigned char u8;
typedef vector<K> V;
#define R(i, n) for (size_t i = 0; i < (size_t)(n); i++)
#define A(c)                                                                                                           \
  if (!(c)) printf("FAIL %d %s\n", __LINE__, #c), exit(1)
K cl(u a, u b) {
  __m128i p = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
  return (K &)p;
}
K mul(K a, K b) {
  K l = cl(a, b), h = cl(a >> 64, b >> 64), m = cl(a, b >> 64) ^ cl(a >> 64, b);
  l ^= m << 64;
  h ^= m >> 64;
  K t = cl(h >> 64, 135);
  l ^= t << 64;
  return l ^ cl((u)h ^ u(t >> 64), 135);
}
string rd(string n) {
  ifstream f(n, ios::binary);
  A(f);
  return string(istreambuf_iterator<char>(f), {});
}
w IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
void b3(const w *k, const w *c, w *v) {
  w m[16], t[16];
  memcpy(m, k + 8, 64);
  memcpy(v, k, 32);
  memcpy(v + 8, IV, 16);
  memcpy(v + 12, c, 16);
  int P[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
  R(r, 7) {
    R(g, 8) {
      w &a = v[g % 4], &b = v[4 + (g + g / 4) % 4], &c = v[8 + (g + g / 4 * 2) % 4], &d = v[12 + (g + g / 4 * 3) % 4];
      R(e, 2) {
        a += b + m[2 * g + e];
        d = _rotr(d ^ a, e ? 8 : 16);
        c += d;
        b = _rotr(b ^ c, e ? 7 : 12);
      }
    }
    R(i, 16) t[i] = m[P[i]];
    memcpy(m, t, 64);
  }
}
struct P {
  w h[16], nw, j0 = -1;
  vector<char> vd;
  set<pair<w, w>> dead, t_;
  vector<w> op;
  V co, vw;
  vector<vector<array<w, 3>>> fo;
  map<w, vector<w>> ro;
  map<w, pair<K, array<w, 7>>> ca;
  void C(string n, long dr) {
    string s = rd(n), a, o = rd(n + ".ops");
    op.assign((w *)&o[0], (w *)(&o[0] + o.size()));
    memcpy(h, &s[0], 64);
    A(*h == 0x3342504b);
    nw = h[1];
    const u8 *p = (u8 *)&s[656];
    auto vi = [&] {
      u x = 0;
      int k = 0;
      for (; *p & 128; k += 7) x |= u(*p++ & 127) << k;
      return x | u(*p++) << k;
    };
    for (u z = vi();;) {
      u l = vi();
      a.append((char *)p, l);
      p += l;
      if (a.size() >= z) break;
      l = vi();
      u d = vi();
      while (l--) a += a[a.size() - d];
    }
    p = (u8 *)&a[0];
    auto k = [&] {
      K x;
      memcpy(&x, p, 16);
      p += 16;
      return x;
    };
    V ct;
    R(i, h[10]) ct.push_back(k());
    R(i, h[9]) co.push_back(k());
    R(i, h[8]) {
      K m = k();
      R(j, 128) vw.push_back(m >> j & 1 ? k() : 0);
    }
    auto z0 = [&](u x, long &q) { return x ? q += x & 1 ? long(x / 2) : -long(x / 2) : 0; };
    fo.resize(h[4]);
    long y = 0;
    for (size_t i = 1; i < h[4]; i++) {
      long q = y;
      u m = vi();
      R(j, m) {
        u x = vi();
        w t = z0(x >> 2, q), v = x & 2 ? vi() : 0, c = x & 1 ? vi() : 0;
        fo[i].push_back({t, v, c});
        if (!j) y = q;
      }
    }
    long pa = 0, pb = 0, pc = 0;
    R(i, h[6]) {
      u m = vi();
      ro[i] = {(w)z0(vi(), pc)};
      R(j, m) {
        w x = z0(vi(), pa), z = z0(vi(), pb);
        if (!x || !z || dr--) ro[i].push_back(x), ro[i].push_back(z);
      }
    }
    y = 0;
    auto zz = [&] {
      u x = vi();
      return x & 1 ? -long(x / 2) - 1 : long(x / 2);
    };
    R(i, h[3]) {
      auto &c = ca[i];
      c.first = ct[vi()];
      c.second[6] = y += zz();
      R(g, 6) c.second[g] = y + zz();
    }
    A(p == (u8 *)&a[0] + a.size());
  }
  void L(string n) {
    string s = rd(n);
    w *H = (w *)&s[0];
    size_t o = 256;
    auto sec = [&](size_t z) {
      w *p = (w *)&s[o];
      o += z + 63 & -64;
      return p;
    };
    nw = H[14];
    vw.resize(128 * H[7]);
    memcpy(&vw[0], sec(2048 * H[7]), 2048 * H[7]);
    co.resize(H[12]);
    memcpy(&co[0], sec(16 * H[12]), 16 * H[12]);
    w *ph = sec(8 * H[8]), *at = sec(12 * H[9]), *f = sec(4 * H[10] + 4), *en = sec(8 * H[11]),
      *S[3] = {sec(4 * H[5]), sec(4 * H[5]), sec(4 * H[5])};
    sec(4 * H[6]);
    w *q = sec(4 * H[15]);
    sec(4 * nw);
    w *ct = sec(4096 * *H);
    A(!H[18] && H[13] == 1);
    op.assign(q, q + H[15]);
    fo.resize(H[10]);
    R(i, H[10])
      for (w e = f[i]; e < f[i + 1]; e++)
        fo[i].push_back({at[3 * en[2 * e] + 2], ph[2 * at[3 * en[2 * e] + 1] + 1], en[2 * e + 1]});
    vector<char> su(H[5]);
    for (w *p = q; *p; p += *p == 1 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5) {
      if (*p == 2) {
        auto &r = ro[p[1]] = {S[2][p[1]]};
        su[p[1]] = 1;
        R(i, p[2]) r.push_back(S[0][p[1] + i]), r.push_back(S[1][p[1] + i]), su[p[1] + i] = 1;
      }
      if (*p == 6) {
        memcpy(&ca[p[1]].first, ct + (p[1] & -8) + 4, 16);
        memcpy(&ca[p[1]].second, p + 2, 28);
      }
    }
    R(i, H[5]) A(su[i] || i < H[35] || !(S[0][i] | S[1][i] | S[2][i]));
    h[2] = 1;
  } // slots below cls[13] are the top's list terms, no rows
  // events: (1, bytes, constant, value) (2, word or -1, residue) (4, value) (5, four values) (6, counter, six inputs,
  // two outputs) (7, 0, 0, junk monomial; odd trials)
  vector<V> run(function<K()> in) {
    V W(nw), F(fo.size());
    vector<V> e;
    vector<char> d(nw), df(fo.size());
    set<w> dr, dc;
    A(co[0] == 1);
    W[0] = d[0] = 1;
    auto def = [&](w i, K x) {
      A(!d[i]++);
      return W[i] = x;
    };
    auto ev = [&](w f, w sk = ~0u) {
      if (df[f]) {
        A(!~sk);
        return F[f];
      }
      K s = 0;
      int n = 0;
      for (auto &t : fo[f]) {
        if (t[0] == sk) {
          A(!t[1] && !t[2]);
          n++;
          continue;
        }
        A(d[t[0]]);
        K x = W[t[0]];
        if (t[1]) {
          K z = 0;
          R(b, 2)
            for (u y = x >> 64 * b; y; y &= y - 1) z ^= vw[128 * t[1] + 64 * b + __builtin_ctzl(y)];
          x = z;
        }
        s ^= mul(x, co[t[2]]);
      }
      A(n == !!~sk);
      if (!n) df[f] = 1, F[f] = s;
      return s;
    };
    for (const w *p = &op[0]; *p; p += *p == 1 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5) {
      A(0x76 >> *p & 1);
      if (*p == 1) e.push_back({1, p[2], ~p[3] ? co[p[3]] : 0, def(p[1], in())});
      if (*p == 4) e.push_back({4, def(p[1], in())});
      if (*p == 5) {
        e.push_back({5});
        R(j, 4) e.back().push_back(def(p[1] + j, in()));
      }
      if (*p == 2) {
        auto &r = ro.at(p[1]);
        A(dr.insert(p[1]).second);
        K s = ev(r[0], p[3]);
        for (size_t j = 1; j < r.size(); j += 2) {
          K y = mul(ev(r[j]), ev(r[j + 1]));
          s ^= y;
          if (!y && r[j] && r[j + 1]) t_.insert({p[1], j});
        }
        if (~p[3] && p[3] > j0 && vd[p[3]]) e.push_back({7, 0, 0, s = in()});
        if (~p[3]) def(p[3], s);
        if (!~p[3] || p[3] < h[2]) e.push_back({2, p[3], s});
      }
      if (*p == 6) {
        auto &c = ca.at(p[1]);
        A(dc.insert(p[1]).second);
        K a[6], o[4];
        e.push_back({6, c.first});
        R(g, 6) {
          A(d[c.second[g]]);
          e.back().push_back(a[g] = W[c.second[g]]);
        }
        b3((w *)a, (w *)&c.first, (w *)o);
        R(g, 4) def(c.second[6] + g, o[g]);
        R(g, 2) e.back().push_back(o[g] ^ o[g + 2]);
      }
    }
    for (char c : d) A(c);
    A(dr.size() == ro.size() && dc.size() == ca.size());
    return e;
  }
};
int main(int c, char **v) {
  P a, b;
  a.C(v[1], c > 5 ? atol(v[5]) : -1);
  b.L(v[2]);
  w k[24], t[16], ct[4] = {0, 0, 64, 1};
  memcpy(k, IV, 32);
  memcpy(k + 8, &rd(v[3])[0], 64);
  b3(k, ct, t);
  R(i, 8) t[i] ^= t[i + 8];
  K *cv = (K *)t, HC = 64 | (K)10 << 32;
  HC <<= 64;
  size_t n = 1 << a.h[12], la = a.h[14], nt = 1 << la - 7, nl = a.h[2] - 1, lb = 0, ok = 0, T = atoi(v[4]), s[6] = {};
  while (1u << lb < nl) lb++;
  size_t idle = 0; // calls at the end of the program, whose outputs nothing reads
  while (a.ca[a.h[3] - 1 - idle].first != HC) idle++;
  a.vd.resize(a.nw);
  for (auto &f : a.fo)
    for (auto &t : f) a.vd[t[0]] |= !!t[1];
  vector<char> hit;
  auto os = [] {
    static K b[4096];
    static int i;
    if (!i)
      for (int o = 0; o < 65536;) o += getrandom((u8 *)b + o, 65536 - o, 0);
    K x = b[i];
    i = i + 1 & 4095;
    return x;
  };
  R(z, T) {
    R(i, 128 * (2 * nt + 4 * nl)) a.vw[128 + i] = os();
    a.j0 = z & 1 ? a.ca[a.h[3] - n - idle].second[6] : -1;
    a.t_.clear();
    auto e = a.run(os);
    if (z) {
      for (auto i = a.dead.begin(); i != a.dead.end();) i = a.t_.count(*i) ? ++i : a.dead.erase(i);
    } else
      a.dead = a.t_;
    size_t m = 0;
    while (e[m][0] != 6 || e[m][1] != HC) m++;
    m -= 4;
    V fr, da, par(nl), rs;
    R(i, m)
      if (int y = e[i][0]; y == 1 || y == 4 || y == 5) fr.insert(fr.end(), e[i].begin() + (y == 1 ? 3 : 1), e[i].end());
    // C's own rows against the statement: slot i reads D', A, and 16 bits of x (anchor index, live) and of y (list
    // index)
    vector<V> x;
    K X, Y;
    size_t j = m;
    auto I = [&] {
      K y = e.at(j).at(3);
      x.push_back({1, 16, 0, y});
      j++;
      return y;
    };
    auto ck = [&](K r) {
      x.push_back({2, ~0u, r});
      j++;
    };
    R(i, n) {
      K q[4], o[4], in[6] = {cv[0], cv[1]};
      R(g, 4) da.push_back(in[2 + g] = q[g] = I());
      b3((w *)in, (w *)&HC, (w *)o);
      x.push_back({6, HC, cv[0], cv[1], q[0], q[1], q[2], q[3], o[0] ^ o[2], o[1] ^ o[3]});
      j++;
      if (i % 8 == 0) X = I(), Y = I();
      w xi = X >> i % 8 * 16 & 65535, yi = Y >> i % 8 * 16 & 65535, lv = xi >> 15, hi = yi >> 7 & (1 << lb) - 1,
        ai = xi & (1 << la) - 1;
      R(g, 2) rs.push_back(o[g] ^ o[g + 2] ^ fr[4 * i + g]), ck(rs.back());
      auto lk = [&](K U, K Z, V d, w t0, w c, K *pr) {
        if (z & 1) U = e.at(j)[3], Z = e.at(j + 1)[3], x.push_back({7, 0, 0, U}), x.push_back({7, 0, 0, Z}), j += 2;
        R(g, d.size()) {
          K r = lv * d[g];
          R(k, c)
            if (Z >> k & 1)
              R(b, 128)
                if (U >> b & 1) r ^= a.vw[128 * (t0 + d.size() * k + g) + b];
          ck(r);
        }
        if (pr)
          R(k, c)
            if (Z >> k & 1) pr[k] ^= U;
      };
      lk((K)1 << yi % 128, (K)lv << hi, {q[0], q[1], fr[4 * i + 2], fr[4 * i + 3]}, 1 + 2 * nt, nl, &par[0]);
      lk((K)1 << ai % 128, (K)lv << ai / 128, {q[2], q[3]}, 1, nt, 0);
    }
    R(i, nl) x.push_back({2, i + 1, par[i]});
    int g1 = x == vector<V>(e.begin() + m, e.end() - idle) && all_of(e.end() - idle, e.end(), [](V &y) { return y[0] == 6; });
    // L on the same free words, then bits 0, the same (D', A), all else 0
    size_t p = 0, B = fr.size() + n / 64;
    auto f = b.run([&] {
      K y = p < fr.size() ? fr[p] : p - B < da.size() ? da[p - B] : 0;
      p++;
      return y;
    });
    int g2 = f.size() > m && equal(e.begin(), e.begin() + m, f.begin());
    V r2;
    size_t nc = 0, nz = 0;
    for (size_t i = m; i < f.size(); i++) {
      if (f[i][0] == 2) f[i][2] ? r2.push_back(f[i][2]) : void(nz++);
      if (f[i][0] == 6)
        g2 &= f[i][1] == HC && f[i][2] == cv[0] && f[i][3] == cv[1] && equal(&f[i][4], &f[i][8], &da[4 * nc++]);
    }
    g2 &= r2 == rs && nc == n;
    ok += g1 && g2;
    s[4] += g1;
    s[5] += g2;
    hit.resize(m);
    R(i, m) hit[i] |= e[i][0] != 2 || e[i][2];
    if (!z) {
      R(i, m) s[0] += e[i][0] == 6, s[1] += e[i][0] == 2, s[2] += e[i][0] == 2 && !e[i][2];
      printf(
          "words %u %u; batch part: free %zu, calls %zu, checks %zu (zero on junk %zu); slots %zu, nl %zu; L's other checks, zero: %zu, other inputs %zu; ",
          a.nw, b.nw, fr.size(), s[0], s[1], s[2], n, nl, nz, p - B - da.size());
    }
  }
  printf("products never live %zu, checks never nonzero %ld; C = tower statement %zu, C gives L %zu of %zu\n",
         a.dead.size(), count(hit.begin(), hit.end(), 0), s[4], s[5], T);
  return ok < T;
}
