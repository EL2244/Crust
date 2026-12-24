// check-seal-import: does the program imply the fixed seal circuit? Own parser and arithmetic, no builder, no terminal
// code. Usage: check-seal-import dumpdir prog.bp [trials]; env MUT = byte offset flipped in the program (control). Words
// of the program are drawn uniformly; cert (untrusted) defines each variable of c.ID as a K64-linear form in halves and
// bits of words. Every constraint of c.ID, of the block circuit, of the header and of the suffix must be 0 in all
// trials or equal, in all trials, to a linear image of ONE row's residual.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef uint64_t u;
typedef unsigned w;
typedef unsigned __int128 K;
typedef vector<u> VU;
#define R(i, n) for (size_t i = 0; i < (size_t)(n); i++)
#define A(c)                                                                                                           \
  if (!(c)) printf("FAIL %d %s\n", __LINE__, #c), exit(1)
K cl(u a, u b) {
  __m128i p = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
  return (K &)p;
}
u km(u a, u b) {
  K p = cl(a, b), q = cl(p >> 64, 27);
  return p ^ q ^ cl(q >> 64, 27);
}
K mul(K a, K b) {
  K l = cl(a, b), h = cl(a >> 64, b >> 64), m = cl(a, b >> 64) ^ cl(a >> 64, b);
  l ^= m << 64;
  h ^= m >> 64;
  K t = cl(h >> 64, 135);
  l ^= t << 64;
  return l ^ cl((u)h ^ u(t >> 64), 135);
}
struct F {
  u a[3] = {};
};
F operator+(F x, F y) {
  R(i, 3) x.a[i] ^= y.a[i];
  return x;
}
F operator*(F x, F y) {
  u t[5] = {};
  R(i, 3)
    R(j, 3) t[i + j] ^= km(x.a[i], y.a[j]);
  return {{t[0] ^ t[3], t[1] ^ t[3] ^ t[4], t[2] ^ t[4]}};
}
string rd(string n) {
  ifstream f(n, ios::binary);
  A(f);
  return string(istreambuf_iterator<char>(f), {});
}
VU ru(string n) {
  string s = rd(n);
  return VU((u *)&s[0], (u *)(&s[0] + s.size()));
}
const w IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
void b3(const w *k, const w *m_, w len, w fl, w *o) {
  w v[16], m[16], t[16];
  memcpy(m, m_, 64);
  memcpy(v, k, 32);
  memcpy(v + 8, IV, 16);
  v[12] = v[13] = 0;
  v[14] = len;
  v[15] = fl;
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
  R(i, 8) o[i] = v[i] ^ v[i + 8];
}
struct Mp {
  vector<K> t;
  Mp(const K *im) : t(4096) {
    R(i, 16)
      R(b, 8)
        R(j, 1 << b) t[256 * i + (j | 1 << b)] = t[256 * i + j] ^ im[8 * i + b];
  }
  K operator()(K x) {
    K s = 0;
    R(i, 16) s ^= t[256 * i + (w(x >> 8 * i) & 255)];
    return s;
  }
};
int main(int n, char **v) {
  string s = rd(v[2]);
  if (getenv("MUT")) s[atol(getenv("MUT"))] ^= 1 << atol(getenv("MUT")) % 7;
  VU ce = ru(string(v[2]) + ".cert");
  u ID = ce[0], RK = ce[1], g0 = ce[2], c0 = ce[3], hb[33];
  VU c = ru(string(v[1]) + "/c." + to_string(ID));
  int NT = n > 3 ? atoi(v[3]) : 512;
  auto *p = (unsigned char *)&s[0];
  auto raw = [&](void *o, size_t n) {
    memcpy(o, p, n);
    p += n;
  };
  auto vi = [&] {
    u x = 0;
    for (int s = 0;; s += 7) {
      x |= u(*p & 127) << s;
      if (*p++ < 128) return x;
    }
  };
  auto zz = [&] {
    u x = vi();
    return long(x >> 1 ^ -(x & 1));
  };
  w H[16];
  u pre[12];
  raw(H, 64);
  raw(pre, 96);
  w nw = H[1], np = H[2], nc = H[3], nf = H[4], nr = H[6];
  vector<array<w, 4>> ct(H[10]);
  raw(&ct[0], 16 * H[10]);
  vector<K> co(H[9]);
  raw(&co[0], 16 * H[9]);
  vector<Mp> vw;
  R(i, H[8]) {
    K m, im[128] = {};
    raw(&m, 16);
    R(j, 128)
      if (m >> j & 1) raw(im + j, 16);
    R(j, 128) A(i || im[j] == (K)1 << j);
    vw.emplace_back(im);
  }
  vector<vector<array<w, 3>>> fo(nf);
  long q0 = 0;
  for (w f = 1; f < nf; f++) {
    long q = q0;
    u m = vi();
    R(j, m) {
      u x = vi(), a = x & 2 ? vi() : 0, b = x & 1 ? vi() : 0;
      q += long(x >> 3 ^ -(x >> 2 & 1));
      A((u)q < nw && a < H[8] && b < H[9]);
      fo[f].push_back({(w)q, (w)a, (w)b});
      if (!j) q0 = q;
    }
  }
  struct Row {
    vector<array<w, 2>> p;
    w c, d = 0;
  };
  vector<Row> ro(nr);
  {
    long a = 0, b = 0, c = 0;
    for (auto &r : ro) {
      u m = vi();
      r.c = c += zz();
      A(r.c < nf);
      while (m--) {
        a += zz();
        b += zz();
        A((u)a < nf && (u)b < nf);
        r.p.push_back({(w)a, (w)b});
      }
    }
  }
  vector<array<w, 11>> ca(nc);
  vector<char> seen(nw), out(nw);
  {
    long s = 0;
    for (auto &x : ca) {
      x[10] = vi();
      s += zz();
      R(g, 10) {
        x[g] = g < 6 ? s + zz() : s + g - 6;
        A(x[g] < nw && x[g] >= np && !out[x[g]] && x[10] < H[10]);
        out[x[g]] = 1 + (g > 5);
      }
    }
  }
  u G = vi(), ib = vi(), NA;
  w um[32];
  raw(um, 128);
  w PT = ib ? 34 : um[0], NV = ib ? 1 : um[1], NG = ib ? 7 : strlen((char *)(um + 10));
  {
    w s = 0;
    R(i, NG * !ib) s += ((char *)um)[40 + i] - 48;
    A(ib || s == PT);
  }
  NA = ib ? 120 + 3 * ib : 3 * (PT + NV);
  w nh = (NA + 17) / 8;
  A(nh > 16 && nh < 33);
  R(i, 33) hb[i] = c0 - nh + i;
  K xe[64] = {1};
  raw(xe + 1, 16);
  for (int i = 2; i < 64; i++) xe[i] = mul(xe[i - 1], xe[1]);
  A(mul(xe[63], xe[1]) == (xe[4] ^ xe[3] ^ xe[1] ^ 1));
  K B[128], I[128];
  R(i, 128) B[i] = mul(xe[i % 64], 1 + i / 64), I[i] = (K)1 << i;
  R(i, 128) {
    size_t j = i;
    while (!(B[j] >> i & 1)) {
      j++;
      A(j < 128);
    }
    swap(B[i], B[j]);
    swap(I[i], I[j]);
    R(k, 128)
      if (k != i && B[k] >> i & 1) B[k] ^= B[i], I[k] ^= I[i];
  }
  Mp dec(I);
  auto emb = [&](u x) {
    K s = 0;
    R(i, 64)
      if (x >> i & 1) s ^= xe[i];
    return s;
  };
  // rows from g0 on may define their newest unseen word
  long nd = 0;
  R(i, ce[23]) seen.at(ce[25 + 3 * i]) = 1;
  R(b, c0)
    R(g, 10) seen[ca[b][g]] = 1;
  R(g, nr) {
    auto &r = ro[g];
    for (auto &x : r.p)
      R(e, 2)
        for (auto &t : fo[x[e]]) seen[t[0]] = 1;
    map<w, int> k;
    for (auto &t : fo[r.c]) k[t[0]]++;
    if (g >= g0)
      for (auto &t : fo[r.c])
        if (t[0] >= np && !seen[t[0]] && out[t[0]] < 2 && !t[1] && !t[2] && k[t[0]] == 1) r.d = max(r.d, t[0]);
    nd += !!r.d;
    for (auto &t : fo[r.c]) seen[t[0]] = 1;
  }
  typedef vector<array<u, 4>> Ln;
  vector<Ln> M[32];
  A(c[0] == ID && !c[1] && c[3] == 42 && !c[4] && !c[5]);
  set<w> us;
  {
    u *p = &c[8];
    R(q, 64) {
      u r = p[0], *t = p + 2, j = 0;
      A(q > 31 || !r);
      p = t + r;
      M[q % 32].resize(r);
      R(y, r)
        for (; j < t[y]; j++, p += 4) {
          A((p[0] & 255) - 166 < 42);
          w x = 48 * (p[0] >> 8) + (p[0] & 255) - 166;
          us.insert(x);
          M[q % 32][y].push_back({x, p[1], p[2], p[3]});
        }
    }
    A(p == &c[0] + c.size());
    R(q, 32) A(M[q].size() == (q < 3 ? M[0].size() : q == 3 ? M[3].size() : q == 8 || q > 15 ? M[8].size() : 0));
  }
  for (w x : us) {
    w b = x / 48, k = x % 48;
    A(k != 26 && (k > 21 || b && b <= c0 || !b && k > 1 && k < 10));
  } // blocks 0 and > c0: no row reads their key, counter, flags, cur or output, so any true calls complete them; the
    // AND word is never read
  w ak[16] = {}, z16[16] = {};
  strcpy((char *)ak, "pq shielded testagg");
  b3(IV, ak, 19, 43, ak);
  b3(ak, z16, 0, 75, ak);
  u *agg = (u *)ak;
  vector<array<K, 2>> sr(4 * nr), sc;
  vector<const char *> lb;
  vector<char> df(48 * 4096);
  FILE *ur = fopen("/dev/urandom", "rb");
  auto g = [&] {
    uint64_t x;
    if (fread(&x, 8, 1, ur) != 1) exit(9);
    return x;
  };
  R(T, NT) {
    u r0 = g(), r1 = g();
    vector<K> W(nw), fv(nf);
    vector<char> fd(nf);
    for (auto &x : W) x = (K)g() << 64 | g();
    W[0] = 1;
    VU tv;
    if (G)
      for (w i = 3 + NG; i < np; i++) tv.push_back(g()), W[i] = emb(tv.back());
    else if (NA & 1)
      W[np - 1] = (u)W[np - 1];
    auto ev = [&](w f, int z = 0) {
      if (z || !fd[f]) {
        fd[f] = 1;
        K s = 0;
        for (auto &t : fo[f]) {
          K x = t[1] ? vw[t[1]](W[t[0]]) : W[t[0]];
          s ^= t[2] ? mul(x, co[t[2]]) : x;
        }
        fv[f] = s;
      }
      return fv[f];
    };
    R(i, nr) {
      auto &r = ro[i];
      K y = ev(r.c);
      for (auto &x : r.p) y ^= mul(ev(x[0]), ev(x[1]));
      if (r.d) W[r.d] ^= y, ev(r.c, 1), y = 0;
      K d = dec(y);
      u e[4] = {(u)y, u(y >> 64), (u)d, u(d >> 64)};
      R(j, 4) sr[4 * i + j][0] ^= cl(e[j], r0), sr[4 * i + j][1] ^= cl(e[j], r1);
    }
    VU z(48 * 4096);
    auto def = [&](w x, u y) {
      z.at(x) = y;
      if (!T) {
        A(!df[x] || x == 47);
        df[x] = 1;
      }
    };
    auto Z = [&](w x) {
      A(df[x]);
      return z[x];
    };
    def(2, 1);
    u *e = &ce[24];
    R(i, ce[23]) def(e[0], e[2] < 2 ? u(W[e[1]] >> 64 * e[2]) : u(W[e[1]] >> (e[2] - 2) & 1)), e += 3;
    auto O = [&](w b, w i) { return W[ca[b][6 + i]] ^ W[ca[b][i < 2 ? 8 + i : i - 2]]; };
    R(b, c0)
      R(i, 8) def(48 * b + 48 + (i < 4 ? 18 : 38) + i, O(b, i / 2) >> 64 * (i & 1));
    for (; e < &ce[0] + ce.size(); e += 2 + 2 * e[1]) {
      u y = 0;
      R(j, e[1]) y ^= km(Z(e[2 + 2 * j]), e[3 + 2 * j]);
      def(e[0], y);
    }
    size_t k = 0;
    auto C = [&](const char *l, u y) {
      if (!T) sc.push_back({}), lb.push_back(l);
      sc[k][0] ^= cl(y, r0);
      sc[k++][1] ^= cl(y, r1);
    };
    auto C2 = [&](const char *l, K y) {
      C(l, y);
      C(l, y >> 64);
    };
    auto C3 = [&](const char *l, F y) {
      R(i, 3) C(l, y.a[i]);
    };
    auto L = [&](Ln &r) {
      F s;
      for (auto &t : r)
        R(i, 3) s.a[i] ^= km(Z(t[0]), t[1 + i]);
      return s;
    };
    R(y, M[0].size()) C3("mul", L(M[0][y]) * L(M[1][y]) + L(M[2][y]));
    for (auto &r : M[3]) C3("lin", L(r));
    R(y, M[8].size()) {
      F s = L(M[8][y]);
      R(i, 8) s = s + L(M[16 + i][y]) * L(M[24 + i][y]);
      C3("dot", s);
    }
    C("x", Z(7) ^ ID);
    C("x", Z(8) ^ RK);
    C("x", Z(9));
    for (w b = 1; b <= c0; b++) {
      auto &x = ca[b - 1];
      auto &t = ct[x[10]];
      w o = 48 * b;
      A(t[0] < 64 && !t[1] && t[2] < 256 && t[3] < 256); // counters below 64 keep the circuit off the suffix's rank
      u l = Z(o + 1);
      C("ctr", Z(o) ^ t[0] ^ (u)t[1] << 32);
      C("ctr", l & 0x010000ff000000ff ^ t[2] ^ (u)t[3] << 32 ^ 1ull << 56);
      R(i, 12) {
        w j = o + (i < 4 ? 10 + i : i - 2);
        C("in", Z(j) ^ u(W[x[i / 2]] >> 64 * (i & 1)));
        C("sel", l >> 57 + i / 2 & 1 ? Z(o + 14 + i % 4) ^ Z(j) : 0);
      }
      R(i, 4) C("sel", l >> 63 ? Z(o + 14 + i) ^ Z(o + 42 + i) : 0);
    }
    R(b, 4096)
      if (us.count(48 * b + 22) + us.count(48 * b + 23) + us.count(48 * b + 24) + us.count(48 * b + 25)) {
        u x = Z(48 * b + 22), y = Z(48 * b + 23), k = Z(48 * b + 24), o = Z(48 * b + 25);
        C("add", (x ^ k) & (y ^ k) ^ k ^ (k >> 1 | o << 63));
        C("add", o & ~1ull ^ (k & 1) << 1);
      }
    VU a;
    R(i, nh + 1) {
      w o = 48 * hb[i];
      A(hb[i] && hb[i] <= c0 &&
        ct[ca[hb[i] - 1][10]] == (array<w, 4>{i > 15 && i < nh, 0, i == nh - 1 ? w(8 * NA + 144 - 64 * nh) : 64,
                                              i == nh ? 28u : 16 + (i % 16 == 0) + 2 * (i == 15 || i == nh - 1)}));
      R(j, 4) C("hdr", Z(o + 10 + j) ^ (i % 16 && i < nh ? Z(48 * hb[i - 1] + 18 + j) : agg[j]));
      R(j, 8) {
        u m = Z(o + 2 + j), t = 8 * i + j;
        if (i == nh)
          C("hdr", m ^ Z(48 * hb[j < 4 ? 15 : nh - 1] + 18 + j % 4));
        else if (t < 10 || t >= 10 + NA)
          C("hdr", m ^ (t > 9 ? 0 : t > 5 ? u(W[t / 2 - 2] >> 64 * (t & 1)) : t > 1 ? pre[t - 2] : t ? RK : ID));
        else
          a.push_back(m);
      }
    }
    R(j, 4) C("hdr", Z(3 + j) ^ Z(48 * hb[nh] + 18 + j));
    if (!G) {
      A(nc == c0 && np == 3 + (NA + 1) / 2);
      R(i, NA) C("acc", a[i] ^ u(W[3 + i / 2] >> 64 * (i & 1)));
      continue;
    }
    F *P = (F *)&a[0], val = P[NA / 3 - 1], ga;
    auto hor = [&](F *x) {
      F s;
      for (int j = NV; j--;) s = s * ga + x[j];
      return s;
    };
    VU a0 = a;
    a0.push_back(0);
    if (ib) rotate(P + 14, P + 26, P + 34);
    w b = c0, mix = NV > 1; // several values are first combined by one more challenge
    K st[2] = {*(K *)pre, *(K *)(pre + 2)};
    for (w h = 0, o = 0, kk; h < NG + mix; h++, o += kk) {
      kk = ib ? 5 - (h == 2) : h || !mix ? ((char *)um)[40 + h - mix] - 48 : 0;
      w pf = h ? 0 : 3 + (NA + 1) / 2, m = pf + (kk ? (3 << kk - 1) - 1 : 0), sg = 132 + kk - G;
      vector<K> y;
      R(i, m / 4 + 1) {
        A(ct[ca.at(b)[10]] == (array<w, 4>{w(40u << 16 | (ib ? !h && !i : b - c0) << 8 | (i < m / 4 ? 1 : 2)), 0x7170, 64, 27}));
        R(j, 2) C2("chain", W[ca[b][j]] ^ st[j]), st[j] = O(b, j);
        R(j, 4) y.push_back(W[ca[b][2 + j]]);
        b++;
      }
      C2("chain", y.back() & ~(K)0xffffff ^ ((K)h << 32 | (K)G << 64));
      for (w i = m; i + 1 < y.size(); i++) C2("chain", y[i]);
      if (kk) C("chain", y[m - 1] >> 64);
      if (!h) {
        C2("chain", y[0] ^ (0x6c637963 | G << 32));
        R(i, pf - 3) C2("absorb", y[3 + i] ^ (a0[2 * i] | (K)a0[2 * i + 1] << 64));
      }
      C("grind", O(b - 1, 3) & (1 << G) - 1);
      if (!kk) {
        ga = {{(u)O(b - 1, 2), u(O(b - 1, 2) >> 64)}};
        val = hor(P + PT);
        continue;
      }
      K x = O(b - 1, 2) << 128 - sg >> 128 - sg;
      C2("point", x ^ W[3 + h - mix]);
      F *t = (F *)&y[pf], pw{{1}}, pp{{(u)x, u(x >> 64)}};
      for (w i = 1; i < 1 << kk; i++) {
        F mo{{1}};
        R(j, kk)
          if (i >> j & 1) mo = mo * P[o + j];
        pw = pw * pp;
        val = val + t[i - 1] * (mo + pw);
      }
    }
    A(b == nc);
    w j = 0;
    if (!ib)
      val = val + hor((F *)&tv[0]), j = NV;
    else
      R(i, 32 << ib)
        if (um[i / 32] >> i % 32 & 1) {
          F e = ((F *)&tv[0])[j++];
          R(l, 5 + ib) e = e * (P[34 + l] + F{{~i >> l & 1}});
          val = val + e;
        }
    A(3 * j == tv.size());
    C3("end", val);
  }
  map<array<K, 2>, vector<w>> by;
  R(i, 4 * nr) by[sr[i]].push_back(i);
  map<string, array<long, 3>> S;
  vector<char> cv(4 * nr), nee(nr);
  array<K, 2> o{};
  long bad = 0, ex = 0, sp = 0;
  R(i, sc.size()) {
    auto f = by.find(sc[i]);
    int t = sc[i] == o ? 0 : f != by.end() ? 1 : 2;
    S[lb[i]][t]++;
    bad += t > 1;
    if (t == 1) {
      set<w> q;
      for (w x : f->second) cv[x] = 1, q.insert(x / 4);
      if (q.size() < 2) nee[*q.begin()] = 1;
    }
  }
  for (w x : by[o]) cv[x] = 1;
  R(i, nr) ex += !(cv[4 * i] & cv[4 * i + 1] | cv[4 * i + 2] & cv[4 * i + 3]), sp += !nee[i] && !ro[i].d;
  // converse: the eliminated variables are forced by linear rows and fixed selects that vanish identically (peeling)
  set<w> su;
  {
    u *e = &ce[24 + 3 * ce[23]];
    for (; e < &ce[0] + ce.size(); e += 2 + 2 * e[1])
      if (e[0] < 7 || e[0] > 9) su.insert(e[0]);
  }
  long n0 = su.size();
  for (int ch = 1; ch;) {
    ch = 0;
    for (auto &r : M[3])
      R(j, 3) {
        int k = 0;
        w x;
        for (auto &t : r)
          if (t[1 + j] && su.count(t[0])) k++, x = t[0];
        if (k == 1) su.erase(x), ch = 1;
      }
    if (!ch)
      for (auto i = su.begin(); i != su.end();)
        if (*i % 48 - 14 < 4 && ct[ca[*i / 48 - 1][10]][3] >> 3 & 1 && !su.count(*i / 48 * 48 + 1)) {
          bool h = 0;
          u *e = &ce[24 + 3 * ce[23]];
          for (; e < &ce[0] + ce.size(); e += 2 + 2 * e[1])
            if (e[0] == *i / 48 * 48 + 1) h = e[1] == 1 && e[2] == 2 && e[3] >> 63;
          if (h)
            i = su.erase(i), ch = 1;
          else
            i++;
        } else
          i++;
  }
  if (su.size() == 2) {
    vector<array<u, 2>> q;
    for (auto &r : M[3])
      R(j, 3) {
        array<u, 2> a{};
        for (auto &t : r)
          if (su.count(t[0])) a[t[0] != *su.begin()] = t[1 + j];
        if (a[0]) q.push_back(a);
      }
    for (auto &a : q)
      if (km(a[0], q[0][1]) != km(a[1], q[0][0])) su.clear();
  } // the two pick words: a 2 x 2 system
  printf("id %lu trials %d rows %u (defining %ld) calls %u (seal %lu); constraints zero / matched / OPEN:", ID, NT, nr,
         nd, nc, c0);
  for (auto &x : S) printf(" %s %ld/%ld/%ld", x.first.c_str(), x.second[0], x.second[1], x.second[2]);
  printf("; rows beyond the constraints %ld, rows not the only cover %ld, eliminated %ld unforced %zu: %s\n", ex, sp,
         n0, su.size(),
         bad               ? "NOT IMPLIED"
         : ex || su.size() ? "implied"
                           : "EQUIVALENT");
  return !!bad;
}
