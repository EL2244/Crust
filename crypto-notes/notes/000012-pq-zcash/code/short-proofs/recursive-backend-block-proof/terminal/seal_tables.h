// the cycle's matrix Mx natively (F = K64[y]/(y^3+y+1), K64 = F2[X]/(X^64+X^4+X^3+X+1)): values T[id][slot] for V,
// restricted tables for P, statement root
struct alignas(32) E3 {
  u64 a = 0, b = 0, c = 0, z = 0;
  E3 &operator^=(const E3 &y) {
    *(__m256i *)this ^= *(__m256i *)&y;
    return *this;
  }
  E3 my() const { return {c, a ^ c, b}; }
};
static inline E3 operator^(E3 x, const E3 &y) { return x ^= y; }
struct A3 {
  Z a = _mm512_setzero_si512(), b = a, c = a;
  inline void mac(const E3 &x, const E3 &y) {
    Z w = _mm512_permutexvar_epi64(_mm512_setr_epi64(0, 3, 1, 3, 2, 3, 3, 3), _mm512_castsi256_si512(*(__m256i *)&y));
    a ^= CZ(_mm512_set1_epi64(x.a), w, 0);
    b ^= CZ(_mm512_set1_epi64(x.b), w, 0);
    c ^= CZ(_mm512_set1_epi64(x.c), w, 0);
  }
  inline E3 red() const {
    Z t = X3(X3(a, _mm512_shuffle_i64x2(b, b, 0xd2), _mm512_shuffle_i64x2(b, b, 0xfb)),
             X3(_mm512_shuffle_i64x2(c, c, 0xc5), _mm512_shuffle_i64x2(c, c, 0xeb), _mm512_setzero_si512()),
             _mm512_setzero_si512()),
      k = _mm512_set1_epi64(0x1b), u = CZ(t, k, 1);
    E3 o;
    _mm256_store_si256((__m256i *)&o, _mm512_castsi512_si256(_mm512_maskz_permutexvar_epi64(
                                          7, _mm512_setr_epi64(0, 2, 4, 0, 0, 0, 0, 0), X3(t, u, CZ(u, k, 1)))));
    return o;
  }
};
static inline E3 operator*(const E3 &x, const E3 &y) {
  A3 s;
  s.mac(x, y);
  return s.red();
}
typedef vector<E3> EV;
static EV eq3(const E3 *r, int n) {
  EV t(1 << n);
  t[0].a = 1;
  for (int b = 0; b < n; b++)
    for (int x = 0; x < 1 << b; x++) t[x] ^= t[x + (1 << b)] = t[x] * r[b];
  return t;
}
struct Cy {
  u32 G, ib, na, ns, um[32], nt = 0, at[1024], sg[124], key[8], tag[16];
  F xe[64];
  EV cf;
  struct Gr {
    u32 q, m, r0, r1;
  };
  vector<Gr> gr;
  vector<u32> fo, fe, tl, to, sm, op, row[6], mp;
  typedef vector<u32> S; // forms over a tile of 4 blocks (fe: coefficient << 8 | place; coefficient 3 = the triple 1 y
                         // y^2); a group lists tiles, a tile lists (form << 14 | row)
  u32 bx(u32 a, u32 b) {
    if (!a || !b) return a | b;
    op.push_back(a);
    op.push_back(b);
    return 16384 + op.size() / 2;
  }
  S xr(S a, const S &b) {
    for (size_t i = 0; i < a.size(); i++) a[i] = bx(a[i], b[i]);
    return a;
  }
  static u32 cl(int j, int i) { return 1 + i * 256 + j; }
  static S w(int q, int n = 32) {
    S o;
    for (int i = 0; i < n; i++) o.push_back(cl(q / 2, q % 2 * 32 + i));
    return o;
  }
  static S ror(S a, int n) {
    rotate(&a[0], &a[n], &a[0] + 32);
    return a;
  }
  void blocks() {
    for (auto &r : row) r.assign(16384, 0);
    S v[16], z(64, 0);
    auto ini = [&] {
      for (int i = 0; i < 16; i++) {
        v[i] = w(i < 8 ? 352 + i : 320 + i);
        for (int b = 0; b < 32; b++)
          if (i / 4 == 2)
            v[i][b] = IV[i - 8] >> b & 1 ? cl(167, 56) : 0;
          else if (i > 13 && b > 7)
            v[i][b] = 0;
      }
    };
    auto put = [&](int q, const S &a, const S &b, const S &c, int n = 32) {
      for (int i = 0; i < n; i++) {
        int x = cl(q / 2, q % 2 * 32 + i) - 1;
        row[0][x] = a[i];
        row[1][x] = b[i];
        row[2][x] = c[i];
      }
    };
    auto zq = [](int q) {
      return q < 312 ? q : q - (q - 312) / 6;
    }; // the block and wide apply steps as one xor program
    auto ad = [&](int q, const S &s, const S &y, const S &o) {
      S c = xr(xr(s, y), o), a = xr(o, y), b = xr(o, s), d(32, c[0]);
      a[31] = b[31] = 0;
      for (int i = 0; i < 31; i++) d[i] = bx(c[i], c[i + 1]);
      put(q, a, b, d);
    };
    ini();
    for (int q = 0; q < 336; q += 3) {
      int g = q / 6 % 8, h = q / 3 % 2;
      auto *I = GI[g];
      S &a = v[I[0]], &b = v[I[1]], &c = v[I[2]], &d = v[I[3]], m = w(336 + SCH[q / 48][2 * g + h]), j = w(zq(q)),
        o = w(zq(q + 1));
      put(q, xr(a, m), xr(b, m), xr(j, m));
      j = ror(j, 31);
      j[0] = 0;
      ad(q + 1, xr(xr(a, b), m), j, o);
      d = ror(xr(d, o), h ? 8 : 16);
      a = o;
      o = q > 311 && h ? xr(w(360 + I[2]), w(zq(268 + 6 * I[2]))) : w(zq(q + 2));
      ad(q + 2, c, d, o);
      b = ror(xr(b, o), h ? 7 : 12);
      c = o;
    }
    for (int j = 0; j < 12; j++)
      put(336 + 2 * j, S(64, cl(167, 57 + j / 2)), xr(w(360 + j % 4 * 2, 64), w(j < 4 ? 352 + 2 * j : 328 + 2 * j, 64)),
          z, 64);
    for (int i = 0; i < 8; i++)
      put(360 + i, z, z, xr(w(368 + i), xr(v[i], v[i + 8]))),
          put(374 + i, S(32, cl(167, 63)), xr(xr(w(360 + i), w(352 + i)), v[8 + i]), z);
    S x = w(376, 64), y = w(378, 64), c = w(380, 64), o = w(382, 64), d = c;
    for (int i = 0; i < 64; i++) d[i] = bx(c[i], i < 63 ? c[i + 1] : o[0]);
    put(368, xr(x, c), xr(y, c), d, 64);
    o[0] = 0;
    o[1] = bx(c[0], o[1]);
    put(370, z, z, o, 64);
    put(372, x, y, w(384, 64), 64);
    ini();
    auto at = [&](int k, int i) -> u32 & { return row[k][(i & 63) << 8 | i >> 6]; };
    const int St[18] = {0, 1, 0, 0, 4, 16, 2, 3, 12, 0, 1, 0, 0, 5, 8, 2, 3, 7};
    for (int h = 0; h < 14; h++)
      for (int c = 0; c < 4; c++)
        for (int j = 0; j < 6; j++) {
          auto *g = GI[h % 2 * 4 + c];
          const int *t = St + 3 * j;
          S y = t[1] < 4 ? v[g[t[1]]] : w(336 + SCH[h / 2][h % 2 * 8 + 2 * c + t[1] - 4]), &x = v[g[*t]],
            o = w(4 * (6 * h + j == 83 ? 94 : 6 * h + j) + c);
          for (int k = 0; k < 32; k++) {
            int i = h << 10 | j << 7 | c << 5 | k;
            u32 e = k ? o[k - 1] : 0;
            at(4, i) = bx(y[k], e);
            at(5, i) = bx(o[k], e);
            x[k] = bx(at(3, i) = bx(x[k], e), y[k]);
          }
          if (t[2]) v[g[3 - *t]] = ror(xr(v[g[3 - *t]], x), t[2]);
        }
    for (int i = 0; i < 768; i++) {
      int j = i >> 7, e = i / 64 % 2;
      at(3, 14 << 10 | i) = cl(167, 57 + j);
      at(4, 14 << 10 | i) = bx(cl(180 + j % 2 * 2 + e, i & 63), cl((j < 2 ? 176 : 164) + 2 * j + e, i & 63));
    }
    for (int i = 0; i < 256; i++) {
      int u = i / 32, k = i % 32;
      at(5, 15 << 10 | i) = bx(w(368 + u)[k], bx(v[u][k], v[u + 8][k]));
      at(5, 15 << 10 | 256 | i) = bx(w(380 + u)[k], bx(w(352 + u)[k], v[u + 8][k]));
    }
  }
  Cy() {}
  virtual ~Cy() {}
  Cy(const u8 *p, const u8 *e, const u32 *pre, const u8 *net) {
    memcpy(key, pre, 96);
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
    G = vi();
    ib = vi();
    raw(um, 128);
    BAD(G && G != 18 || memcmp(tag + 6, net, 8) || ib - 3 > 2 || um[0] != 63)
    na = 120 + 3 * ib;
    ns = G ? 7 : (na + 1) / 2;
    for (int g = 0; g < ns; g++) sg[g] = !G ? 2 * g + 1 < na ? 128 : 64 : 137 - G - (g == 2);
    for (int i = 1 << ib; i < 32; i++) BAD(um[i])
    for (int i = 0; i < 1024; i++)
      if (um[i / 32] >> i % 32 & 1) at[i] = nt++;
    xe[0] = 1;
    raw(xe + 1, 16);
    u64 n = vi();
    BAD(n >> 16)
    cf = {{1}, {0, 1}, {0, 0, 1}, {}};
    cf.resize(n + 4);
    for (u32 i = 4; i < n + 4; i++) raw(&cf[i], 24);
    n = vi();
    BAD(n >> 18)
    for (fo = {0}; n--; fo.push_back(fe.size()))
      for (u64 z = vi(); z--;) {
        u64 x = vi();
        BAD(x / 168 >= cf.size() || x / 168 == 3 && x % 42 > 39)
        fe.push_back(x / 168 << 8 | x % 168);
      }
    to = {0};
    for (n = vi(); n--;) {
      Gr g;
      g.q = vi();
      g.m = vi();
      BAD(g.q > 31 || g.m & 1)
      for (int i = 1; i < 32; i++) BAD(g.m >> i & 1 & ~(um[i] >> g.q))
      g.r0 = tl.size();
      u64 y = 0, t = 0;
      for (u64 r = vi(); r--; to.push_back(sm.size())) {
        t += vi();
        BAD(t >> 10)
        tl.push_back(t);
        for (u64 z = vi(); z--;) {
          u64 x = vi(), f = vi();
          y += x >> 1 ^ -(x & 1);
          BAD(y >> 14 || f + 1 >= fo.size())
          sm.push_back(f << 14 | y);
        }
      }
      g.r1 = tl.size();
      gr.push_back(g);
    }
    BAD(p != e)
    setup();
  }
  void setup() { // the embedding of K64 from xe[1], the triples, and the first blocks of the ledger hash
    const GF &k = field(128);
    for (int i = 2; i < 64; i++) xe[i] = k.mul(xe[i - 1], xe[1]);
    BAD(k.mul(xe[63], xe[1]) != (xe[4] ^ xe[3] ^ xe[1] ^ 1))
    blocks();
    for (int i = 0; i < 3; i++) {
      u32 m[16];
      memcpy(m, tag, 64);
      m[4] = i ? 1028 + 3 * i : 27;
      m[5] = 0;
      b3c(IV, m, 0, 64, 1, tv[i]);
    }
  }
  u32 tv[3][16];
  EV N, D, Bh;
  void cols(const E3 *x) {
    EV e = eq3(x, 14);
    Bh = eq3(x + 10, 10);
    N.resize(16385 + op.size() / 2);
    E3 u = eq3(x + 14, 6)[0];
    for (int i = 0; i < 16384; i++)
      if (i % 256 < 200) N[1 + i] = e[i];
    for (size_t i = 0; i < op.size(); i += 2) N[16385 + i / 2] = N[op[i]] ^ N[op[i + 1]];
    N[0] = u; // x: 8 word, 12 block coordinates; N lacks the factor N[0]
    e = eq3(x, 10);
    EV d(676);
    for (int i = 0; i < 168; i++) d[i + 340] = (d[i + 170] = (d[i] = e[i / 42 << 8 | i % 42 + 166]).my()).my();
    for (int i = 0; i < 166; i++) d[510 + i] = d[i] ^ d[171 + i] ^ d[342 + i];
    D.resize(fo.size());
    for (size_t f = 1; f < fo.size(); f++) {
      E3 s;
      A3 a;
      for (u32 i = fo[f - 1]; i < fo[f]; i++)
        if (u32 t = fe[i]; t >> 10)
          a.mac(d[t & 255], cf[t >> 8]);
        else
          s ^= d[(t >> 8) * 170 + (t & 255)];
      D[f - 1] = s ^ a.red();
    }
  }
  static vector<u64> k6(const EV &e) {
    vector<u64> o(6 * e.size() + 8);
    u64 *p = &o[0];
    for (auto &x : e) p[0] = x.a, p[1] = x.b, p[2] = x.c, p[3] = x.a ^ x.b, p[4] = x.a ^ x.c, p[5] = x.b ^ x.c, p += 6;
    return o;
  }
  EV vals(const E3 *x) {
    EV t(nt), e = eq3(x, 14), o(gr.size());
    cols(x + 14);
    for (u32 q = 0; q < 6; q++) {
      A3 s;
      for (int y = 0; y < 16384; y++)
        if (row[q][y]) s.mac(e[y], N[row[q][y]]);
      t[q] = s.red() * N[0];
    }
    auto a = k6(e), b = k6(D);
    _Pragma("omp parallel for schedule(dynamic)")
    for (size_t g = 0; g < gr.size(); g++) {
      A3 s;
      for (u32 r = gr[g].r0; r < gr[g].r1; r++) {
        A3 u;
        Z l = u.a, h = l;
        for (u32 i = to[r]; i < to[r + 1]; i++) {
          Z c = _mm512_loadu_si512(&a[6 * (sm[i] & 16383)]), d = _mm512_loadu_si512(&b[6 * (sm[i] >> 14)]);
          l ^= CZ(c, d, 0);
          h ^= CZ(c, d, 17);
        } // Karatsuba: aa, cc, (a+c)(a+c) | bb, (a+b)(a+b), (b+c)(b+c)
        u.a = X3(_mm512_shuffle_i64x2(l, l, 0), _mm512_maskz_shuffle_i64x2(0x33, l, l, 0x21),
                 _mm512_shuffle_i64x2(h, h, 4)) ^
              _mm512_maskz_shuffle_i64x2(15, h, h, 10);
        s.mac(Bh[tl[r]], u.red());
      }
      o[g] = s.red();
    }
    for (size_t g = 0; g < gr.size(); g++)
      for (int i = 1; i < 32; i++)
        if (gr[g].m >> i & 1) t[at[32 * i + gr[g].q]] ^= o[g];
    return t;
  }
  static void pts(F p, int k, E3 *x) {
    x[0] = {(u64)p, u64(p >> 64)};
    for (int j = 1; j < k; j++) x[j] = x[j - 1] * x[j - 1];
  }
  void pt(const void *c, E3 *a) {
    for (u32 i = 0; i < na / 3; i++) memcpy(a + i, (u64 *)c + 3 * i, 24);
    rotate(a + 14, a + 26, a + 34);
  }
  virtual bool decide(const void *c) {
    E3 a[45];
    pt(c, a);
    EV t = vals(a), e = eq3(a + 34, 5 + ib);
    A3 s;
    for (int i = 0; i < 32 << ib; i++)
      if (um[i / 32] >> i % 32 & 1) s.mac(e[i], t[at[i]]);
    E3 y = s.red() ^ a[39 + ib];
    return !(y.a | y.b | y.c);
  }
  u32 st[16], rd, numbered = 0, calls; // numbered: bits 8 to 15 of the counter number the calls of the chain
  F draw(const u8 *p, size_t n, u8 *nz, int skip) {
    for (size_t i = 0; n > 63; i++, p += 64, n -= 64)
      b3c(st, (u32 *)p, 1 | (numbered ? calls++ : !rd && !i) << 8 | 40 << 16 | 0x7170ULL << 32, 64, 27, st);
    u32 m[16] = {}, f = -1, c = 2 | (numbered ? calls++ << 8 : 0) | 40 << 16;
    memcpy(m, p, n);
    m[13] = rd++;
    m[14] = G; // chain, rank 40; least nonce
    for (u32 b = 0; !~f && !skip; b += 1 << 16) {
      _Pragma("omp parallel for reduction(min:f)")
      for (u32 e = b; e < b + 65536; e += 16) {
        Z v[16], w[16];
        for (int i = 0; i < 16; i++) w[i] = B1(m[i]), v[i] = B1(st[i % 8]);
        w[12] = AD(B1(e), _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15));
        b3init(v, B1(c), B1(0x7170), 64, 27);
        b3x16(v, w);
        if (u32 q = _mm512_testn_epi32_mask(v[12] ^ B1(st[4]), B1((1 << G) - 1))) f = min(f, e + __builtin_ctz(q));
      }
    }
    if (skip) f = 5;
    if (f >> 24) throw Reject{"nonce"};
    memcpy(nz, &f, 3);
    m[12] = f;
    b3c(st, m, c | 0x7170ULL << 32, 64, 27, st);
    F o;
    memcpy(&o, st + 8, 16);
    return o;
  }
  virtual void tabs(F *pub, bool P) {
    if (!G) {
      if (!P && !decide(pub + 3)) throw Reject{"decide"};
      return;
    }
    EV x(34);
    for (int g = 0, b = 0; g < 7; b += sg[g++] + G - 132) pts(pub[3 + g], sg[g] + G - 132, &x[b]);
    F *o = pub + 10;
    for (auto &t : vals(&x[0]))
      for (u64 a : {t.a, t.b, t.c})
        *o++ = [&] {
          F s = 0;
          for (; a; a &= a - 1) s ^= xe[__builtin_ctzll(a)];
          return s;
        }();
  }
  void H(u64 t, const void *a, const void *b, u32 *o) {
    u32 m[16], h[16];
    memcpy(m, a, 32);
    memcpy(m + 8, b, 32);
    b3c(tv[(t > 27) + (t > 1031)], m, 0, 64, 10, h);
    memcpy(o, h, 32);
  }
  void root(const vector<u8> &s, void *o) {
    typedef array<u32, 8> D;
    D t{}, z{};
    vector<D> v, all;
    size_t q = 32, n = 0;
    for (u32 k; q + 4 <= s.size(); n++) {
      memcpy(&k, &s[q], 4);
      q += 4;
      if (!k || k & 1 || 32ULL * k > s.size() - q) throw Reject{"list"};
      v.resize(k);
      memcpy(&v[0], &s[q], 32 * k);
      q += 32 * k;
      all.insert(all.end(), v.begin(), v.end());
      for (; k > 1; k = (k + 1) / 2)
        for (u32 i = 0; i < k; i += 2)
          if (i + 1 < k)
            H(1031, &v[i], &v[i + 1], &v[i / 2][0]);
          else
            v[i / 2] = v[i];
      H(1034, &t, &v[0], &t[0]);
    }
    sort(all.begin(), all.end());
    if (q != s.size() || n - 1 > 4094 || all[0] == z || unique(all.begin(), all.end()) != all.end() ||
        !memcmp(&s[0], &z, 32))
      throw Reject{"list"};
    H(27, n > 1 ? &t : &v[0], &s[0], (u32 *)o);
  }
  // prover: in = words 166..207 of 1,984 blocks | acc | x; -> input of the program, p_i. Cheats (tests; numbered beside
  // those of ranked_join.c): 1 an error is carried to the last row, 6 acc is not absorbed, 7 a nonce is not ground, 8 a
  // point is moved
  vector<u8> imported(const vector<u8> &in) { // the circuit's words, in the program's order
    const u64 *W = (u64 *)&in[0];
    vector<u8> o;
    auto g = [&](u32 x) { return x % 48 > 41 ? 0 : W[x / 48 * 42 + x % 48]; };
    for (size_t i = 0; i < mp.size();) {
      u64 y[2] = {};
      if (mp[i++])
        for (int j = 0; j < 128; j++) y[j / 64] |= (g(mp[i++]) & 1) << j % 64;
      else
        y[0] = g(mp[i]), y[1] = g(mp[i + 1]), i += 2;
      o.insert(o.end(), (u8 *)y, (u8 *)(y + 2));
    }
    return o;
  }
  virtual vector<u8> wit(const vector<u8> &in, const void *salt, F *sd, int ch, u64 r) {
    const u64 *ac = (u64 *)&in[0] + 83328;
    vector<u8> o = imported(in);
    if (!G) {
      sd[ns - 1] = 0;
      memcpy(sd, ac, 8 * na);
      return o;
    }
    o.insert(o.end(), (u8 *)salt, (u8 *)salt + 32);
    u64 z[360] = {0x6c637963 | (u64)G << 32}, nz = 6 + (na + 1 & -2);
    memcpy(z + 2, salt, 32);
    if (ch != 6) memcpy(z + 6, ac, 8 * na);
    memcpy(st, key, 32);
    rd = 0;
    E3 a[45], x[35];
    pt(ac, a);
    EV es = eq3(a + 34, 5 + ib), R(16384);
    vector<pair<u32, E3>> V;
    auto wt = [&](u32 q, u32 m) {
      E3 s;
      for (int i = 0; i < 32; i++)
        if (m >> i & 1) s ^= es[32 * i + q];
      return s;
    };
    cols(a + 14);
    for (u32 q = 0; q < 6; q++) {
      E3 u = es[q] * N[0];
      for (int y = 0; y < 16384; y++)
        if (row[q][y])
          R
            [y] ^= u * N[row[q][y]];
    }
    _Pragma("omp parallel")
    {
      EV Q(16384);
      _Pragma("omp for schedule(dynamic)")
      for (size_t g = 0; g < gr.size(); g++) {
        E3 u = wt(gr[g].q, gr[g].m);
        for (u32 r = gr[g].r0; r < gr[g].r1; r++) {
          E3 s = u * Bh[tl[r]];
          for (u32 i = to[r]; i < to[r + 1]; i++) Q[sm[i] & 16383] ^= s * D[sm[i] >> 14];
        }
      }
      _Pragma("omp critical")
      for (int y = 0; y < 16384; y++)
        R
          [y] ^= Q[y];
    }
    for (u32 i = 0; i < 16384; i++) V.push_back({i, R[i]});
    for (int h = 0, b = 0, k; h < 7; h++, b += k) {
      k = 5 - (h == 2);
      if (h == 3) {
        EV e = eq3(x, 14), C(42 * 4096 + 2), M(N.size());
        for (u32 q = 0; q < 6; q++)
          for (int y = 0; y < 16384; y++)
            if (row[q][y]) M[row[q][y]] ^= es[q] * e[y];
        for (size_t i = op.size(); i; i -= 2) M[op[i - 1]] ^= M[16384 + i / 2], M[op[i - 2]] ^= M[16384 + i / 2];
        _Pragma("omp parallel for schedule(dynamic)")
        for (u32 j = 0; j < 32; j++)
          for (auto &g : gr) {
            E3 u = wt(g.q, g.m);
            for (u32 r = g.r0; r < g.r1; r++)
              if (tl[r] % 32 == j)
                for (u32 i = to[r]; i < to[r + 1]; i++) {
                  E3 s[3] = {u * e[sm[i] & 16383]};
                  s[2] = (s[1] = s->my()).my();
                  for (u32 f = sm[i] >> 14, l = fo[f]; l < fo[f + 1]; l++) {
                    u32 t = fe[l] >> 8;
                    E3 *d = &C[168 * tl[r] + (fe[l] & 255)];
                    if (t == 3)
                      *d ^= *s, d[1] ^= s[1], d[2] ^= s[2];
                    else
                      *d ^= t < 3 ? s[t] : *s * cf[t];
                  }
                }
          }
        V.clear();
        for (u32 i = 0; i < 1 << 20; i++)
          if (u32 j = i % 256 - 166; j < 42)
            V.push_back({i, i >> 14 ? C[i / 256 * 42 + j] : C[i / 256 * 42 + j] ^ M[1 + i]});
          else if (i < 16384)
            V.push_back({i, M[1 + i]});
      }
      EV e = eq3(a + b + k, (h < 3 ? 14 : 34) - b - k);
      A3 s[32];
      for (auto &y : V) s[y.first & (1 << k) - 1].mac(y.second, e[y.first >> k]);
      E3 m[32];
      for (int i = 0; i < 1 << k; i++) m[i] = s[i].red();
      if (!h) {
        E3 u = a[39 + ib];
        EV f = eq3(a, 5);
        for (int i = 0; i < 32; i++) u ^= m[i] * f[i];
        dec = !(u.a | u.b | u.c);
      }
      for (int j = 1; j < 1 << k; j *= 2)
        for (int i = 0; i < 1 << k; i++)
          if (i & j) m[i] ^= m[i ^ j];
      if (ch == 1 && h == r % 7) m[1 + r / 7 % 15].a ^= r;
      for (int i = 1; i < 1 << k; i++) memcpy(z + nz + 3 * i - 3, m + i, 24);
      z[nz + (3 << k) - 3] = 0;
      o.insert(o.end(), (u8 *)(z + nz), (u8 *)(z + nz + (3 << k) - 2) + 3);
      sd[h] = draw((u8 *)z, 8 * (nz + (3 << k) - 2), &o.back() - 2, ch == 7 && h == r % 7) & ~(F)0 >> 128 - sg[h];
      nz = 0;
      if (ch == 8 && h == r % 7) sd[h] ^= r;
      pts(sd[h], k, x + b);
      e = eq3(x + b, k);
      size_t u = 0;
      for (size_t i = 0, j; i < V.size(); i = j) {
        A3 s;
        for (j = i; j < V.size() && V[j].first >> k == V[i].first >> k; j++)
          s.mac(V[j].second, e[V[j].first & (1 << k) - 1]);
        V[u++] = {V[i].first >> k, s.red()};
      }
      V.resize(u);
    }
    return o;
  }
  int dec;
};
