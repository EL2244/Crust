// kernels in C; on the device, assembly gives cmp, xof, uhk and tb
typedef unsigned u32;
typedef unsigned char u8;
#define F(i, n) for (int i = 0; i < (n); i++)
#define ROR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))
#define NI __attribute__((noinline))
static const u32 IV[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
#ifdef X86
static long ncall, fat = -1, fcnt;
static u32 fbit; // fault: flip one bit at site number fat
#define FLT(p, n)                                                                                                                          \
  if (fcnt++ == fat) (p)[(fbit >> 5) % (n)] ^= 1u << (fbit & 31)
static void core(u32 *v, const u32 *cv, const u32 *m0, const u32 *t) {
  static const u8 P[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
  u32 m[16], n[16];
  F (i, 8) v[i] = cv[i];
  F (i, 4) v[8 + i] = IV[i], v[12 + i] = t[i];
  F (i, 16) m[i] = m0[i];
  ncall++;
#define G(a, b, c, d, x, y)                                                                                                                \
  v[a] += v[b] + x;                                                                                                                        \
  v[d] = ROR(v[d] ^ v[a], 16);                                                                                                             \
  v[c] += v[d];                                                                                                                            \
  v[b] = ROR(v[b] ^ v[c], 12);                                                                                                             \
  v[a] += v[b] + y;                                                                                                                        \
  v[d] = ROR(v[d] ^ v[a], 8);                                                                                                              \
  v[c] += v[d];                                                                                                                            \
  v[b] = ROR(v[b] ^ v[c], 7);
  F (r, 7) {
    G(0, 4, 8, 12, m[0], m[1])
    G(1, 5, 9, 13, m[2], m[3])
    G(2, 6, 10, 14, m[4], m[5])
    G(3, 7, 11, 15, m[6], m[7])
    G(0, 5, 10, 15, m[8], m[9])
    G(1, 6, 11, 12, m[10], m[11])
    G(2, 7, 8, 13, m[12], m[13])
    G(3, 4, 9, 14, m[14], m[15])
    F (i, 16) n[i] = m[P[i]];
    F (i, 16) m[i] = n[i];
  }
}
static void cmp(u32 *o, const u32 *cv, const u32 *m, int x) {
  u32 v[16];
  core(v, cv, m, o + 8);
  F (i, 8) o[i] = v[i] ^ v[i + 8];
  FLT(o, 8);
}
static void xof(u32 *o, const u32 *k, u32 c) {
  u32 v[16], z[16] = {0}, t[4] = {c, 0, 0, 27};
  core(v, k, z, t);
  F (i, 8) o[i] = v[i] ^ v[i + 8], o[8 + i] = v[8 + i] ^ k[i];
  FLT(o, 16);
}
static void uhk(u32 *a, const u8 *ix, const u32 *T, int nt) {
  F (i, 8) a[i] = 0;
  F (b, 136) {
    if (!(b & 7)) {
      u32 h[8];
      F (i, 8) h[i] = a[i] >> 31, a[i] = a[i] << 1 ^ -h[i] & 0x8021;
      F (i, 8) a[i] ^= h[i + 7 & 7];
      a[1] ^= h[7];
      a[3] ^= h[7];
      a[4] ^= h[7];
    }
    u32 t = a[7];
    for (int i = 7; i; i--) a[i] = a[i - 1];
    a[0] = t;
    a[1] ^= t;
    a[3] ^= t;
    a[4] ^= t;
    F (j, nt) {
      const u32 *p = T + 2 * *ix++;
      F (i, 8) a[i] ^= p[i];
    }
  }
}
static void tb(u32 *T, const u32 *r, int n) {
  F (i, 8 * n) T[8 * n + i] = T[i] ^ r[i & 7];
  FLT(T + 8 * n, 8 * n);
}
#else
#define FLT(p, n)
void tb(u32 *, const u32 *, int), cmp(u32 *, const u32 *, const u32 *, int), xof(u32 *, const u32 *, u32),
    uh3(u32 *, const u8 *, const u32 *), uh2(u32 *, const u8 *, const u32 *);
#define uhk(a, i, T, n) (n == 3 ? uh3 : uh2)(a, i, T)
#endif
u32 TB[384];
static u8 IX[408];
static void ab(u32 *st, const u32 *m, u32 a, u32 b, u32 d) {
  st[8] = a;
  st[9] = b;
  st[10] = 64;
  st[11] = 128 | d;
  cmp(st, st, m, 0);
} // st: 12 words
#define U8 _Pragma("unroll") F (i, 8)
static inline void xt(u32 *a) {
  u32 t = a[7];
  a[7] = a[6];
  a[6] = a[5];
  a[5] = a[4];
  a[4] = a[3] ^ t;
  a[3] = a[2] ^ t;
  a[2] = a[1];
  a[1] = a[0] ^ t;
  a[0] = t;
}
static inline void lin(u32 *o, const u32 *a) {
  u32 p[8];
  U8 p[i] = a[i] ^ a[(i + 7) & 7];
  U8 o[i] = p[i] ^ p[(i + 6) & 7] ^ a[(i + 4) & 7];
}
static inline void linv(u32 *o, const u32 *a) { U8 o[i] = a[(i + 7) & 7] ^ a[(i + 5) & 7] ^ a[(i + 2) & 7]; }
// lane = 8*row+2*col+block
static inline u32 sr1(u32 w) {
  return (w & 255) | (w >> 2 & 0x3f00) | (w << 6 & 0xc000) | (w >> 4 & 0xf0000) | (w << 4 & 0xf00000) | (w >> 6 & 0x3000000) |
         (w << 2 & 0xfc000000);
}
static inline u32 isr1(u32 w) {
  return (w & 255) | (w << 2 & 0xfc00) | (w >> 6 & 0x300) | (w >> 4 & 0xf0000) | (w << 4 & 0xf00000) | (w << 6 & 0xc0000000) |
         (w >> 2 & 0x3f000000);
}
static NI void mcsr(u32 *a) {
  u32 t[8];
  U8 {
    u32 w = sr1(a[i]);
    t[i] = w ^ ROR(w, 8);
    a[i] = ROR(w, 8) ^ ROR(t[i], 16);
  }
  xt(t);
  U8 a[i] ^= t[i];
}
static inline void m4(u32 *c, const u32 *a, const u32 *b) {
  c[0] = a[0] & b[0];
  c[1] = a[0] & b[1] ^ a[1] & b[0];
  c[2] = a[0] & b[2] ^ a[1] & b[1] ^ a[2] & b[0];
  c[3] = a[0] & b[3] ^ a[1] & b[2] ^ a[2] & b[1] ^ a[3] & b[0];
  c[4] = a[1] & b[3] ^ a[2] & b[2] ^ a[3] & b[1];
  c[5] = a[2] & b[3] ^ a[3] & b[2];
  c[6] = a[3] & b[3];
}
static NI void mul(u32 *o, const u32 *a, const u32 *b) {
  u32 c[15], h[7], s[4], t[4];
  m4(c, a, b);
  c[7] = 0;
  m4(c + 8, a + 4, b + 4);
  F (i, 4) s[i] = a[i] ^ a[i + 4], t[i] = b[i] ^ b[i + 4];
  m4(h, s, t);
  F (i, 7) h[i] ^= c[i] ^ c[8 + i];
  F (i, 7) c[4 + i] ^= h[i];
  for (int i = 14; i > 7; i--) c[i - 8] ^= c[i], c[i - 7] ^= c[i], c[i - 5] ^= c[i], c[i - 4] ^= c[i];
  U8 o[i] = c[i];
  FLT(o, 8);
}
static NI void my(u32 *a) {
  u32 t[8];
  U8 t[i] = a[8 + i], a[8 + i] ^= a[i];
  xt(t);
  xt(t);
  xt(t);
  xt(t);
  xt(t);
  U8 a[i] = t[i];
} // times y
static NI void mul16(u32 *o, const u32 *a, const u32 *b) {
  u32 *p = TB + 80, *s = p + 8, *t = p + 16;
  U8 s[i] = a[i] ^ a[8 + i], t[i] = b[i] ^ b[8 + i];
  mul(s, s, t);
  mul(p, a, b);
  mul(t, a + 8, b + 8);
  xt(t);
  xt(t);
  xt(t);
  xt(t);
  xt(t);
  U8 o[i] = p[i] ^ t[i], o[8 + i] = s[i] ^ p[i];
}
static NI void x3(u32 *o, const u32 *a, const u32 *b) { U8 o[i] = a[i] ^ b[i]; }
static void tab(u32 *T, const u32 *r, int n) {
  U8 T[i] = 0;
  F (j, n) tb(T, r + 8 * j, 1 << j);
}
// o = r0 + sum g_r r_r in GF(256)[z]/(z^32+z^15+z^5+3); nt=3: rows r[8..88),e[0..16); nt=2: r[8..80)
static NI void uh(u32 *o, const u32 *r, const u32 *e, int nt) {
  if (nt == 3) {
    tab(TB, r + 8, 4);
    tab(TB + 128, r + 40, 4);
    tab(TB + 256, r + 72, 2);
    tb(TB + 256, e, 4);
    tb(TB + 256, e + 8, 8);
  } else tab(TB, r + 8, 5), tab(TB + 256, r + 48, 4);
  uhk(o, IX, TB, nt);
  U8 o[i] ^= r[i];
  FLT(o, 8);
}
// stage 2: h = two vectors (16 words each, 32 lanes) -> o: 16 words, cell 0 / cell 16, 8 lanes; key 64 bytes
static NI void st2(u32 *o, const u32 *h, const u8 *k) {
  F (i, 16) TB[i] = 0;
  F (j, 3)
    F (i, 16) {
      u32 w = (h[i] >> 8 * j + 8 & 255) | (h[16 + i] >> 8 * j + 8 & 255) << 16;
      F (e, 1 << j) TB[16 * ((1 << j) + e) + i] = TB[16 * e + i] ^ w;
    }
  u32 *t = TB + 128;
  F (y, 2) {
    F (l, 2) {
      u32 a[8] = {0};
      F (b, 8) {
        xt(a);
        u32 w = ((u32 *)k)[8 * y + b];
        _Pragma("unroll") F (s, 8) {
          const u32 *p = TB + 16 * (w >> 4 * s & 7) + 8 * l;
          U8 a[i] ^= p[i] << s;
        }
      }
      U8(y ? o : t)[8 * l + i] = a[i];
    }
  }
  my(o);
  F (i, 16) o[i] ^= t[i] ^ (h[i] & 255) ^ (h[16 + i] & 255) << 16;
  F (r, 3) {
    F (i, 16) t[i] = o[i] >> 8 & 0xff00ff, o[i] = (o[i] & 0xff00ff) ^ t[i] << GA ^ t[i] << GB;
    my(t);
    F (i, 16) o[i] ^= t[i];
  }
  FLT(o, 16);
}
