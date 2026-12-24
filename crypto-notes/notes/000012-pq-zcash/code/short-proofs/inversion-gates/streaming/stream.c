// The streamed prover of section E: y0 = AES_k0(x) + x and y1 = AES_k1(x + w0) + x + w0, with 69 trees of four leaves in groups of 8.
// Vectors are held in bit planes: word i of a row has bit i of 32 bytes, 16 from each block.
// SPEC and BUILD, set by build.sh, are digests of spec.txt and of the firmware's sources.
#define GA 5 // modulus z^8+z^GA+z^GB+y
#define GB 3
#include "params.h"
#include "kernels.h"
#define NT 69
#define NG 9
#ifdef X86
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static u32 OB[9999];
static int on;
static int cheat, false_zero; // for the tests
static u32 role = 1;
#define ROLE role
static const u32 *forced_k0;
#define OUT(w) OB[on++] = (w)
#define MARK(v)
#else
#define OUT(w) *(volatile u32 *)0x40000004 = (w)
#define MARK(v) *(volatile u32 *)0x40000000 = (v)
void *memset(void *p, int c, unsigned n) {
  u8 *q = p;
  while (n--) *q++ = c;
  return p;
}
void __aeabi_memclr4(u32 *p, unsigned n) {
  for (n >>= 2; n--;) *p++ = 0;
}
void __aeabi_memcpy4(u32 *p, const u32 *q, unsigned n) {
  for (n >>= 2; n--;) *p++ = *q++;
}
#endif
#define EV 0x55555555u
#ifndef ROLE
#define ROLE 1 // the role tag: a proof that signs the message
#endif
// For faults.py. LAX reads the request twice and derives the randomness from the first reading. VARIANT changes a label of the chain.
// TAG0 and TAG1 shorten the tag on which the two passes are compared.
#ifndef VARIANT
#define VARIANT 0
#endif
#ifndef TAG0
#define TAG0 0xffffffffu
#define TAG1 0xffffu
#endif
static u32 US[186], VH[8][88], ZR[16][10], LT[2][80], st[12], kc[8], TG[NT + NG + 1];
static const u32 spec[8] = {SPEC}, build[8] = {BUILD};
static u32 RQ[24]; // private copy of the request: k0 (set by the device), id, message, rnd
static unsigned short TH[NT + NG + 1];
#define RK (VH[0])
#define U US
#define S (US + 98)
// Slices two blocks of 16 bytes into eight bit planes.
static void bs(u32 *o, const u8 *a, const u8 *b) {
  F (i, 8) o[i] = 0;
  F (n, 16) {
    int l = 8 * (n & 3) + 2 * (n >> 2);
    u32 w = a[n] | b[n] << 8;
    F (i, 8) o[i] |= ((w >> i & 1) | (w >> i + 7 & 2)) << l;
  }
}
static void c63(u32 *a) {
  a[0] = ~a[0];
  a[1] = ~a[1];
  a[5] = ~a[5];
  a[6] = ~a[6];
}
// Round keys of k0 and k1, with w0 folded in.
static NI void ks(u32 *o, const u32 *in) {
  u32 K[16], w[12];
  u8 *k = (u8 *)K;
  F (i, 16) K[i] = i < 8 ? in[i] : 0;
  F (i, 8) w[i] = IV[i & 3];
  ab(w, K, 0, 0, 8);
  F (i, 4) K[4 + i] = w[i], K[12 + i] = w[4 + i];
  bs(w, k + 32, k + 48); // (k1,w)=H(k0,id)
  u32 rc = 1;
  F (r, 11) {
    bs(o + 8 * r, k, k + 16);
    if (r) c63(o + 8 * r); // public keys only
    F (b, 2) {
      u8 *q = k + 16 * b;
      F (i, 4) q[i] ^= SB[q[12 + (i + 1 & 3)]];
      q[0] ^= rc;
      F (i, 12) q[4 + i] ^= q[i];
    }
    rc = rc << 1 ^ (rc >> 7) * 0x11b;
  }
  F (i, 8) o[i] ^= w[i], o[80 + i] ^= w[i];
}
// Raises 32 bytes to the power 254.
static NI void inv(u32 *o, const u32 *a) {
  u32 b[8], c[8], d[8];
  mul(b, a, a);
  mul(c, b, a);
  mul(d, c, c);
  mul(d, d, d);
  mul(b, b, d);
  mul(c, c, d);
  F (i, 4) mul(c, c, c);
  mul(o, c, b);
}
static NI void rows(int j, int r, const u32 *a, const u32 *b) { // planes a,b of row r of tree j
  if (r > 10) {
    F (i, r > 11 ? 2 : 8) ZR[2 * j][8 * r - 88 + i] = a[i], ZR[2 * j + 1][8 * r - 88 + i] = b[i];
    return;
  }
  u32 t[8], p[8];
  U8 t[i] = b[i];
  xt(t);
  U8 VH[j][8 * r + i] = t[i] ^ a[i];
  if (!r) return;
  u32 *L = LT[j >> 2] + 8 * r - 8;
  U8 t[i] = L[i];
  xt(t);
  if (r < 10) {
    lin(p, b);
    U8 t[i] ^= p[i];
    xt(t);
    lin(p, a);
  } else {
    linv(p, b);
    U8 t[i] ^= p[i];
    xt(t);
    linv(p, a);
  }
  U8 L[i] = t[i] ^ p[i];
  FLT(L, 8);
}
// Merges row r of the trees of a group into an element of E for each byte.
static NI void mrg(u32 *o, int r, int n) {
  F (l, 2) {
    u32 a[8] = {0};
    for (int j = 4 * l; j < 4 * l + 4 && j < n; j++) {
      xt(a);
      xt(a);
      U8 a[i] ^= VH[j][8 * r + i];
    }
    U8 o[8 * l + i] = a[i];
  }
}
static void dup(u32 *o, const u32 *a, int s) {
  F (i, 16) {
    u32 w = a[i] & EV;
    w |= w << 1;
    o[i] = s ? isr1(w) : w;
  }
}
static u32 pex(u32 w) {
  w = w >> 1 & EV;
  w = (w | w >> 1) & 0x33333333;
  w = (w | w >> 2) & 0xf0f0f0f;
  w = (w | w >> 4) & 0xff00ff;
  return (w | w >> 8) & 65535;
}
static void cm(u32 *o, u32 d) {
  F (i, 16) o[i] = -(d >> i & 1);
}
static int sh(int j, int n) {
  int m = n - (j & 4);
  return 2 * ((m > 4 ? 4 : m) - 1 - (j & 3));
}
// end of group. prover: D=0, writes RA (R 8, A1 4). verifier: D=deltas, C=const rows, reads RA
static NI void fin(int n, u32 *RA, const u8 *D, const u32 *C) {
  u32 h[16], e[16], *X = TB + 64, *s = TB, *t = TB + 16, *z = TB + 32, *w = TB + 48, d = 0;
  u8 *k = (u8 *)TB;
  F (i, 4) xof(TB + 16 * i, st, i);
  F (i, 68) {
    u32 a = k[3 * i] | k[3 * i + 1] << 8 | k[3 * i + 2] << 16;
    _Pragma("unroll") F (j, 6) IX[6 * i + j] = (a >> 4 * j & 15) * 4 + 64 * (j % 3);
  }
  F (i, 16) e[i] = i < 10 ? U[88 + i] : 0;
  if (!D) uh(RA, U, e, 3);
  F (i, 8) h[i] = RA[i];
  F (j, n) {
    u32 *p = h + 8 * (~j & 1);
    F (i, 16) e[i] = i < 10 ? ZR[2 * j + 1][i] : 0;
    xt(e);
    xt(e + 8);
    F (i, 10) e[i] ^= ZR[2 * j][i];
    uh(p, VH[j], e, 3);
    if (D) {
      cm(e, D[j]);
      mul(e, e, RA);
      F (i, 8) p[i] ^= e[i];
      d |= D[j] << sh(j, n) + 2 * (j & 4);
    }
    if (!(j & 1)) ab(st, h, j, 0, 2);
    else if (j == n - 1) {
      F (i, 8) h[8 + i] = 0;
      ab(st, h, j, 0, 2);
    }
  }
  MARK(4);
  F (i, 136) {
    u32 a = IX[3 * i] | (IX[3 * i + 1] & 4) << 4, b = IX[3 * i + 2];
    IX[2 * i] = a;
    IX[2 * i + 1] = b;
  }
  mrg(X, 10, n);
  for (int r = 1; r < 11; r++) {
    if (r > 1) {
      F (i, 16) s[i] = LT[i >> 3][8 * r - 16 + (i & 7)];
      mcsr(s);
      mcsr(s + 8);
    } else dup(s, X, 0);
    if (r < 10) mrg(t, r, n);
    else {
      F (i, 16) e[i] = LT[i >> 3][72 + (i & 7)];
      dup(t, e, 1);
    }
    F (i, 16) z[i] = 0;
    F (j, n)
      F (i, 2) z[2 * (j & 4) + sh(j, n) + i] = ZR[2 * j + i][r - 1];
    if (D) {
      cm(e, d);
      F (l, 2) {
        mul(w, e + 8 * l, C + 8 * r - 8);
        U8 s[8 * l + i] ^= w[i];
        if (r > 9) {
          mul(w, e + 8 * l, C + 80);
          U8 t[8 * l + i] ^= w[i];
        }
      }
    }
    F (i, 16) s[i] ^= z[i], t[i] ^= z[i];
    my(z);
    F (i, 16) t[i] ^= z[i];
    mul16(w, s, t);
    if (D) {
      F (i, 16) z[i] ^= e[i];
      mul16(z, z, e);
      F (i, 16) w[i] ^= z[i], z[i] = 0;
    } else {
      u32 b = U[87 + r], *tt = r < 10 ? U + 8 * r : S + 80;
      tt[0] ^= b;
      F (l, 2) {
        mul(e, S + 8 * r - 8, t + 8 * l);
        mul(e + 8, tt, s + 8 * l);
        U8 t[8 * l + i] = e[i] ^ e[8 + i];
      }
      tt[0] ^= b;
      F (i, 16) s[i] &= b;
      my(s);
      F (i, 16) z[i] ^= s[i] ^ t[i];
    }
    U8 VH[0][8 * r + i] = w[i], VH[1][8 * r + i] = w[8 + i], VH[2][8 * r + i] = z[i], VH[3][8 * r + i] = z[8 + i];
  }
  MARK(5);
  s = LT[1];
  t = s + 16;
  z = s + 32;
  F (i, 16) {
    u32 a = pex(X[i]);
    s[i] = a & 255;
    t[i] = a >> 8;
  }
  my(t);
  F (i, 4) uh(LT[0] + 8 * i, VH[i] + 8, 0, 2);
  xof(e, st, 0);
  st2(z, LT[0], (u8 *)e);
  F (i, 16) z[i] ^= s[i] ^ t[i];
  if (D) {
    F (i, 16) s[i] = ((u8 *)(RA + 8))[i];
    cm(e, d);
    mul16(t, s, e);
    F (i, 16) z[i] ^= t[i] ^ s[i] << 16;
  } else
    F (i, 16) {
      z[i] ^= (pex(U[80 + (i & 7)]) >> (i & 8) & 255) << 16;
      ((u8 *)(RA + 8))[i] = z[i] >> 16;
    }
  ab(st, z, VARIANT, 0, 3);
}
// Absorbs the header (k0, id, message; y0, y1 and the role tag), starting from iv.
static void hdr(const u32 *in, const u32 *Y) {
  u32 m[16];
  F (i, 8) st[i] = spec[i];
  ab(st, in, 0, 0, 0);
  F (i, 16) m[i] = i < 8 ? Y[i] : 0;
  ab(st, m, 1, ROLE, 0);
}
// The last challenge, under a label of its own.
static void last(u32 *D) {
  F (i, 16) D[i] = 0;
  ab(st, D, 0, 0, 9);
  F (i, 5) D[i] = st[i];
}
// Absorbs the four digests (32 words) and c_j (98 words) of a tree.
static void hsh(const u32 *c) {
  F (i, 7) ab(st, c + 16 * i, i, 0, 1);
  ab(st, c + 112, c[128], c[129], 4);
}
#define SG (TB + 96)
#ifdef X86
static int outw(int n) {
  F (i, n) OUT(SG[i]);
  return 0;
}
#else
int outw(int);
#endif
static volatile int md; // second copy of the mode
// Releases n words, or stores or compares their tag.
static NI int chunk(int mode, int i, int n, const u32 *st) {
  volatile u32 *g = TG + i;
  volatile unsigned short *h = TH + i;
  if (mode == 1) {
    *g = st[0] & TAG0;
    *h = st[1] >> 16 & TAG1;
    return 0;
  }
  if (mode && (*g ^ st[0] & TAG0 | *h ^ st[1] >> 16 & TAG1)) return 1;
  if (md && (md == 1 || (*g ^ st[0] & TAG0 | *h ^ st[1] >> 16 & TAG1))) return 1;
  return outw(n);
}
static void put(const u32 *p, int n) {
  F (i, 98) SG[i] = i < n ? p[i] : 0;
}
static NI void xr(u32 *b, u32 *c, const u32 *u) {
  U8 {
    u32 x = b[16 + i] ^ b[48 + i], y = b[32 + i];
    c[i] = u[i] ^ b[i] ^ x ^ y;
    b[16 + i] = x;
    b[32 + i] = y ^ b[48 + i];
  }
}
static NI void fetch(const u32 *request) {
  F (i, 20) RQ[4 + i] = request[i];
}
// kc = Coin(rt; two blocks), where the first is in c.
static void coin(const u32 *rt, u32 *c, const u32 *u, const u32 *v) {
  u32 k[12];
  F (i, 8) k[i] = rt[i];
  ab(k, c, 0, 0, 5);
  F (i, 8) c[i] = u[i], c[8 + i] = v ? v[i] : 0;
  ab(k, c, 0, 0, 6);
  F (i, 8) kc[i] = k[i];
}
// mode 0: single pass; 1: tags only; 2: release on match
static NI int pass(const u32 *seed, const u32 *request, int mode) {
  u32 *b = TB, *c = TB + 64, *sd = TB + 208, Y[12];
  MARK(1);
  xof(b, seed, 0); // x, k0, rt
  F (i, 4) RQ[i] = b[4 + i];
#ifdef X86
  if (forced_k0)
    F (i, 4) RQ[i] = forced_k0[i];
#endif
#ifdef LAX
  fetch(request);
  F (i, 16) c[i] = RQ[i];
  coin(b + 8, c, RQ + 16, build);
  MARK(7);
  fetch(request);
#endif
  ks(RK, RQ);
  bs(U + 80, (u8 *)b, (u8 *)b);
  x3(S, U + 80, RK);
  for (int r = 1; r < 11; r++) {
    u32 *s = S + 8 * r - 8, *t = r < 10 ? U + 8 * r : S + 80, z = 0;
    U8 z |= s[i];
    U[87 + r] = z = ~z;
    inv(t, s);
#ifdef X86
    if (cheat > 0 && r == 1 + cheat % 10) t[cheat / 10 % 8] ^= 1u << cheat / 80 % 32;
    if (r == false_zero) { // a zero bit of 1 at an input s of the second block, with (s + 1)(t + 1) = 1
      u32 m = 2, w[8], big = 0;
      for (int i = 1; i < 8; i++) big |= s[i];
      while (!(big & m)) m <<= 2;
      s[0] ^= m, inv(w, s), s[0] ^= m, w[0] ^= m;
      U8 t[i] = t[i] & ~m | w[i] & m;
      U[87 + r] = z |= m;
    }
#endif
    s[0] ^= z;
    lin(Y, t);
    if (r < 10) {
      mcsr(Y);
      x3(s + 8, Y, RK + 8 * r);
    } else U8 Y[i] = sr1(Y[i]) ^ RK[80 + i] ^ U[80 + i];
  }
  md = mode;
  put(Y, 8);
  hdr(RQ, SG);
#ifndef LAX
  F (i, 8) c[i] = st[i], c[8 + i] = RQ[16 + i];
  coin(b + 8, c, build, 0);
#endif
  if (chunk(mode, NT + NG, 8, st)) return 1;
  F (g, NG) {
    int n = g < 8 ? 8 : NT - 64;
    MARK(2);
    xof(b, kc, ~g);
    U8 U[i] = b[i], U[80 + i] = U[80 + i] & EV | b[8 + i] & ~EV;
    F (i, 160) ((u32 *)LT)[i] = 0;
    F (j, n) {
      F (i, 2) xof(sd + 16 * i, kc, 16 * g + 2 * j + i);
      F (q, 7) {
        F (a, 4) xof(b + 16 * a, sd + 8 * a, q);
        if (!q)
          F (i, 32) c[i] = b[2 * (i & 24) + (i & 7)];
        else {
          xr(b, c + 24 + 16 * q, U + 16 * q - 8);
          rows(j, 2 * q - 1, b + 16, b + 32);
        }
        xr(b + 8, c + 32 + 16 * q, U + 16 * q);
        rows(j, 2 * q, b + 24, b + 40);
      }
#ifdef X86
      if (cheat < 0 && g == 3 && j == -cheat % 8) c[32 + -cheat / 8 % 98] ^= 1u << -cheat / 800 % 32;
#endif
      hsh(c);
      if (chunk(mode, 8 * g + j, 98, st)) return 1;
    }
    MARK(3);
    fin(n, Y, 0, 0);
    put(Y, 12);
    F (i, 8) b[i] = st[i];
    if (mode) ab(b, SG, 0, 0, 7);
    if (chunk(mode, NT + g, 12, b)) return 1;
  }
  return 0;
}
// The opening of tree j: three seeds and one digest.
static NI void stage(u32 *o, const u32 *k, const u32 *D, int j) {
  u32 d = D[j >> 4] >> 2 * (j & 15) & 3, t[16];
  F (i, 2) xof(o + 16 * i, k, 2 * j + i);
  xof(t, o + 8 * d, 0);
  F (i, 8) o[8 * d + i] = t[i];
}
// request: id (4 words), message (8), rnd (8). prot = 1 is the two-pass mode.
static int prove(const u32 *seed, const u32 *request, int prot) {
  static u32 k1[8], D1[5];
  u32 *D = TB + 64;
  volatile u32 x = 0, J = 0;
  fetch(request);
  if (prot) {
    pass(seed, request, 1);
    last(D);
    F (i, 8) k1[i] = kc[i];
    F (i, 5) D1[i] = D[i];
  }
  if (pass(seed, request, 2 * prot)) return 1;
  MARK(6);
  last(D);
  put(D, 5);
  if (prot) {
    F (i, 5) x |= SG[i] ^ D1[i];
    if (x) return 1;
  }
  if (outw(5)) return 1;
  F (j, NT) {
    stage(SG, kc, D, j);
    if (prot) {
      stage(TB, k1, D1, J++);
      F (r, 2) {
        F (i, 32) x |= TB[i] ^ SG[i];
        if (x) return 1;
      }
    }
    if (x || outw(32)) return 1;
  }
  return 0;
}
#ifdef X86
#include "verifier.h"
#else
void _start(void) {
  u32 *p = (u32 *)0x60000000;
  int r = prove(p, p + 8, PROT);
  MARK(99 - r);
  for (;;);
}
#endif
