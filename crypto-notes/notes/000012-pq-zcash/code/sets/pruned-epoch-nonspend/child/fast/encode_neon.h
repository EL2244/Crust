// encode_neon.h: en::tree for AArch64. A column is 8 words: the message blocks, and one that joins the first 4 words and the last 4.
// The top levels go through memory once, tile by tile; 2^11 points are then finished and hashed in the caches.
// If all parts depend on x >> 1, but for a few odd coefficients, the columns are transformed on half the points.
extern "C" {
void fft_pass1(V *, long, long, long, const F *, long, const F *, long, long, const void *),
    fft_pass2(V *, long, long, long, const F *, long, const F *, long, long, const void *),
    fft_pass3(V *, long, long, long, const F *, long, const F *, long, long, const void *);
struct Lane { // lane 15 of a call, which is left to the next group's transform
  V *key, *message;
  u32 counter[2];
};
typedef void Bottom(const V *, V *, V *, Lane *, const F *, long, const F *);
Bottom fft_bottom, fft_bottom_twice, fft_bottom_hash, fft_bottom_twice_hash;
void b3_fifteen(V *o, const V *key, const V *message, const V *counter, u32 length, u32 flags);
}
AI long place(long p) { return p + (p >> 6); } // gaps keep the streams of a pass in different cache sets
AI F packed(u64 t) { return _mm_set_epi64x(t ^ t >> 60 ^ t >> 61 ^ t >> 63, t); }
struct Tw {
  F b[20];
  Tw(long y, int m) {
    for (int l = 0; l < m; l++) b[l] = packed(omf(y >> m - 1 - l));
  }
};
static F EV_[1024];
static void (*const PASS[4])(V *, long, long, long, const F *, long, const F *, long, long, const void *) = {0, fft_pass1, fft_pass2, fft_pass3};
AI int radix(int left) { return left % 3 ? left % 3 : 3; }
// levels l..e-1 of m on n points from p on; the first pass reads d + off; n / 2 lines a pass are prefetched from next on
static void passes(const Tw &t, int m, int l, int e, V *d, long off, long p, long n, const V *next) {
  for (int k; l < e; l += k, off = 0, next += n / 2) {
    k = radix(e - l);
    long s = 1L << m - l - k, st = place(s), r = s > 64 ? st : s;
    PASS[k](d + place(p), 64 * st, 64 * r, n >> m - l, EV_, p >> m - l, t.b + l, off, 64 * (place(s << k) - r), next);
  }
}
static int tree_neon(VU *out, vector<Part> &P, int w, int mc, long nx, int tl, int jt, int lu, int um) {
  int ws = w + 7 & ~7, nc = ws / 8, wc = ncol(w), h = -1, od = 0, wp = 0;
  if (mc < 5 || mc > 16 || nx % 16) return 0;
  if (lu && um < 1 << lu) od = um > 1 << lu - 1 ? lu - 63 + __builtin_clzl(2L * (um - (1 << lu - 1)) - 1) : 63; // odd coefficients are multiples of 2^od, plus one
  for (auto &q : P) {
    wp += q.w;
    if (!q.src) continue;
    int z = q.dl || od > 3;
    if (z && !q.dl && (od < 4 || q.kc % 32 || od < 63 && mc < 13)) return 0;
    if (q.dl > 1 || h >= 0 && h != z || q.kc % 16) return 0;
    h = z;
  }
  if (h < 0 || wp < ws) return 0;
  if (!EV_[1][0])
    for (int g = 0; g < 1024; g++) EV_[g] = packed(omf(2 * g));
  struct Half {
    const u64 *p;
    long st, n; // words between coefficients, and their number
    int odd;
  } hf[64];
  static const u64 zero[4] __attribute__((aligned(32))) = {};
  for (int i = 0, o = 0, j = 0; i < 2 * nc; i++, o += 4) { // words 4 i .. 4 i + 3
    if (o == P[j].w) j++, o = 0;
    Part &q = P[j];
    int two = h && !q.dl;
    hf[i ? i < 2 * nc - 1 ? i + 1 : 1 : 0] = {q.src ? q.src + o : zero, (long)q.w << two, q.src ? q.kc >> two : 0, two && od < 63};
  }
  int m = mc - h, u = omp_get_max_threads() > 1 ? std::min(m, m > 15 ? 10 : 9) : m < 12 ? m : 10, top = m - u, tile = top > 4 ? 8 : 16, mo = std::max(mc - od, 0), first = std::max(0, u - 9), nb = omp_get_max_threads() > 1 ? std::max(1, 32 >> top) : 1;
  long sub = place(1L << u) + 1, nsub = 1L << top, len = sub * nsub + 1;
  auto fill = [&](V *d, int c, long p) { // 16 points
    Half &s = hf[2 * c], &t = hf[2 * c + 1];
    const u64 *a = p < s.n ? s.p + p * s.st : zero, *b = p < t.n ? t.p + p * t.st : zero;
    long sa = p < s.n ? s.st : 0, sb = p < t.n ? t.st : 0;
    for (F *o = (F *)d, *e = o + 64; o < e; o += 4, a += sa, b += sb) {
      F x = ((F *)a)[0], y = ((F *)a)[1], z = ((F *)b)[0], u = ((F *)b)[1];
      o[0] = x, o[1] = y, o[2] = z, o[3] = u;
    }
  };
  V *S = (V *)pbig(64 * nc * len), *B = top ? (V *)pbig(64 * nb * nc * len) : 0, *O = 0; // the coefficients, and the output of the top levels
  _Pragma("omp parallel for schedule(dynamic, 16)") for (long p = 0; p < 1L << m; p += 16) for (int c = 0; c < nc; c++)
      fill(S + c * len + (p >> u) * sub + place(p & (1 << u) - 1), c, p);
  for (int i = 0; i < 2 * nc; i++)
    if (hf[i].odd && !O) O = (V *)pbig(64 * nb * nc << mo);
  long batch = top ? (long)nb << mc : nx;
  _Pragma("omp parallel") {
    V *cv, *tail, *own, MM[32] __attribute__((aligned(64))), *M = MM, D[16], cn[2];
    _Pragma("omp critical") cv = (V *)pbig(64 * ((16L << u + h - 4) + sub + 1));
    tail = cv + (8L << u + h - 4);
    own = tail + (8L << u + h - 4);
    for (long x1 = 0; x1 < nx; x1 += batch) {
      long n1 = std::min(batch, nx - x1), cs = n1 - 1 >> mc;
      if (top) {
        _Pragma("omp for schedule(dynamic)") for (long i = 0; i < (cs + 1) * nc << u - 8; i++) {
          long c = (i >> u - 8) % nc, s = (i >> u - 8) / nc, p0 = (i & (1 << u - 8) - 1) << 8, j = 0;
          V *d = B + (s * nc + c) * len, *e = S + c * len;
          Tw t(x1 + (s << mc) >> h, m);
          for (long y = p0, p; p = place(y), y < p0 + 256; y += tile) // the top levels, on a few points of each block
            for (int l = 0, k; l < top; l += k) {
              for (long g = 0; g < nsub && !l; g++)
                UN for (int z = 0; z < 16; z++) if (z < 8 || tile > 8) asm volatile("dc zva,%0" ::"r"(d + p + g * sub + z) : "memory"); // not fetched
              k = l || top == 6 ? radix(top - l) : std::min(top, 2);
              for (long g = 0; g < nsub; g++)
                if (!(g >> top - l - k & (1 << k) - 1))
                  PASS[k](d + p + g * sub, 64 * sub << top - l - k, 64 * tile, 1, EV_, g >> top - l, t.b + l, l ? 0 : 64 * (e - d), 0,
                          e + (j++ & nsub - 1) * sub + place(y + tile));
            }
              if (!p0 && hf[2 * c].odd | hf[2 * c + 1].odd) {
                V *d = O + (s * nc + c << mo);
                for (long j = 0; j < 1L << mo; j++)
                  for (int e = 0; e < 2; e++) {
                    Half &f = hf[2 * c + e];
                    long z = j << od - 1;
                    memcpy((u64 *)(d + j) + 4 * e, f.odd && z < f.n ? f.p + z * f.st + f.st / 2 : zero, 32);
                  }
                ffti((VQ *)d, mo, x1 + (s << mc) >> od, 4);
              }
        }
      }
      _Pragma("omp for schedule(dynamic)") for (long k = 0; k <= n1 - 1 >> u + h; k++) {
        long x0 = x1 + (k << u + h), ng = std::min(1L << u + h, nx - x0) / 16;
        Tw t(x0 >> h, u);
        Lane job = {};
        for (int c = 0; c < nc; c++) {
          V *d = own, *e = top ? B + ((k >> top) * nc + c) * len + (k & nsub - 1) * sub : S + c * len;
          long off = 64 * (e - d);
          passes(t, u, 0, first, d, off, 0, 1L << u, d);
          V *next = c + 1 < nc ? e + len : e - c * len + (top ? sub : 0);
          u64 T = TG(K_COL, tl, c ? c - 1 : nc - 1);
          for (int z = 0; z < 4; z++) ((VU *)cn)[4 + z] = VU{} + (u32)(T >> 32);
          for (long g = 0; g < ng; g++) {
            long p = 16 * g >> h, x = x0 + 16 * g;
            M = MM + (M == MM) * 16;
            V *lo = c ? M : cv + 8 * g, *hi = c ? M + 8 : tail + 8 * g;
            UN for (int z = 8; z < 16; z++) __builtin_prefetch(cv + 8 * g + z, 1);
            if (!(p & 511)) passes(t, u, first, u - 3, d, first ? 0 : off, p, std::min(512L, 1L << u), next + place(p));
            (job.key ? h ? fft_bottom_twice_hash : fft_bottom_hash : h ? fft_bottom_twice : fft_bottom)(d + place(p), lo, hi, &job, EV_, p >> 3, t.b + u - 3);
            if (hf[2 * c].odd | hf[2 * c + 1].odd) { // adds om(x) times the odd part, which is constant on 2^od points
              VQ *o = (VQ *)(O + ((k >> top) * nc + c << mo) + ((x & (1L << mc) - 1) >> od)), b[4];
              if (!g || !(x & (1L << od) - 1))
                for (int l = 0; l < 16; l++)
                  for (int q = 0; q < 4; q++) {
                    VU y = (VU)mv(o[q], tw(OMT[0][l]));
                    for (int i = 0; i < 4; i++) ((u32 *)(D + 4 * q + i))[l] = y[i];
                  }
              for (int q = 0; q < 4; q++) b[q] = mv(o[q], tw(omf(x)));
              for (int e = 0; e < 2; e++)
                if (hf[2 * c + e].odd)
                  for (int i = 0; i < 8; i++) {
                    VU y = VU{} + ((u32 *)b)[8 * e + i], *a = (VU *)((e ? hi : lo) + i), *s = (VU *)(D + 8 * e + i);
                    UN for (int z = 0; z < 4; z++) a[z] ^= s[z] ^ y;
                  }
            }
            if (!c) continue;
            for (int z = 0; z < 4; z++) ((VU *)cn)[z] = (VU{0, 1, 2, 3} + (u32)(x + 4 * z) << jt) + (u32)T;
            b3_fifteen(cv + 8 * g, cv + 8 * g, M, cn, 64, 27);
            job = {cv + 8 * g, M, {((u32 *)cn)[15], (u32)(T >> 32)}};
          }
        }
        if (job.key) {
          u32 y[16], z[16];
          for (int i = 0; i < 16; i++) z[i] = ((u32 *)(job.message + i))[15], y[i] = ((u32 *)(job.key + i % 8))[15];
          compress((u64 *)y, (u64 *)z, job.counter[0] | (u64)job.counter[1] << 32, (u64 *)y, 64, 27);
          for (int i = 0; i < 8; i++) ((u32 *)(job.key + i))[15] = y[i];
        }
        u64 T = TG(K_COL, tl, nc - 1);
        memset(M + 8, 0, 512);
        for (long g = 0; g < ng; g++) {
          long x = x0 + 16 * g;
          if (wc == nc) {
            memcpy(M, tail + 8 * g, 512);
            for (int z = 0; z < 4; z++) ((VU *)cn)[z] = (VU{0, 1, 2, 3} + (u32)(x + 4 * z) << jt) + (u32)T, ((VU *)cn)[4 + z] = VU{} + (u32)(T >> 32);
            b3_half(cv + 8 * g, cv + 8 * g, M, cn, 64, 27);
          }
          for (int z = 0; z < 32; z++) out[x / 4 * 8 + z] = ((VU *)(cv + 8 * g + z % 8))[z / 8];
        }
      }
    }
    _Pragma("omp critical") unbig(cv);
  }
  unbig(S);
  unbig(B);
  unbig(O);
  return 1;
}
