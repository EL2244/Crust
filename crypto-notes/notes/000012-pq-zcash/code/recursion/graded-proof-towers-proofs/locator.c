// gcc -O2 -w -march=native locator.c -lm -o locator
// Reed-Solomon decoding with erasures over GF(2^128), error locator by a transposed additive FFT; counts products.
// locator m k e rows naive [errors]: length 2^m, dimension k, bound e, at most 4 rows; naive = 1 compares syndromes
// with direct sums
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <wmmintrin.h>
typedef unsigned __int128 F;
typedef unsigned long u64;
typedef unsigned char u8;
#define R(i, n) for (long i = 0; i < (n); i++)
static inline F fm(F a, F b) {
    __m128i x, y;
    memcpy(&x, &a, 16);
    memcpy(&y, &b, 16);
    __m128i l = _mm_clmulepi64_si128(x, y, 0), h = _mm_clmulepi64_si128(x, y, 0x11),
            m = _mm_clmulepi64_si128(x, y, 1) ^ _mm_clmulepi64_si128(x, y, 0x10), p = _mm_set_epi64x(0, 0x87);
    __m128i t = _mm_clmulepi64_si128(h, p, 1);
    m ^= t;
    h ^= _mm_srli_si128(m, 8);
    l ^= _mm_slli_si128(m, 8);
    l ^= _mm_clmulepi64_si128(h, p, 0);
    F r;
    memcpy(&r, &l, 16);
    return r;
}
static F inv(F a) {
    F r = 1;
    R(i, 127) a = fm(a, a), r = fm(r, a);
    return r;
}
static long FF, KF, KK, XR, *C = &KF;
static F *OM, CB[32];
static void fft(F *a, int m, long o) {
    for (int j = m; j--;)
        for (long b = 0; b < 1L << m; b += 2L << j) {
            F w = OM[o + b >> j];
            for (long i = b; i < b + (1L << j); i++) a[i] ^= fm(w, a[i + (1L << j)]), a[i + (1L << j)] ^= a[i];
        }
    *C += (long)m << m >> 1;
}
static void tft(F *a, int m, long o) {
    R(j, m) for (long b = 0; b < 1L << m; b += 2L << j) {
        F w = OM[o + b >> j];
        for (long i = b; i < b + (1L << j); i++) a[i] ^= a[i + (1L << j)], a[i + (1L << j)] ^= fm(w, a[i]);
    }
    *C += (long)m << m >> 1;
}
static void ifft(F *a, int m, long o) {
    R(j, m) for (long b = 0; b < 1L << m; b += 2L << j) {
        F w = OM[o + b >> j];
        for (long i = b; i < b + (1L << j); i++) a[i + (1L << j)] ^= a[i], a[i] ^= fm(w, a[i + (1L << j)]);
    }
    *C += (long)m << m >> 1;
}
static void cut(F *a, int m, int k, long o) {
    for (int j = m; j-- > k;) {
        F w = OM[o >> j];
        R(i, 1L << j) a[i] ^= fm(w, a[i + (1L << j)]);
    }
    *C += 1L << m;
    fft(a, k, o);
}
static void nov(F *a, int r) {
    for (int j = r; j--;)
        for (long b = 0; b < 1L << r; b += 2L << j)
            for (long i = 2L << j; i-- > 1L << j;)
                R(t, j) if ((t & j) == t) a[b + i - (1L << j) + (1L << t)] ^= a[b + i], XR++;
}
static void tnv(F *a, int r) {
    R(j, r)
    for (long b = 0; b < 1L << r; b += 2L << j)
        for (long i = 1L << j; i < 2L << j; i++)
            R(t, j) if ((t & j) == t) a[b + i] ^= a[b + i - (1L << j) + (1L << t)], XR++;
}
static long zp(const u8 *in, long o, int m, F *p, F *t) {
    if (!m) {
        p[0] = in[0] ? 1 : OM[o];
        p[1] = !in[0];
        return !in[0];
    }
    long h = 1L << m - 1;
    memset(p, 0, 16 * (2 * h + 1));
    long a = zp(in, o, m - 1, p, t + 2 * h + 1);
    memset(t, 0, 16 * (2 * h + 1));
    long b = zp(in + h, o + h, m - 1, t, t + 2 * h + 1);
    if (a + b == 2 * h) {
        memset(p, 0, 32 * h);
        p[0] = OM[o >> m];
        p[2 * h] = 1;
    } else if (!a)
        memcpy(p, t, 16 * (h + 1));
    else if (b) {
        fft(p, m, 0);
        fft(t, m, 0);
        R(i, 2 * h) p[i] = fm(p[i], t[i]);
        *C += 2 * h;
        ifft(p, m, 0);
    }
    return a + b;
}
static u64 rs = 88172645463325252ULL;
static u64 rn() {
    rs ^= rs << 13;
    rs ^= rs >> 7;
    rs ^= rs << 17;
    return rs * 0x2545F4914F6CDD1DULL;
}
static F rF() { return (F)rn() << 64 | rn(); }
int main(int c, char **v) {
    int m = atoi(v[1]), nr = atoi(v[4]), nv = atoi(v[5]), kl = 0, r = 0;
    long k = atol(v[2]), er = atol(v[3]), inj = c > 6 ? atol(v[6]) : er, M = 1L << m, o = M, need = k + 2 * er;
    while (1L << kl < k) kl++;
    while (1L << r < 2 * er) r++;
    {
        F A[128], P[128];
        int pv[128];
        R(i, 128) P[i] = (F)1 << i, A[i] = fm(P[i], P[i]) ^ P[i], pv[i] = -1;
        int n = 0;
        R(b, 128) {
            int j = n;
            while (j < 128 && !(A[j] >> b & 1)) j++;
            if (j == 128) continue;
            F s = A[j];
            A[j] = A[n];
            A[n] = s;
            s = P[j];
            P[j] = P[n];
            P[n] = s;
            R(i, 128) if (i != n && A[i] >> b & 1) A[i] ^= A[n], P[i] ^= P[n];
            pv[b] = n++;
        }
        CB[0] = 1;
        for (int i = 1; i < 32; i++) {
            F y = CB[i - 1], z = 0;
            R(b, 128) if (pv[b] >= 0 && y >> b & 1) z ^= P[pv[b]], y ^= A[pv[b]];
            if (y) return 9;
            CB[i] = z;
        }
    }
    OM = malloc(32 * M);
    OM[0] = 0;
    R(i, 2 * M) if (i) OM[i] = OM[i & i - 1] ^ CB[__builtin_ctzl(i)];
    F *W[4], *Y[4];
    u8 *in = calloc(1, M), *bad = calloc(1, M);
    R(j, nr) {
        W[j] = malloc(16 * k);
        Y[j] = calloc(16, M);
        R(i, k) Y[j][i] = W[j][i] = rF();
        fft(Y[j], m, o);
    }
    {
        long lf = M, w = need, e = inj;
        R(i, M) {
            if (rn() % lf < w) {
                in[i] = 1;
                if (rn() % w < e) bad[i] = 1, e--, Y[rn() % nr][i] ^= rF() | 1;
                w--;
            } else
                R(j, nr) Y[j][i] = rF();
            lf--;
        }
    }
    FF = KF = KK = 0;
    F *zc = malloc(16 * (M + 1)), *zt = malloc(64 * (M + 64)), *zv = malloc(16 * M + 64), *zo = malloc(16 * M),
      *S = calloc(16, 1L << r), *La = calloc(16, 2 * er + 2), *B = calloc(16, 2 * er + 2), *Tm = malloc(32 * er + 32),
      rho[4], *u = zo;
    C = &FF;
    zp(in, o, m, zv, zt);
    fft(zv, m, o);
    C = &KF;
    R(j, nr) rho[j] = rF();
    R(i, M) {
        F s = 0;
        if (in[i]) {
            R(j, nr) s ^= fm(rho[j], Y[j][i]);
            s = fm(s, zv[i]);
        }
        u[i] = s;
    }
    long rowKK = need;
    KF += need;
    if (nv) {
        F *s = calloc(16, 2 * er);
        R(i, M) if (in[i]) {
            F x = u[i];
            R(j, 2 * er) s[j] ^= x, x = fm(x, OM[o + i]);
        }
        memcpy(zc, s, 32 * er);
    }
    for (long b = 0; b < M; b += 1L << r) {
        tft(u + b, r, o + b);
        R(i, 1L << r) S[i] ^= u[b + i];
    }
    tnv(S, r);
    if (nv) printf("syndromes equal the naive sums: %d\n", !memcmp(zc, S, 32 * er));
    La[0] = B[0] = 1;
    long L = 0, sh = 1, lb = 0, ne = 0, wr = 0;
    F bb = 1;
    R(i, 2 * er) {
        F dl = 0;
        R(j, L + 1) dl ^= fm(La[j], S[i - j]);
        KK += L;
        if (!dl) {
            sh++;
            continue;
        }
        F cf = fm(dl, inv(bb));
        int gr = 2 * L <= i;
        if (gr) memcpy(Tm, La, 16 * L + 16);
        R(j, lb + 1) La[j + sh] ^= fm(cf, B[j]);
        KK += lb + 256;
        if (gr) {
            memcpy(B, Tm, 16 * L + 16);
            lb = L;
            L = i + 1 - L;
            bb = dl;
            sh = 1;
        } else
            sh++;
    }
    if (L > er) return puts("refused"), 1;
    memset(S, 0, 16L << r);
    R(j, L + 1) S[L - j] = La[j];
    nov(S, r);
    for (long b = 0; b < M; b += 1L << r) {
        memcpy(u, S, 16L << r);
        fft(u, r, o + b);
        R(i, 1L << r) if (in[b + i] && !u[i]) in[b + i] = 0, ne++, wr += !bad[b + i];
    }
    printf("locator %ld roots %ld wrong %ld; locating FF 2^%.2f KF 2^%.2f KK 2^%.2f word xors 2^%.2f; naive 2^%.2f\n",
           L, ne, wr, log2(FF), log2(KF), log2(KK), log2(XR), log2(3. * need * er));
    if (ne != L) return puts("refused"), 1;
    C = &FF;
    long dz = zp(in, o, m, zc, zt);
    memcpy(zv, zc, 16 * M);
    fft(zv, m, o);
    memcpy(zo, zc, 16 * M);
    cut(zo, m, kl, o ^ M);
    {
        F w = 1;
        R(i, 1L << kl) zt[i] = w, w = fm(w, zo[i]);
        w = inv(w);
        for (long i = 1L << kl; i--;) {
            F s = zo[i];
            zo[i] = fm(w, zt[i]);
            w = fm(w, s);
        }
        FF += 3L << kl;
    }
    C = &KF;
    long k0 = KF, ok = 0;
    R(j, nr) {
        F *e = Y[j];
        R(i, M) e[i] = in[i] ? fm(zv[i], e[i]) : 0;
        ifft(e, m, o);
        for (long i = k + dz; i < M; i++)
            if (e[i]) return puts("refused"), 1;
        cut(e, m, kl, o ^ M);
        R(i, 1L << kl) e[i] = fm(e[i], zo[i]);
        ifft(e, kl, o ^ M);
        KF += need + (1L << kl);
        ok += !memcmp(e, W[j], 16 * k);
    }
    printf("rows back %ld of %d; FF 2^%.2f, KF fixed 2^%.2f, KF a row 2^%.2f, KK fixed 2^%.2f, KK a row 2^%.2f\n", ok,
           nr, log2(FF), log2(k0), log2((KF - k0) / nr), log2(KK), log2(rowKK));
}
