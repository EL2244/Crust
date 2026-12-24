// commit.h: tables, the transcript, and the commitment to the matrix.
#pragma once
#include "big.h"
#include "relation.h"

#define J (K1 / D)
#define K0 (K1 * K2)
#define KK (K0 + NQ + 1)                  // k: rows have degree below it
#define E0 (NQ / K2 + 1)
#define A1 (K1 + E0)                      // coefficients of a row's short polynomials
#define HLEN (2 * K1 - 1 + E0)
#define R0 (NR - 5)
#define RP UP(NR, 64)
#define NSYM (R0 * K2 * J)
#define N ((long)N0 << TH)
#define LOGN (32 - __builtin_clz(N - 1))
#define LG (32 - __builtin_clz(KK - 1))
#define FS (1 << LG)
#define NCOEF (A1 * K2 > FS ? A1 * K2 : FS)
#define NBLK ((2 * NR + (L - 16) * ((NR + 7) / 8) + 63) / 64)
enum { ROW_R = R0, ROW_P = R0 + 1, ROW_M = R0 + 3 };
typedef struct { u8 p[NP][RP]; } __attribute__((aligned(64))) Col;   // one element of F for each row

static struct {
    u64 pack[256], dual[256], interp[K1 * NP * J * 16];   // blocks of linear maps
    K unfrob[KAPPA][128], zeta[J];
    u32 im[J * 128][K1], m[K1 + 1], mminus[K1 - D + 1], trace[16][256];
    u32 lin[LG][LG + 1], lead[LG], wbit[LG][L], tw[FS], e27[256], e8[256];
} T __attribute__((aligned(64)));

static void interp(u32 *c, int j, K y) {   // c += the polynomial with value y at zeta_j and 0 at the others
    for (int h = 0; h < 2; h++)
        for (u64 s = h ? khi(y) : klo(y); s; s &= s - 1)
            for (int a = 0; a < K1; a++) c[a] ^= T.im[128 * j + 64 * h + __builtin_ctzll(s)][a];
}
static K feval(const u32 *c, int n, int stride, K x) {
    K s = kz();
    while (n--) s = kx(kmul(s, x), femb(c[n * stride]));
    return s;
}
static K zeta_sum(const u32 *c, int n) {
    K s = kz();
    for (int j = 0; j < J; j++) s = kx(s, feval(c, n, 1, T.zeta[j]));
    return s;
}
static void divide(u32 *a, int n, const u32 *m, int d) {   // by a monic m: remainder below d, quotient from d up
    for (int i = n - 1; i >= d; i--)
        for (int j = 0; j < d; j++) a[i - d + j] ^= fmul(a[i], m[j]);
}
static u32 ktrace(K y) {   // the trace from K to F
    u32 r = 0;
    for (int q = 0; q < 16; q++) r ^= T.trace[q][((u8 *)&y)[q]];
    return r;
}
static K kbit(int k) { return k < 64 ? kmake(1ull << k, 0) : kmake(0, 1ull << (k - 64)); }
static u32 unembed(K y) {   // for tables only
    static K row[L];
    static u32 val[L], piv[L], ready;
    for (int i = ready ? L : 0; i <= L; i++) {
        K a = kcan(i < L ? femb(1u << i) : y);
        u32 v = i < L ? 1u << i : 0;
        for (int k = 0; k < i; k++)
            if (getbit((u8 *)&a, piv[k])) a = kx(a, row[k]), v ^= val[k];
        if (i == L) return ready = 1, v;
        row[i] = a, val[i] = v, piv[i] = klo(a) ? __builtin_ctzll(klo(a)) : 64 + __builtin_ctzll(khi(a));
    }
    return 0;
}
static int tables_init(void) {   // once for all indices
    static int ready;
    if (ready) return 1;
    field_init();
    K x[128], e[128] = {0}, es[128] = {0};
    for (int k = 0; k < 128; k++) x[k] = T.unfrob[0][k] = kbit(k);
    for (int o = KAPPA - 1; o > 0; o--)
        for (int k = 0; k < 128; k += 4) vst(&T.unfrob[o][k], vsq(vld(&T.unfrob[(o + 1) % KAPPA][k])));
    u64 tr[2] = {0}, g[128 * 2], gi[128 * 2];
    for (int k = 0; k < 128; k++) {
        K s = kz(), t = kz();
        for (int o = 0; o < KAPPA; o++) s = kx(s, T.unfrob[o][k]), t = o % L ? t : kx(t, T.unfrob[o][k]);
        tr[k / 64] |= klo(kcan(s)) << k % 64;
        u32 v = unembed(t);
        for (int b = 0; b < 1 << k % 8; b++) T.trace[k / 8][b | 1 << k % 8] = T.trace[k / 8][b] ^ v;
    }
    for (u64 c = 2;; c++) {   // the first normal element among the inverses of g, g + 1, g^2, ..., and the dual basis
        int t[128];
        e[0] = kinv(kint(c));
        for (int b = 1; b < KAPPA; b++) e[b] = ksq(e[b - 1]);
        for (int b = 0; b < KAPPA; b++) {
            K p = kmul(e[0], e[b]);
            t[b] = __builtin_parityll((klo(p) & tr[0]) ^ (khi(p) & tr[1]));
        }
        memset(g, 0, sizeof g);
        for (int a = 0; a < KAPPA; a++)
            for (int b = 0; b < KAPPA; b++) g[2 * a + b / 64] |= (u64)t[(b - a + KAPPA) % KAPPA] << b % 64;
        if (bit_inverse(gi, g, KAPPA, 2)) break;
    }
    for (int b = 0; b < KAPPA; b++)
        if (gi[b / 64] >> b % 64 & 1) es[0] = kx(es[0], e[b]);
    for (int b = 1; b < KAPPA; b++) es[b] = ksq(es[b - 1]);
    blocks(T.pack, 16, 16, (u8 *)e, 16), blocks(T.dual, 16, 16, (u8 *)es, 16);
    // zeta_j = g + j, and interpolation at the zeta_j
    enum { NB = K1 * L, W = UP(NB + 128, 64) / 64 };
    u64 *a = calloc(NB * W + 8, 8), *inv = calloc(NB * W + 8, 8);
    for (int j = 0; j < J; j++) {
        K p = kint(1);
        T.zeta[j] = kx(kint(2), femb(j));
        for (int i = 0; i < K1; i++, p = kmul(p, T.zeta[j]))
            for (int l = 0; l < L; l++) {
                K v = kcan(kmul(p, femb(1u << l)));
                u64 *row = a + (i * L + l) * W + j * KAPPA / 64, s = j * KAPPA % 64;
                row[0] |= klo(v) << s, row[1] |= khi(v) << s | (s ? klo(v) >> (64 - s) : 0), row[2] |= s ? khi(v) >> (64 - s) : 0;
            }
    }
    if (!bit_inverse(inv, a, NB, W)) return free(a), free(inv), 0;
    for (int j = 0; j < J; j++) {
        for (int k = 0; k < KAPPA; k++)
            for (int i = 0; i < K1; i++) T.im[128 * j + k][i] = get64((u8 *)(inv + (j * KAPPA + k) * W), i * L) & FMASK;
        for (int k = KAPPA; k < 128; k++) interp(T.im[128 * j + k], j, kcan(x[k]));
    }
    free(a), free(inv);
    for (int i = 0; i < K1; i++) blocks(T.interp + i * NP * J * 16, NP, J * 16, (u8 *)&T.im[0][i], 4 * K1);
    K mp[D + 1] = {kint(1)}, r = T.zeta[0];
    u32 m1[D + 1], q[K1 + 1];
    for (int j = 0; j < J; j++) {
        K p = kint(1);
        for (int i = 0; i < K1; i++) p = kmul(p, T.zeta[j]);
        interp(T.m, j, p);
    }
    T.m[K1] = 1;
    for (int i = 0; i < D; i++, r = kfrob(r, L))
        for (int j = i + 1; j >= 0; j--) mp[j] = kx(kmul(mp[j], r), j ? mp[j - 1] : kz());
    for (int j = 0; j <= D; j++) m1[j] = unembed(mp[j]);
    memcpy(q, T.m, sizeof q), divide(q, K1 + 1, m1, D), memcpy(T.mminus, q + D, sizeof T.mminus);
    // Subspace polynomials of the additive FFT of Lin, Chung and Han, on the span of 1, 2, 4, ...
    u32 w[LG + 1] = {1}, wv[L];
    for (int b = 0; b < L; b++) wv[b] = 1u << b;
    for (int i = 0; i < LG; i++) {
        u32 c = wv[i], ci = finv(c);
        T.lead[i] = c;
        for (int u = 0; u <= i; u++) T.lin[i][u] = fmul(w[u], ci);
        for (int b = 0; b < L; b++) T.wbit[i][b] = fmul(wv[b], ci), wv[b] = fmul(wv[b], wv[b] ^ c);
        for (int u = i + 1; u >= 0; u--) w[u] = (u ? fmul(w[u - 1], w[u - 1]) : 0) ^ (u <= i ? fmul(w[u], c) : 0);
        for (int s = 0; s < FS >> (i + 1); s++)
            for (int b = 0; s >> b; b++) T.tw[(FS >> (i + 1)) + s] ^= s >> b & 1 ? T.wbit[i][i + 1 + b] : 0;
    }
    for (int y = 0; y < 256; y++)   // values of a multilinear bit function at {0, 1, infinity}^3
        for (int p = 0; p < 27; p++) {
            int d[3] = {p % 3, p / 3 % 3, p / 9}, s = 0;
            for (int c = 0; c < 8; c++)
                s ^= (y >> c & 1) && (d[0] == 2 || d[0] == (c & 1)) && (d[1] == 2 || d[1] == (c >> 1 & 1)) && (d[2] == 2 || d[2] == c >> 2);
            T.e27[y] |= s << p, T.e8[y] |= (s && d[0] < 2 && d[1] < 2 && d[2] < 2) << p;
        }
    return ready = 1;
}

// ---- The transcript. "calls" counts compressions other than failed grinding trials, which "trials" counts.
typedef struct { Digest st, base; u32 c, bc, nonce, next, have; int fail; u32 buf[16 * 8]; u64 calls, trials, used; } Script;
static void absorb(Script *s, const void *p, size_t n) {
    for (size_t i = 0; i < n; i += 64) {
        u8 b[64] = {0};
        memcpy(b, (const u8 *)p + i, n - i < 64 ? n - i : 64);
        s->st = compress(s->st, b, s->c++, ABS), s->calls++;
    }
}
// The least passing nonce in [from, from + n), or -1. thr = 0 stands for 2^64.
static long search(Script *s, u64 thr, u32 from, u32 n) {
    V cv[8], m[16], o[8];
    if (!thr) return from;
    spread(cv, s->st);
    UNROLL for (int i = 1; i < 16; i++) m[i] = vz();
    for (u32 i = 0; i < n; i += 16) {
        m[0] = iota(from + i);
        compress16(o, 0, cv, m, _mm512_set1_epi32(s->c), vz(), CH);
        V hi = _mm512_set1_epi32(thr >> 32);
        u32 k = _mm512_cmplt_epu32_mask(o[1], hi) | (_mm512_cmpeq_epu32_mask(o[1], hi) & _mm512_cmplt_epu32_mask(o[0], _mm512_set1_epi32(thr)));
        if (k) return s->trials += i + __builtin_ctz(k), from + i + __builtin_ctz(k);
    }
    return s->trials += n, -1;
}
static void apply(Script *s, u32 nonce) {
    u32 b[16] = {nonce};
    s->base = s->st, s->bc = s->c, s->nonce = nonce, s->next = 1, s->have = s->used = 0;
    s->st = compress(s->st, b, s->c++, CH), s->calls++;
}
static void (*program)(const Script *s, void *out, size_t n);   // tests overwrite challenges through this
static void squeeze(Script *s, void *out, size_t n) {
    size_t all = n;
    for (u8 *o = out; n;) {
        if (!s->have) {
            if (s->next > 1 << 16) { s->fail = 1, memset(o, 0, n); return; }
            if (n > 96 && s->next + 15 <= 1 << 16) {
                V cv[8], m[16] = {_mm512_set1_epi32(s->nonce)}, d[16] = {0}, t[16];
                spread(cv, s->base), compress16(d, 0, cv, m, _mm512_set1_epi32(s->bc), iota(s->next), CH), tr16(t, d);
                for (int i = 0; i < 16; i++) memcpy(s->buf + 8 * i, t + i, 32);
                s->have = 512, s->next += 16;
            } else {
                u32 b[16] = {s->nonce};
                Digest d = compress(s->base, b, s->bc | (u64)s->next++ << 32, CH);
                memcpy(s->buf + 120, &d, 32), s->have = 32;
            }
        }
        size_t k = n < s->have ? n : s->have;
        memcpy(o, (u8 *)s->buf + 512 - s->have, k), o += k, n -= k, s->have -= k;
        s->calls += (s->used + k + 31) / 32 - (s->used + 31) / 32, s->used += k;
    }
    if (program) program(s, out, all);
}
static void draw_k(Script *s, K *o, int n) {
    squeeze(s, o, 16l * n);
    for (int i = 0; i < n && KAPPA < 128; i++) o[i] = _mm_and_si128(o[i], kmake(~0ull, ~0ull >> (128 - KAPPA)));
}
static void draw_big(Script *s, Big *o) {
    BigBytes b = {0};
    for (int p = 0; p < NP; p++) squeeze(s, b.p[p], PT);
    big_from_bytes(o, &b);
}

// ---- The commitment. Digests and salts are stored sixteen at a time, word by word.
static void encode(u8 *o, const Col *c) {   // o has 64 NBLK bytes, zero after the encoding, and slack
    memcpy(o, c->p[0], NR), memcpy(o + NR, c->p[1], NR);
    for (int b = 16; b < L; b++)
        for (int i = 0; i < NR; i += 64) {
            u64 k = _mm512_test_epi8_mask(vld(c->p[NP - 1] + i), _mm512_set1_epi8(1 << (b - 16)));
            memcpy(o + 2 * NR + (b - 16) * ((NR + 7) / 8) + i / 8, &k, NR - i >= 64 ? 8 : (NR - i + 7) / 8);
        }
}
typedef struct { Digest key1, key2, k; u64 t[8]; } Keys;
AI void mac256(Acc *p, const V *a, const u64 *t) {
    V t0 = vk(kmake(t[0], t[1])), t1 = vk(kmake(t[2], t[3]));
    mac(p, a[0], t0), mac(p + 1, a[0], t1), mac(p + 1, a[1], t0), mac(p + 2, a[1], t1);
}
static void leaves16(V *dg, const Keys *k, const u8 *enc, const V *salt, V pos) {
    V cv[8], a[16], m[16], c[4][4], lo[4], hi[4], r = vq(0x425);   // X^256 = X^10 + X^5 + X^2 + 1
    spread(cv, k->key1);
    for (int u = 0; u < NBLK; u++) {
        UNROLL for (int i = 0; i < 16; i++) a[i] = vld(enc + 64 * (NBLK * i + u));
        tr16(m, a), hash16(cv, cv, m, pos, u | (u == NBLK - 1) << 16, LEAF);
    }
    UNROLL for (int i = 0; i < 4; i++) tr4(c[i], salt[4 * i], salt[4 * i + 1], salt[4 * i + 2], salt[4 * i + 3]);
    UNROLL for (int g = 0; g < 4; g++) {
        Acc p[3] = {acc0(), acc0(), acc0()};
        mac256(p, (V[]){c[0][g], c[1][g]}, k->t), mac256(p, (V[]){c[2][g], c[3][g]}, k->t + 4);
#define SL(x) _mm512_bslli_epi128(x, 8)
#define SR(x) _mm512_bsrli_epi128(x, 8)
        V w0 = vx(p[0].lo, SL(p[0].mid)), w1 = vx3(vx(p[0].hi, p[1].lo), SR(p[0].mid), SL(p[1].mid));
        V w2 = vx3(vx(p[1].hi, p[2].lo), SR(p[1].mid), SL(p[2].mid)), w3 = vx(p[2].hi, SR(p[2].mid));
        V b3 = CL(w3, r, 0x01), b2 = CL(w2, r, 0x01);
        hi[g] = vx3(vx(w1, CL(w3, r, 0x00)), SL(b3), SR(b2));
        lo[g] = vx3(vx(w0, CL(w2, r, 0x00)), SL(b2), CL(SR(b3), r, 0x00));
    }
    tr4(a, lo[0], lo[1], lo[2], lo[3]), tr4(a + 4, hi[0], hi[1], hi[2], hi[3]);
    UNROLL for (int i = 0; i < 8; i++) cv[i] = vx3(cv[i], a[i], _mm512_set1_epi32(k->k.w[i]));
    hash16(dg, cv, salt, pos, 0, COS);
}
AI Digest tree_get(const V *level, u32 i) {
    Digest d;
    for (int w = 0; w < 8; w++) d.w[w] = ((const u32 *)&level[i / 16 * 8 + w])[i % 16];
    return d;
}
static V *tree_level(V *tree, int h) {
    for (int i = 0; i < h; i++) tree += UP(N >> i, 32) / 2;
    return tree;
}
static long fault_leaf = -1;   // tests flip one bit of this leaf, once
static void commit(V *tree, const Keys *k, const Col *rows, const V *salts, Col *nov, u8 *enc) {
    static _Thread_local V d[FS][NP];
    FMat tw[FS];
    memcpy(nov, rows, FS * sizeof *nov);
    for (int i = LG - 1; i >= 0; i--)   // to the basis of products of subspace polynomials
        for (int s = 0; s < FS; s += 2 << i)
            for (int e = (1 << i) - 1; e >= 0; e--) {
                Col *top = nov + s + (1 << i) + e, q = {0};
                if (s + (1 << i) + e >= KK) continue;
                paxpy(q.p[0], RP, T.lead[i], top->p[0], RP, RP / 64), *top = q;
                for (int u = 0; u < i; u++) paxpy(nov[s + (1 << u) + e].p[0], RP, T.lin[i][u], q.p[0], RP, RP / 64);
            }
    Col *cols = (Col *)(enc + UP(16 * 64 * NBLK + 64, 64));
    for (long base = 0; base < N; base += FS) {
        for (int i = 0; i < LG; i++) {
            u32 sh = 0;
            for (int b = LG; base >> b; b++) sh ^= base >> b & 1 ? T.wbit[i][b] : 0;
            for (int s = FS >> (i + 1); s < FS >> i; s++) tw[s] = fmat(T.tw[s] ^ sh);
        }
        for (int sl = 0; sl < RP; sl += 64) {
            for (int i = LG - 1; i >= 0; i--)
                for (int s = 0; s < FS >> (i + 1); s++) {
                    const FMat *m = &tw[(FS >> (i + 1)) + s];
                    for (int e = s << (i + 1); e < (s << (i + 1)) + (1 << i); e++) {
                        V a[NP], b[NP];
                        UNROLL for (int p = 0; p < NP; p++) {
                            a[p] = i == LG - 1 ? vld(nov[e].p[p] + sl) : d[e][p];
                            b[p] = i == LG - 1 ? vld(nov[e + (1 << i)].p[p] + sl) : d[e + (1 << i)][p];
                        }
                        fmac(a, m, b);
                        UNROLL for (int p = 0; p < NP; p++) {
                            if (i) d[e][p] = a[p], d[e + (1 << i)][p] = vx(a[p], b[p]);
                            else vst(cols[e].p[p] + sl, a[p]), vst(cols[e + 1].p[p] + sl, vx(a[p], b[p]));
                        }
                    }
                }
        }
        for (int x = 0; x < FS; x += 16) {
            for (int i = 0; i < 16; i++) encode(enc + 64 * NBLK * i, cols + x + i);
            leaves16(tree + (base + x) / 2, k, enc, salts + base + x, iota(base + x));
        }
    }
    explicit_bzero(d, sizeof d);
    if (fault_leaf >= 0) ((u32 *)&tree[fault_leaf / 16 * 8])[fault_leaf % 16] ^= 1, fault_leaf = -1;
    V key[8], m[16], ev = _mm512_slli_epi32(iota(0), 1), od = _mm512_add_epi32(ev, _mm512_set1_epi32(1));
    spread(key, k->key2);
    for (int h = 1; h <= TH; h++) {
        V *lo = tree_level(tree, h - 1), *up = tree_level(tree, h);
        for (long i = 0; i < N >> h; i += 16) {
            UNROLL for (int w = 0; w < 8; w++)
                m[w] = _mm512_permutex2var_epi32(lo[i + w], ev, lo[i + 8 + w]), m[8 + w] = _mm512_permutex2var_epi32(lo[i + w], od, lo[i + 8 + w]);
            hash16(up + i / 2, key, m, iota(i), h, NODE);
        }
    }
}
