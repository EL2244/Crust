// gcc -O3 -march=native -fopenmp digest.c -lm -o digest && ./digest 1 2    (arguments: parameter sets, from 1 to 4)
// Builds the digest of Sections C and E for a full table, checks its three norms at every row, and runs the server's
// test on the messages of members and non-members. The columns are not kept: a first pass finds the values of the lower
// nodes, and a second one repeats each lower node under the finished top node. Checks go to stdout, times to stderr.
#include "encode.h"
#include <omp.h>
#define WALLETS 8        // the first four hold members
#define OFF (1ULL << 40) // added to short entries, to make them positive
#define ROW(A, a) ((A) + (size_t)(a) * NU)
static int n, D2, kw, per; // D2 = 2d children per node
static u64 g;
static u32 salt[8];
enum { POLY, LEAF, INTERP, HORNER, COLUMNS, NORMS, TEST, STAGES };
static double spent[STAGES];
IN V wide(V lo, V hi) { return rq(mul(fold(hi), B(2 * QC), B(sh(2 * QC))) + rq(fold(lo))); } // hi 2^52 + lo
IN V mulv(V a, V b) { return wide(LO(Z, a, b), HI(Z, a, b)); }
IN V subq(V a, V b) {
    V t = a - b;
    return MIN(t, t + B(Q));
}
IN V center(V a) { return _mm512_mask_sub_epi64(a, _mm512_cmpgt_epu64_mask(a, B(Q / 2)), a, B(Q)); }
IN V uplift(V a) { return MIN(a, a + B(Q)); }

// ---- BLAKE3's compression on 16 inputs. Member i is the 32-byte value that starts with i + 1 and repeats it under a
// mixer.
typedef u32 W16 __attribute__((vector_size(64)));
static void compress(const W16 *cv, const W16 *block, u32 len, u32 flags, W16 *out) {
    static const u32 IV[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
    static const uint8_t P[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
    W16 m[16], v[16], t[16], zero = {0};
    for (int i = 0; i < 16; i++) m[i] = block[i];
    for (int i = 0; i < 8; i++) v[i] = cv[i];
    for (int i = 0; i < 4; i++) v[8 + i] = zero + IV[i];
    v[12] = v[13] = zero;
    v[14] = zero + len;
    v[15] = zero + flags;
#define ROR(x, k) (((x) >> k) | ((x) << (32 - k)))
#define MIX(a, b, c, e, x, y)    \
    v[a] += v[b] + x;            \
    v[e] = ROR(v[e] ^ v[a], 16); \
    v[c] += v[e];                \
    v[b] = ROR(v[b] ^ v[c], 12); \
    v[a] += v[b] + y;            \
    v[e] = ROR(v[e] ^ v[a], 8);  \
    v[c] += v[e];                \
    v[b] = ROR(v[b] ^ v[c], 7);
#pragma GCC unroll 7
    for (int r = 0; r < 7; r++) {
        MIX(0, 4, 8, 12, m[0], m[1])
        MIX(1, 5, 9, 13, m[2], m[3])
        MIX(2, 6, 10, 14, m[4], m[5])
        MIX(3, 7, 11, 15, m[6], m[7])
        MIX(0, 5, 10, 15, m[8], m[9])
        MIX(1, 6, 11, 12, m[10], m[11])
        MIX(2, 7, 8, 13, m[12], m[13]) MIX(3, 4, 9, 14, m[14], m[15]) for (int i = 0; i < 16; i++) t[i] = m[P[i]];
        for (int i = 0; i < 16; i++) m[i] = t[i];
    }
    for (int i = 0; i < 8; i++) {
        W16 a = v[i] ^ v[i + 8], b = v[i + 8] ^ cv[i];
        out[i + 8] = b;
        out[i] = a;
    }
}
static void values16(u32 first, W16 *m) {
    W16 i = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16};
    m[0] = i + first;
    for (int j = 1; j < 8; j++) m[j] = (m[j - 1] ^ m[j - 1] >> 15) * 0x9E3779B1u + j;
}
// H(salt, v) for the values first, ..., first + 15: BLAKE3 keyed with the salt; 32 bits give the row and 128 bits each
// entry of the tag
static void hash16(u32 first, u32 *row, u64 (*tags)[U], size_t rows) {
    W16 cv[8], m[16] = {0}, out[16], zero = {0};
    for (int i = 0; i < 8; i++) cv[i] = zero + salt[i];
    values16(first, m);
    compress(cv, m, 32, 27, out);
    for (int l = 0; l < 16; l++) {
        row[l] = out[0][l] & (rows - 1);
        for (int i = 0; i < U; i++)
            tags[l][i] = red((u128)((u64)out[4 * i + 1][l] << 32 | out[4 * i + 2][l]) << 64 |
                             (u64)out[4 * i + 3][l] << 32 | out[4 * i + 4][l]);
    }
}
// H'(S, i): sixteen chains over the members, two to a block, then one chain over their ends
static void make_salt(size_t members, u32 i) {
    W16 cv[8], m[16], out[16], zero = {0};
    for (int j = 0; j < 8; j++) cv[j] = zero + i;
    for (size_t a = 0; a < members; a += 32) {
        values16(a, m);
        values16(a + 16, m + 8);
        compress(cv, m, 64, 16, out);
        memcpy(cv, out, sizeof cv);
    }
    memcpy(out, cv, sizeof cv);
    for (int j = 0; j < 8; j++) cv[j] = zero + i;
    for (int l = 0; l < 16; l += 2) {
        W16 next[16];
        for (int j = 0; j < 16; j++) m[j] = zero + out[j % 8][l + j / 8];
        compress(cv, m, 64, 16, next);
        memcpy(cv, next, sizeof cv);
    }
    for (int j = 0; j < 8; j++) salt[j] = cv[j][0];
}
static u64 (*tags)[U];
static u32 *count;
static int make_table(size_t members, size_t rows) { // 0 if a row overflows or repeats a first entry
    int C = s->C, ok = 1;
    memset(count, 0, rows * 4);
#pragma omp parallel for
    for (size_t a = 0; a < members; a += 16) {
        u32 row[16];
        u64 t[16][U];
        hash16(a, row, t, rows);
        for (int l = 0; l < 16; l++) {
            u32 at = __atomic_fetch_add(count + row[l], 1, __ATOMIC_RELAXED);
            if (at < C - 1)
                memcpy(tags[(size_t)row[l] * C + at], t[l], 8 * U);
            else
                ok = 0;
        }
    }
#pragma omp parallel for
    for (size_t j = 0; j < rows; j++)
        if (ok)
            for (u32 a = 0; a < count[j]; a++)
                for (u32 b = 0; b < a; b++)
                    if (tags[j * C + a][0] == tags[j * C + b][0]) ok = 0;
    return ok;
}

// ---- the linear forms of a row, as digits: W[i][2 iota + l] for the powers, without the entries 1 on t_2, ..., t_u
static void row_forms(size_t j, int32_t *W) {
    int C = s->C, m = count[j], blocks = (m + 7) / 8;
    _Alignas(64) u64 z1[144] = {0}, root[128] = {0}, w[U][128] = {{0}}, co[U][128] = {{0}}, *zc = z1 + 8;
    V quo[16][128];
    zc[0] = 1;
    for (int a = 0; a < m; a++) { // Z = prod (t - tau), from the top coefficient down
        u64 t = root[a] = tags[j * C + a][0];
        V tv = B(t), ts = B(sh(t));
        for (int k = (a + 1) / 8 * 8; k >= 0; k -= 8)
            *(V *)(zc + k) = subq(_mm512_loadu_si512(zc + k - 1), mul(*(V *)(zc + k), tv, ts));
    }
    for (int b = 0; b < blocks; b++) { // Z / (t - tau) for eight roots at once, and its value Z'(tau)
        V t = ((V *)root)[b], q = B(1), e = q;
        quo[b][m - 1] = q;
        for (int k = m - 1; k >= 1; k--) {
            quo[b][k - 1] = q = rq(mulv(q, t) + B(zc[k]));
            e = rq(mulv(e, t) + q);
        }
        ((V *)w[0])[b] = e;
    }
    u64 run[129] = {1};
    for (int a = 0; a < m; a++) run[a + 1] = mm(run[a], w[0][a]);
    u64 inv = pw(run[m], Q - 2);
    for (int a = m - 1; a >= 0; a--) {
        u64 i = mm(inv, run[a]);
        inv = mm(inv, w[0][a]);
        for (int u = 1; u < U; u++) w[u][a] = mm(i, tags[j * C + a][u]);
    }
    for (int k = 0; k < m; k++)
        for (int u = 1; u < U; u++) {
            V lo = Z, hi = Z;
            for (int b = 0; b < blocks; b++) {
                lo = LO(lo, quo[b][k], ((V *)w[u])[b]);
                hi = HI(hi, quo[b][k], ((V *)w[u])[b]);
            }
            u64 v = red(_mm512_reduce_add_epi64(wide(lo, hi)));
            co[u][k] = v ? Q - v : 0; // alpha_i = t_(i+1) - I_i(t_1)
        }
    memcpy(co[0], zc, (m + 1) * 8);
    for (int u = 0; u < U; u++)
        for (int k = 0; k < C; k++) {
            i64 v = co[u][k] > Q / 2 ? co[u][k] - Q : co[u][k], hi = llround((double)v / g), lo = v - hi * (i64)g;
            if (2 * lo > (i64)g) lo -= g, hi++;
            if (2 * lo < -(i64)g) lo += g, hi--;
            W[(u * C + k) * 2] = lo;
            W[(u * C + k) * 2 + 1] = hi;
        }
}
// y(j) in transform form
static void leaf_value(const int32_t *W, u64 *y, u64 *poly) {
    int C = s->C;
    memset(poly, 0, s->np * d * 8);
    for (int u = 0; u < U; u++)
        for (int p = 0; p <= 2 * C; p++) {
            int at = p < 2 * C ? p : 2 * (C + u - 1), e = u + kw * (at % per);
            i64 v = p < 2 * C ? W[u * 2 * C + p] : u > 0;
            if (v) poly[at / per * d + (d - e) % d] = e ? (v > 0 ? Q - v : -v) : (v > 0 ? v : Q + v);
        }
    for (int a = 0; a < s->np; a++) ntt(poly + a * d);
    for (int j = 0; j < NU; j += 8) {
        V lo = Z, hi = Z;
        for (int a = 0; a < s->np; a++) {
            V p = *(V *)(poly + a * d + j % d), r = *(V *)(ROW(M, s->L * n + a) + j);
            lo = LO(lo, p, r);
            hi = HI(hi, p, r);
        }
        *(V *)(y + j) = wide(lo, hi);
    }
}

// ---- a node. Entry k of a transform is the value at psi^ex[k], so a sum over a of X^(ia) y_a is a transform of length
// 2d along a, read at ex[k] * i.
static u64 ex[1024], pp[2048], ps[2048], tw2[2][2048], ts2[2][2048];
static int rev[2048];
static void node_tables(void) {
    _Alignas(64) u64 a[1024] = {0, 1};
    u64 psi0 = zt[0][d / 2];
    ntt(a);
    pp[0] = 1;
    for (int i = 1; i < D2; i++) pp[i] = mm(pp[i - 1], psi0);
    for (int i = 0; i < D2; i++) {
        ps[i] = sh(pp[i]);
        rev[i] = 0;
        for (int b = 1; b < D2; b *= 2)
            if (i & b) rev[i] |= D2 / 2 / b;
    }
    for (int k = 0; k < d; k++)
        for (int e = 0; e < D2; e++)
            if (pp[e] == a[k]) ex[k] = e;
    for (int h = 1; h < D2; h *= 2)
        for (int j = 0; j < h; j++)
            for (int t = 0; t < 2; t++) {
                int e = j * (d / h);
                tw2[t][h + j] = pp[t ? (D2 - e) % D2 : e];
                ts2[t][h + j] = sh(tw2[t][h + j]);
            }
}
// out[i] = scale * sum_a X^(+-ia) in[a + from], with in[2d] = 0; in and out may be the same array
static void across(const u64 *in, int from, u64 *out, int inverse, u64 scale, V *buf) {
    for (int k = 0; k < NU; k += 8) {
        for (int a = 0; a < D2; a++) buf[rev[a]] = a + from < D2 ? *(V *)(ROW(in, a + from) + k) : Z;
        for (int h = 1; h < D2; h *= 2)
            for (int i = 0; i < D2; i += 2 * h)
                for (int j = 0; j < h; j++)
                    CT(buf[i + j], buf[i + j + h], B(tw2[inverse][h + j]), B(ts2[inverse][h + j]));
        V e = *(V *)(ex + k % d) << 3, at = _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0), w = B(scale), ws = B(sh(scale));
        for (int i = 0; i < D2; i++, at = (at + e) & B(8 * D2 - 1))
            *(V *)(ROW(out, i) + k) = mul(_mm512_i64gather_epi64(at, buf, 8), w, ws);
    }
}
IN V matvec(int level, int i, int j, const u64 *v, V start) { // entry (i, j) of start + B_level v
    V lo = start, hi = Z;
    for (int a = 0; a < n; a++) {
        V p = *(V *)(v + a * d + j), r = *(V *)(ROW(M, level * n + a) + i * d + j);
        lo = LO(lo, p, r);
        hi = HI(hi, p, r);
    }
    return wide(lo, hi);
}
// the high part h of Split: a lift of w with mean 0, then rounding to a multiple of b at random
IN V split(V w, V r1, V r2) {
    V b = B(bq), shift = B((Q / bq + 1) * bq);
    w = _mm512_mask_sub_epi64(w, _mm512_cmplt_epu64_mask(HI(Z, r1, B(Q)), w), w, B(Q)) + shift;
    V h = _mm512_cvttpd_epu64(_mm512_cvtepu64_pd(w) * _mm512_set1_pd(1. / bq)), l = w - _mm512_mullo_epi64(h, b);
    __mmask8 low = _mm512_movepi64_mask(l), high = _mm512_cmpge_epi64_mask(l, b);
    h = _mm512_mask_add_epi64(_mm512_mask_sub_epi64(h, low, h, B(1)), high, h, B(1));
    l = _mm512_mask_sub_epi64(_mm512_mask_add_epi64(l, low, l, b), high, l, b);
    return _mm512_mask_add_epi64(h, _mm512_cmplt_epu64_mask(HI(Z, r2, b), l), h, B(1)) - B(Q / bq + 1);
}
typedef struct {
    u64 *Y, *F, *poly, *w, *rnd, *v, *lam;
    V *buf;
    int32_t *W;
    double t[STAGES];
} Work;
// Steps 1 and 2 on the children's values Y. The node's value is left in w (transform form), and the digits h_i in F[i].
static void node_value(Work *k, int level, u64 id) {
    double t0 = now();
    across(k->Y, 0, k->F, 1, pw(D2, Q - 2), k->buf);
    double t1 = now();
    V w = B(ni), ws = B(sh(ni));
    memcpy(k->w, ROW(k->F, D2 - 1), NU * 8);
    for (int i = D2 - 1; i >= 1; i--) {
        u64 *h = ROW(k->F, i), *f0 = ROW(k->F, i - 1);
        xof(k->rnd, 2 * NU, id, (size_t)i * 2 * NU);
        for (int a = 0; a < n; a++) intt(k->w + a * d);
        for (int j = 0; j < NU; j += 8)
            *(V *)(h + j) = uplift(split(mul(*(V *)(k->w + j), w, ws), *(V *)(k->rnd + j), *(V *)(k->rnd + NU + j)));
        for (int a = 0; a < n; a++) ntt(h + a * d);
        for (int a = 0; a < n; a++)
            for (int j = 0; j < d; j += 8) *(V *)(k->w + a * d + j) = matvec(level, a, j, h, *(V *)(f0 + a * d + j));
    }
    k->t[INTERP] += t1 - t0;
    k->t[HORNER] += now() - t1;
}
// Step 3 for child a, once F holds the transforms of all v(a): v(a) and lambda'(a) as integers. We solve Lemma 5's
// identity for lambda'(a), so the norm check on it also tests the identity.
static void child_columns(Work *k, int level, int a, i64 *v, i64 *lam) {
    u64 *vh = ROW(k->F, a), *y = ROW(k->Y, a);
    V w = B(ni), ws = B(sh(ni));
    for (int i = 0; i < n; i++)
        for (int j = 0; j < d; j += 8) {
            V e = _mm512_mul_epu32(*(V *)(ex + j), B(a)) & B(D2 - 1),
              mono = mul(B(bq), _mm512_i64gather_epi64(e, pp, 8), _mm512_i64gather_epi64(e, ps, 8));
            int at = i * d + j;
            *(V *)(lam + at) =
                subq(subq(matvec(level, i, j, vh, *(V *)(y + at)), *(V *)(k->w + at)), mulv(mono, *(V *)(vh + at)));
        }
    memcpy(v, vh, NU * 8);
    for (int i = 0; i < n; i++) {
        intt((u64 *)v + i * d);
        intt((u64 *)lam + i * d);
    }
    for (int j = 0; j < NU; j += 8) {
        *(V *)(v + j) = center(mul(*(V *)(v + j), w, ws));
        *(V *)(lam + j) = center(mul(*(V *)(lam + j), w, ws));
    }
}
// a[t] += <X^t w, w> for t < k, in double precision (relative error below 2^-40)
static void correlate(const i64 *w, double *a) {
    _Alignas(64) double e[1024 + 16];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < d; j += 8) _mm512_store_pd(e + 16 + j, _mm512_cvtepi64_pd(*(V *)(w + i * d + j)));
        for (int j = 0; j < 16; j++) e[j] = -e[d + j];
        for (int t = 0; t < s->k; t++) {
            __m512d u = _mm512_setzero_pd(), v = u;
            for (int j = 16; j < d + 16; j += 16) {
                u = _mm512_fmadd_pd(_mm512_load_pd(e + j), _mm512_loadu_pd(e + j - t), u);
                v = _mm512_fmadd_pd(_mm512_load_pd(e + j + 8), _mm512_loadu_pd(e + j + 8 - t), v);
            }
            a[t] += _mm512_reduce_add_pd(u + v);
        }
    }
}

// ---- the wallets' messages as the server reads them
static struct {
    u64 c[2][NU + 16 * 12], off[2][16], K[16][272], Koff[16], D[16], row;
} wal[WALLETS];
static void read_message(int w) {
    int k = s->k, C = s->C;
    long at = 0;
    for (int l = 0; l < s->L; l++)
        for (int i = 0; i < n; i++) {
            u64 e[1024], *r = wal[w].c[l] + i * (d + 16); // r[k - 1 - t + j] multiplies v_j in coefficient t
            for (int j = 0; j < d; j++, at += 51 - s->lc) e[j] = (get(at, 51 - s->lc) << s->lc | 1 << (s->lc - 1)) % Q;
            for (int m = 0; m < d + k - 1; m++) {
                int t = k - 1 - m;
                r[m] = t >= 0 ? e[t] : (Q - e[t + d]) % Q;
            }
            for (int t = 0; t < k; t++) {
                u128 sum = i ? wal[w].off[l][t] : 0;
                for (int j = 0; j < d; j++) sum += (u128)r[k - 1 - t + j] * OFF;
                wal[w].off[l][t] = red(sum);
            }
        }
    for (int p = 0; p < s->nw; p++)
        for (int t = 0; t < kw; t++, at += 51 - s->lk)
            wal[w].K[t][p] = (get(at, 51 - s->lk) << s->lk | 1 << (s->lk - 1)) % Q;
    for (int t = 0; t < kw; t++) {
        u128 sum = 0;
        for (int p = 0; p < 2 * C; p++) sum += (u128)wal[w].K[t][p] * OFF;
        wal[w].Koff[t] = red(sum);
    }
    for (int t = 0; t < k; t++, at += 51) {
        wal[w].D[t] = get(at, 51);
        for (int u = 1; u < U; u++) wal[w].D[t] = (wal[w].D[t] + Q - wal[w].K[t + u][2 * (C + u - 1)]) % Q;
    }
}
static u64 times_column(int w, int level, int t, const i64 *v) { // coefficient t of c_level v
    V lo = Z, hi = Z;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < d; j += 8) {
            V a = *(V *)(v + i * d + j) + B(OFF),
              b = _mm512_loadu_si512(wal[w].c[level] + i * (d + 16) + s->k - 1 - t + j);
            lo = LO(lo, a, b);
            hi = HI(hi, a, b);
        }
    return (red(_mm512_reduce_add_epi64(wide(lo, hi))) + Q - wal[w].off[level][t]) % Q;
}
static u64 times_forms(int w, int t, const int32_t *W) {
    V lo = Z, hi = Z;
    u64 off = 0;
    int C2 = 2 * s->C;
    for (int u = 0; u < U; u++) {
        for (int p = 0; p < C2; p += 8) {
            V a = _mm512_cvtepi32_epi64(_mm256_loadu_si256((void *)(W + u * C2 + p))) + B(OFF),
              b = _mm512_loadu_si512(wal[w].K[t + u] + p);
            lo = LO(lo, a, b);
            hi = HI(hi, a, b);
        }
        off += wal[w].Koff[t + u];
    }
    return (red(_mm512_reduce_add_epi64(wide(lo, hi))) + U * Q - off) % Q;
}

static double worst[3], widest, member_residue;
static long rejected[WALLETS], rejected_at_own[WALLETS];
// the three norms at row j and the test of all wallets; upper[w][t] is the part of the residue that the upper level
// gives
static void at_row(Work *k, size_t j, const i64 *v, const i64 *lam, const double *a_up, u64 (*upper)[16],
                   const int32_t *W) {
    double t0 = now(), av[16] = {0}, al[16] = {0}, top = 0, big = 0;
    correlate(v, av);
    correlate(lam, al);
    for (int t = 0; t < s->k; t++) av[t] += a_up[t];
    for (int i = 0; i < s->k; i++) { // Lemma 6(b)
        double sum = av[0] + al[0];
        for (int t = 1; t <= i; t++) sum += fabs(av[t] + al[t]);
        for (int t = 1; t < s->k - i; t++) sum += fabs(av[t] + al[t]);
        top = fmax(top, sum);
    }
    V most = Z;
    for (int i = 0; i < NU; i += 8) most = _mm512_max_epi64(most, _mm512_abs_epi64(*(V *)(v + i)));
    big = _mm512_reduce_max_epi64(most);
    double t1 = now(), r[3] = {sqrt(av[0]) / s->Bv, sqrt(al[0]) / s->Bl, sqrt(top) / s->Bm};
    if (r[0] > worst[0] || r[1] > worst[1] || r[2] > worst[2] || big > widest) {
#pragma omp critical
        {
            for (int i = 0; i < 3; i++) worst[i] = fmax(worst[i], r[i]);
            widest = fmax(widest, big);
        }
    }
    for (int w = 0; w < WALLETS; w++) {
        int t;
        double most = 0;
        for (t = 0; t < s->k; t++) {
            u64 e = (upper[w][t] + 2 * Q - times_column(w, s->L - 1, t, v) - times_forms(w, t, W)) % Q;
            if (e > Q / 2) e = Q - e;
            if (e > s->beta) break;
            most = fmax(most, e / s->beta);
        }
        if (t == s->k) {
#pragma omp critical
            {
                rejected[w]++;
                if (j == wal[w].row) {
                    rejected_at_own[w]++;
                    member_residue = fmax(member_residue, most);
                }
            }
        }
    }
    k->t[NORMS] += t1 - t0;
    k->t[TEST] += now() - t1;
}
static void leaves(Work *k, size_t first) {
    double t0 = now();
    for (int a = 0; a < D2; a++) row_forms(first + a, k->W + (size_t)a * U * 2 * s->C);
    double t1 = now();
    for (int a = 0; a < D2; a++) leaf_value(k->W + (size_t)a * U * 2 * s->C, ROW(k->Y, a), k->poly);
    k->t[POLY] += t1 - t0;
    k->t[LEAF] += now() - t1;
}
static Work work(void) {
    return (Work){al(2048L * NU * 8), al(2048L * NU * 8), al(16 * 1024 * 8),
                  al(NU * 8),         al(2 * NU * 8),     al(NU * 8),
                  al(NU * 8),         al(2048 * 64),      al(2048L * U * 256 * 4)};
}
static void release(Work *k) {
    free(k->Y);
    free(k->F);
    free(k->poly);
    free(k->w);
    free(k->rnd);
    free(k->v);
    free(k->lam);
    free(k->buf);
    free(k->W);
}

int main(int argc, char **argv) {
    int bad = argc < 2;
    for (int arg = 1; arg < argc; arg++) bad |= atoi(argv[arg]) < 1 || atoi(argv[arg]) > 4;
    if (bad) return puts("usage: digest SET..  (parameter sets 1 to 4)"), 2;
    for (int arg = 1; arg < argc; arg++) {
        int y = atoi(argv[arg]) - 1;
        setup(y);
        n = s->n;
        D2 = 2 * d;
        kw = s->kw;
        per = d / kw;
        g = ceil(sqrt(Q));
        node_tables();
        size_t rows = s->L == 1 ? D2 : (size_t)D2 * D2, members = rows * s->load;
        tags = malloc(rows * s->C * U * 8);
        count = malloc(rows * 4);
        int salts = 0;
        double t_salt, t_table;
        for (int ok = 0; !ok;) {
            double a = now();
            make_salt(members, ++salts);
            t_salt = now() - a;
            a = now();
            ok = make_table(members, rows);
            t_table = (now() - a) * omp_get_max_threads();
        }
        u32 fullest = 0;
        for (size_t j = 0; j < rows; j++)
            if (count[j] > fullest) fullest = count[j];

        Work top = work();
        i64 *l0 = al(NU * 8), *v1 = al((size_t)D2 * NU * 8), *lam1 = al((size_t)D2 * NU * 8);
        if (s->L == 1)
            leaves(&top, 0);
        else {
#pragma omp parallel
            {
                Work k = work();
#pragma omp for schedule(dynamic)
                for (int a = 0; a < D2; a++) {
                    leaves(&k, (size_t)a * D2);
                    node_value(&k, 1, 1000 + a);
                    memcpy(ROW(top.Y, a), k.w, NU * 8);
                }
                release(&k);
            }
        }
        node_value(&top, 0, 999);
        double t0 = now();
        across(top.F, 1, top.F, 0, 1, top.buf);
        memcpy(o, top.w, NU * 8);
        xof(top.rnd, NU, 998, 0);
        for (int a = 0; a < n; a++) intt(o + a * d);
        for (int j = 0; j < NU; j++) { // the root: Rd with b_0
            u64 w = mm(o[j], ni), low = w & ((1ULL << s->l0) - 1);
            h0[j] = (w >> s->l0) + ((top.rnd[j] & ((1ULL << s->l0) - 1)) < low);
            l0[j] = w - ((u64)h0[j] << s->l0);
        }
        for (int a = 0; a < D2; a++) {
            child_columns(&top, 0, a, ROW(v1, a), ROW(lam1, a));
            for (int j = 0; j < NU; j++) ROW(lam1, a)[j] += l0[j];
        }
        top.t[COLUMNS] += now() - t0;

        long bytes = 0;
        for (int w = 0; w < WALLETS; w++) {
            u32 row[16];
            u64 t[16][U];
            hash16(w < WALLETS / 2 ? rn() % (members - 16) : members + 16 * w, row, t, rows);
            wal[w].row = row[0];
            memcpy(tag, t[0], 8 * U);
            z[0] = s->L == 1 ? row[0] : row[0] / D2;
            z[1] = row[0] % D2;
            if ((bytes = enc(2 * w + 2, 0)) < 0) return puts("the wallet refused"), 1;
            read_message(w);
        }
        memset(worst, 0, sizeof worst);
        memset(rejected, 0, sizeof rejected);
        memset(rejected_at_own, 0, sizeof rejected);
        memset(spent, 0, sizeof spent);
        widest = member_residue = 0;
        if (s->L == 1) {
            double none[16] = {0};
            u64 upper[WALLETS][16];
            for (int w = 0; w < WALLETS; w++) memcpy(upper[w], wal[w].D, 128);
            for (int a = 0; a < D2; a++)
                at_row(&top, a, ROW(v1, a), ROW(lam1, a), none, upper, top.W + (size_t)a * U * 2 * s->C);
        } else {
#pragma omp parallel
            {
                Work k = work();
#pragma omp for schedule(dynamic)
                for (int a = 0; a < D2; a++) {
                    double up[16] = {0};
                    u64 upper[WALLETS][16];
                    leaves(&k, (size_t)a * D2);
                    node_value(&k, 1, 1000 + a);
                    correlate(ROW(v1, a), up);
                    for (int w = 0; w < WALLETS; w++)
                        for (int t = 0; t < s->k; t++)
                            upper[w][t] = (wal[w].D[t] + Q - times_column(w, 0, t, ROW(v1, a))) % Q;
                    double t1 = now();
                    across(k.F, 1, k.F, 0, 1, k.buf);
                    k.t[COLUMNS] += now() - t1;
                    for (int b = 0; b < D2; b++) {
                        t1 = now();
                        child_columns(&k, 1, b, (i64 *)k.v, (i64 *)k.lam);
                        for (int j = 0; j < NU; j += 8) *(V *)(k.lam + j) += *(V *)(ROW(lam1, a) + j);
                        k.t[COLUMNS] += now() - t1;
                        at_row(&k, (size_t)a * D2 + b, (i64 *)k.v, (i64 *)k.lam, up, upper,
                               k.W + (size_t)b * U * 2 * s->C);
                    }
                }
#pragma omp critical
                for (int i = 0; i < STAGES; i++) spent[i] += k.t[i];
                release(&k);
            }
        }
        for (int i = 0; i < STAGES; i++) spent[i] += top.t[i];
        printf(
            "set %d: %zu members in %zu rows, salt %d, fullest row %u; largest norms over B_v, B_lambda, B_M: %.3f, %.3f, %.3f; largest entry of a column 2^%.2f\n",
            y + 1, members, rows, salts, fullest, worst[0], worst[1], worst[2], log2(widest));
        printf("  messages of %ld bytes; rows that reject: members", bytes);
        for (int w = 0; w < WALLETS; w++) printf(w == WALLETS / 2 ? "; non-members %ld" : " %ld", rejected[w]);
        printf("; own rows among them: %ld; largest residue at a member's row over beta %.3f\n",
               rejected_at_own[0] + rejected_at_own[1] + rejected_at_own[2] + rejected_at_own[3], member_residue);
        double sum = 0;
        for (int i = 0; i < TEST; i++) sum += spent[i];
        fprintf(
            stderr,
            "set %d, microseconds a row: forms %.1f, leaf value %.1f, interpolation %.1f, Horner %.1f, columns %.1f, norms %.1f; total %.0f. Core-seconds a table: tree %.2f, salt %.2f, hashing to rows %.2f\n",
            y + 1, spent[POLY] / rows * 1e6, spent[LEAF] / rows * 1e6, spent[INTERP] / rows * 1e6,
            spent[HORNER] / rows * 1e6, spent[COLUMNS] / rows * 1e6, spent[NORMS] / rows * 1e6, sum / rows * 1e6, sum,
            t_salt, t_table);
        release(&top);
        free(l0);
        free(v1);
        free(lam1);
        free(tags);
        free(count);
    }
}
