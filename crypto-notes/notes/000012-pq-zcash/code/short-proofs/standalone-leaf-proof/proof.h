// proof.h: the non-interactive proof. Prover, verifier, randomness and the fault check.
#pragma once
#include <link.h>
#include <sys/random.h>
#include "front.h"

#define MAXPROOF 65536
#define SALT_AT 1024
#define TAIL_AT (SALT_AT + 64 * N)         // the layout of an attempt's random bits
#define MASK_AT (TAIL_AT + (NQ + 1) * sizeof(Col))
#define SYM_AT (MASK_AT + UP(5 * 4 * KK, 64))
enum { GR12 = 52 };
typedef struct { K c[K2 + 3]; } Res;   // an element of R = K[theta]/(theta^K2 + zeta)
typedef struct {
    Run r;
    Keys keys;
    Big xi, phi0, y0, u[KK];
    BigTable xit, pm[2], g0[2], tmp;   // multiples of xi, of the response masks' weights and of gamma on K0
    BigBytes phi[NR], span[2 * K0 + 2];
    K zeta, gr[2][K2 + 3], val[2][K2][RP];
    Res psi[NR], y;
    u32 cm[2][2], ci[2][2], q[NQ], col[NQ][NR], z[2 * (KK - 1)], h[HLEN];
    Col bt[K2][K1], rows[NCOEF], nov[FS];
    u64 wf[NCOEF][RP], wb[K1][RP];
    u8 *rand, *enc, *tape;
    V *tree;
    Digest after_k;
} Work;
typedef struct { Index x; Digest ix, tables; Work *p, *v; } Context;

// ---- Positions and paths.
static int cmp32(const void *a, const void *b) { return *(u32 *)a > *(u32 *)b ? 1 : -(*(u32 *)a < *(u32 *)b); }
static int siblings(const u32 *q) {   // digests that the paths need, the missing roots included
    u32 a[NQ], n = NQ, s = 0;
    memcpy(a, q, sizeof a);
    for (int h = 0; h < TH; h++) {
        u32 m = 0;
        for (u32 i = 0; i < n; i++) {
            if (i + 1 < n && a[i + 1] == (a[i] ^ 1)) i++; else s++;
            a[m++] = a[i] / 2;
        }
        n = m;
    }
    return s + N0 - n;
}
static int position_test(Script *s, u32 *q) {
    for (int i = 0; i < NQ && !s->fail;) {
        u32 x, dup = 0;
        squeeze(s, &x, 4), x &= (1u << LOGN) - 1;
        for (int j = 0; j < i; j++) dup |= q[j] == x;
        if (x < N && !dup) q[i++] = x;
    }
    if (s->fail) return 0;
    qsort(q, NQ, 4, cmp32);
    if (siblings(q) > SIBCAP) return 0;
    enum { W = NQ + 8 < (K1 - D) * (K2 - 3) ? NQ + 8 : (K1 - D) * (K2 - 3) };
    u32 m[NQ][W];
    for (int i = 0; i < NQ; i++)   // the monomials X^(c + K2 i) with c > 2, by increasing degree
        for (u32 e = 0, n = 0, p = 1; n < W; e++, p = fmul(p, q[i]))
            if (e % K2 > 2) m[i][n++] = p;
    for (int i = 0, c = 0; i < NQ; i++, c++) {
        int p = NQ;
        for (; c < W; c++) {
            for (p = i; p < NQ && !m[p][c];) p++;
            if (p < NQ) break;
        }
        if (p == NQ) return 0;
        for (int k = c; k < W && p != i; k++) m[i][k] ^= m[p][k];
        for (int j = i + 1; j < NQ; j++)
            for (int k = W - 1; k >= c; k--) m[j][k] = fmul(m[j][k], m[i][c]) ^ fmul(m[i][k], m[j][c]);
    }
    return 1;
}
// Walks the opened paths upward. The prover copies the siblings out of its tree, and the verifier hashes.
static void paths_walk(Work *w, Digest *d, u8 *sib, Digest *root) {
    u32 a[NQ], n = NQ;
    memcpy(a, w->q, sizeof a);
    for (int h = 0; h < TH; h++) {
        u32 m = 0;
        for (u32 i = 0; i < n; i++, m++) {
            Digest pair[2];
            if (i + 1 < n && a[i + 1] == (a[i] ^ 1)) pair[0] = d[i], pair[1] = d[i + 1], i++;
            else if (w->r.w) pair[0] = tree_get(tree_level(w->tree, h), a[i] ^ 1), memcpy(sib, pair, 32), sib += 32;
            else pair[a[i] & 1] = d[i], memcpy(&pair[~a[i] & 1], sib, 32), sib += 32;
            a[m] = a[i] / 2;
            if (!w->r.w) d[m] = compress(w->keys.key2, pair, a[m] | (u64)(h + 1) << 32, NODE), w->r.s.calls++;
        }
        n = m;
    }
    for (u32 j = 0, i = 0; j < N0; j++)
        if (i < n && a[i] == j) root[j] = d[i++];
        else if (w->r.w) root[j] = tree_get(tree_level(w->tree, TH), j), memcpy(sib, root + j, 32), sib += 32;
        else memcpy(root + j, sib, 32), sib += 32;
}

// ---- Pieces of steps 1 and 5 to 7 that both parties compute.
static void start(Work *w) {   // round 0
    Run *r = &w->r;
    r->s = (Script){.st = r->ix}, r->bad = r->nnamed = 0;
    absorb(&r->s, r->st, r->x->stlen), apply(&r->s, 0), squeeze(&r->s, &w->keys.key1, 32), squeeze(&r->s, &w->keys.key2, 32);
}
static void absorb_roots(Work *w, const Digest *root) {
    for (int j = 0; j < N0; j++) absorb(&w->r.s, root + j, 32);
    absorb(&w->r.s, w->keys.t, 64), absorb(&w->r.s, &w->keys.k, 32), w->after_k = w->r.s.st;
}
static void pin_challenge(Work *w) {
    Big p = {0}, n;
    challenge(&w->r, 1ull << GR12, 0), draw_big(&w->r.s, &w->xi), draw_big(&w->r.s, &w->phi0);
    w->r.bad |= big_in_base_field(&w->xi);
    big_table(&w->xit, &w->xi), big_table(&w->tmp, &w->phi0), LANE(&p, 0, 0) = 1;
    for (int i = 0; i < NR; i++, big_mul(&n, &p, &w->tmp), p = n) {
        big_to_bytes(&w->phi[i], &p);
        if (i >= ROW_M) big_table(&w->pm[i - ROW_M], &p);
    }
}
static void pin_sum(Big *o, const Work *w, const u32 *f) {   // <phi, f>
    V s[NW][NP];
    BigBytes b;
    UNROLL for (int j = 0; j < NW; j++) UNROLL for (int p = 0; p < NP; p++) s[j][p] = vz();
    for (int i = 0; i < NR; i++) {
        FMat m = fmat(f[i]);
        UNROLL for (int j = 0; j < NW; j++) {
            V a[NP];
            UNROLL for (int p = 0; p < NP; p++) a[p] = vld(w->phi[i].p[p] + 64 * j);
            fmac(s[j], &m, a);
        }
    }
    UNROLL for (int j = 0; j < NW; j++) UNROLL for (int p = 0; p < NP; p++) vst(b.p[p] + 64 * j, s[j][p]);
    big_from_bytes(o, &b);
}
static void claim_sum(Res *o, const Work *w, const u32 *f) {   // <psi, f>
    Acc s[(K2 + 3) / 4];
    UNROLL for (int c = 0; c < K2; c += 4) s[c / 4] = acc0();
    for (int i = 0; i <= R0; i++) {
        V a = vk(femb(f[i]));
        UNROLL for (int c = 0; c < K2; c += 4) mac(s + c / 4, a, vld(w->psi[i].c + c));
    }
    UNROLL for (int c = 0; c < K2; c += 4) vst(o->c + c, vred(s[c / 4]));
}
static void interpolate(Col *o, int stride, const K *a) {   // one c: J arrays of R0 values to K1 coefficients
    for (int sl = 0; sl < RP; sl += 64) {
        V in[16 * J], out[K1 * NP];
        for (int j = 0; j < J; j++) to_planes(in + 16 * j, a + j * R0 + sl);
        plane_map(out, K1 * NP, T.interp, in, 16 * J);
        __mmask64 k = R0 - sl >= 64 ? ~0ull : R0 > sl ? (1ull << (R0 - sl)) - 1 : 0;
        for (int i = 0; i < K1 * NP; i++) vst(o[i / NP * stride].p[i % NP] + sl, _mm512_maskz_mov_epi8(k, out[i]));
    }
}
static void evaluate(K *o, const u64 *blk, const Col *c, int stride, int n) {   // at zeta, for every row
    for (int sl = 0; sl < RP; sl += 64) {
        V in[A1 * NP + 1], out[16];
        u64 b[A1 * NP + 1];
        for (int i = 0; i < n * NP; i++) in[i] = vld(c[i / NP * stride].p[i % NP] + sl);
        in[n * NP] = vz();
        for (int p = 0; p < 16; p++) memcpy(b, blk + p * A1 * NP, 8 * A1 * NP), plane_map(out + p, 1, b, in, UP(n * NP, 2));
        from_planes(o + sl, out);
    }
}
static void fold_weights(Work *w) {   // the polynomials of the array B
    for (int c = 0; c < K2; c++) interpolate(w->bt[c], 1, w->r.b + c * J * R0);
    w->bt[0][K1 - 1].p[0][ROW_R] = w->bt[1][0].p[0][ROW_R] = w->bt[2][D].p[0][ROW_R] = 1;
}
static void fold_challenge(Work *w) {
    static _Thread_local K img[A1 * NP * 8];
    static _Thread_local u64 blk[16 * A1 * NP + 1];
    absorb_f(&w->r, w->h, HLEN), challenge(&w->r, threshold(2 * K1 - 2 + E0 + S0), 0);
    do draw_k(&w->r.s, &w->zeta, 1); while (!degree_is(w->zeta, L, D) && !w->r.s.fail);
    K p = kint(1);
    for (int a = 0; a < A1; a++, p = kmul(p, w->zeta))
        for (int l = 0; l < L; l++) img[a * NP * 8 + l] = kmul(p, femb(1u << l));
    blocks(blk, 16, A1 * NP, (u8 *)img, 16);
    for (int c = 0; c < K2; c++) {
        evaluate(w->val[0][c], blk, w->bt[c], 1, K1);
        if (w->r.w) evaluate(w->val[1][c], blk, w->rows + c, K2, A1);
        for (int i = 0; i <= R0; i++) w->psi[i].c[K2 - 1 - c] = w->val[0][c][i];
    }
}
static Res res_mul(const Res *a, const Res *b, K zeta) {
    K p[2 * K2] = {0};
    Res o = {0};
    for (int i = 0; i < K2; i++)
        for (int j = 0; j < K2; j++) p[i + j] = kx(p[i + j], kmul(a->c[i], b->c[j]));
    for (int i = 0; i < K2; i++) o.c[i] = kx(p[i], kmul(zeta, p[i + K2]));
    return o;
}
static void residue_round(Work *w) {
    Run *r = &w->r;
    Big g;
    fields_k(r, w->y.c, K2 - 1), absorb(&r->s, w->y.c, 16 * (K2 - 1)), challenge(r, 1ull << GR12, 0);
    w->y.c[K2 - 1] = feval(w->h, HLEN, 1, w->zeta);
    for (int l = 0; l < 2; l++) draw_big(&r->s, &g), big_table(&w->g0[l], &g), draw_k(&r->s, w->gr[l], K2);
    u32 det;
    do {
        squeeze(&r->s, w->cm, 16);
        for (int i = 0; i < 4; i++) w->cm[i / 2][i % 2] &= FMASK;
        det = fmul(w->cm[0][0], w->cm[1][1]) ^ fmul(w->cm[0][1], w->cm[1][0]);
    } while (!det && !r->s.fail);
    det = finv(det);
    for (int i = 0; i < 4; i++) w->ci[i / 2][i % 2] = fmul(det, i == 1 || i == 2 ? w->cm[i / 2][i % 2] : w->cm[1 - i / 2][1 - i % 2]);
}
// gamma^(l) is a dot product on K0, the trace of a dot product on R, and row l of C on the response masks.
static u32 project(const Work *w, int l, const Big *a, const Res *b, const u32 *mask) {
    return big_dot(a, &w->g0[l]) ^ ktrace(kdot(w->gr[l], b->c, K2)) ^ fmul(w->cm[l][0], mask[0]) ^ fmul(w->cm[l][1], mask[1]);
}
// Tests T(x) on the opened positions. With val, also evaluates the agreement equations there.
static int opened(Work *w, u32 (*val)[NQ]) {
    Big pre[NQ], d[NQ], inv, a, b;
    int ok = 1;
    for (int i = 0; i < NQ; i++) {   // one inversion for all the x + xi
        d[i] = w->xi;
        for (int l = 0; l < L; l++) LANE(&d[i], 0, l) ^= w->q[i] >> l & 1;
        if (i) big_table(&w->tmp, d + i), big_mul(pre + i, pre + i - 1, &w->tmp); else pre[0] = d[0];
    }
    big_inv(&inv, pre + NQ - 1);
    for (int i = NQ - 1; i >= 0; i--) {
        u32 t[2][2];
        big_table(&w->tmp, &inv), a = inv;
        if (i) big_mul(&a, pre + i - 1, &w->tmp), big_mul(&inv, d + i, &w->tmp);
        for (int j = 0; j < 2; j++) {
            big_mul(&b, &a, &w->pm[j]);
            for (int l = 0; l < 2; l++) t[l][j] = w->cm[l][j] ^ big_dot(&b, &w->g0[l]);
        }
        ok &= fmul(t[0][0], t[1][1]) != fmul(t[0][1], t[1][0]);
        if (!val) continue;
        Big s;
        Res c = {0}, e = {0};
        K x = femb(w->q[i]), p = kint(1);
        pin_sum(&s, w, w->col[i]), big_add(&s, &w->y0), big_table(&w->tmp, &a), big_mul(&b, &s, &w->tmp);
        claim_sum(&c, w, w->col[i]);
        for (int k = K2 - 1; k >= 0; k--, p = kmul(p, x)) c.c[k] = kx(c.c[k], w->y.c[k]), e.c[k] = p;
        p = kinv(kx(p, w->zeta));   // (theta + x) e = zeta + x^K2
        for (int k = 0; k < K2; k++) e.c[k] = kmul(e.c[k], p);
        c = res_mul(&c, &e, w->zeta);
        for (int l = 0; l < 2; l++) val[l][i] = project(w, l, &b, &c, w->col[i] + ROW_M);
    }
    return ok;
}
static void vanishing(u32 *zq, const u32 *q) {
    memset(zq, 0, 4 * (NQ + 1)), zq[0] = 1;
    for (int i = 0; i < NQ; i++)
        for (int j = i + 1; j >= 0; j--) zq[j] = fmul(zq[j], q[i]) ^ (j ? zq[j - 1] : 0);
}
static void pin_round(Work *w) {
    BigBytes b;
    u32 c[PT];
    big_to_bytes(&b, &w->y0);
    for (int i = 0; i < PT; i++) c[i] = pget(b.p[0], TP, i);
    fields_f(&w->r, c, PT);
    for (int i = 0; i < PT; i++) pset(b.p[0], TP, i, c[i]);
    big_from_bytes(&w->y0, &b), absorb_f(&w->r, c, PT), challenge(&w->r, threshold(NU + 1), 0);
}
#define HEAD (8 * (96 + 64 * NQ) + NQ * LOGN + NQ * NR * L)   // bits of t, k, the salts, the positions and the columns

// ---- The verifier.
static int verify(Context *cx, const u8 *st, const u8 *proof, size_t len) {
    static _Thread_local u8 pf[MAXPROOF + 64];
    Work *w = cx->v;
    Run *r = &w->r;
    if (len > MAXPROOF || 8 * len < HEAD) return 0;
    memset(pf, 0, sizeof pf), memcpy(pf, proof, len);
    r->st = st, r->w = 0, r->pf = pf, r->pos = 8 * (96 + 64 * NQ), r->end = 8 * len;
    start(w), memcpy(w->keys.t, pf, 64), memcpy(&w->keys.k, pf + 64, 32);
    for (int i = 0; i < NQ; i++)
        if ((w->q[i] = field(r, 0, LOGN)) >= N || (i && w->q[i] <= w->q[i - 1])) return 0;
    int sib = siblings(w->q);
    if (sib > SIBCAP || 8 * (len - 32 * sib) < HEAD || len < 32u * sib) return 0;
    r->end -= 256 * sib;
    Digest d[UP(NQ, 16)], root[N0];
    for (int i = 0; i < NQ; i++) fields_f(r, w->col[i], NR);
    for (int g = 0; g < NQ; g += 16) {
        u32 pos[16] = {0};
        V a[16] = {0}, salt[16], dg[8];
        memset(w->enc, 0, 16 * 64 * NBLK);
        for (int i = 0; i < 16 && g + i < NQ; i++) {
            Col c = {0};
            for (int j = 0; j < NR; j++) pset(c.p[0], RP, j, w->col[g + i][j]);
            encode(w->enc + 64 * NBLK * i, &c), a[i] = vld(pf + 96 + 64 * (g + i)), pos[i] = w->q[g + i];
        }
        tr16(salt, a), leaves16(dg, &w->keys, w->enc, salt, vld(pos));
        for (int i = 0; i < 16; i++) d[g + i] = tree_get(dg, i);
    }
    r->s.calls += NQ * (NBLK + 1);
    paths_walk(w, d, pf + r->end / 8, root), absorb_roots(w, root);
    pin_challenge(w), memset(&w->y0, 0, sizeof w->y0), pin_round(w), front(r), fold_weights(w);
    u32 h0[K1] = {0}, h2[HLEN - K1], zq[NQ + 1], quo[2][K0], val[2][NQ], q[NQ];
    fields_f(r, h2, HLEN - K1), fields_f(r, h0, K1 - D);
    interp(h0, 0, kx(r->v, zeta_sum(h0, K1 - D)));   // adds M^- h_1
    memset(w->h, 0, sizeof w->h), memcpy(w->h, h0, sizeof h0);
    for (int i = 0; i < HLEN - K1; i++)
        for (int j = 0; j <= K1; j++) w->h[i + j] ^= fmul(h2[i], T.m[j]);
    fold_challenge(w), residue_round(w);
    if (r->bad || !opened(w, val)) return 0;
    vanishing(zq, w->q), memset(w->z, 0, sizeof w->z);
    for (int l = 0; l < 2; l++) {
        fields_f(r, quo[l], K0);
        for (int i = 0; i < K0; i++)
            for (int j = 0; j <= NQ; j++) w->z[l * (KK - 1) + i + j] ^= fmul(quo[l][i], zq[j]);
    }
    for (int i = 0; i < NQ; i++) {   // adds the remainder, by Lagrange's formula
        u32 p[NQ], s = 0;
        for (int j = NQ - 1; j >= 0; j--) p[j] = zq[j + 1] ^ (j < NQ - 1 ? fmul(p[j + 1], w->q[i]) : 0), s = fmul(s, w->q[i]) ^ p[j];
        s = finv(s);
        for (int l = 0; l < 2; l++)
            for (u32 j = 0, c = fmul(s, val[l][i]); j < NQ; j++) w->z[l * (KK - 1) + j] ^= fmul(c, p[j]);
    }
    absorb_f(r, w->z, 2 * (KK - 1)), challenge(r, THR_OPEN, q);
    if (r->bad || r->s.fail || memcmp(q, w->q, sizeof q) || r->end - r->pos >= 8 || field(r, 0, r->end - r->pos)) return 0;
    for (Named *n = r->named; n < r->named + r->nnamed; n++)   // the window rule
        for (u32 k = 0; k < n->window; k++) {
            n->s.trials = 0;
            long c = search(&n->s, n->thr, k << 14, 1 << 14);
            Script t = n->s;
            r->s.trials += n->s.trials;
            if (c >= 0 && (!n->opening || (apply(&t, c), position_test(&t, q)))) return 0;
        }
    return 1;
}

// ---- The prover's randomness (Theorem 8).
typedef struct {
    Digest kw;
    void (*nonce)(u8 *out);               // 64 bytes
    void (*tape)(u8 *out, size_t n);      // optional
    int fault_check, skip_checks;
} Source;
static size_t rand_len(const Index *x) { return UP(SYM_AT + 16 * (NSYM - wit_symbols(x)), 1024); }
static void system_nonce(u8 *o) {
    unsigned long long h;
    if (getrandom(o, 64, 0) != 64) abort();
    for (int i = 0; i < 8; i++) {
        while (!_rdseed64_step(&h)) _mm_pause();
        ((u64 *)o)[i] ^= h;
    }
}
static void hardware_tape(u8 *o, size_t n) {
    for (size_t i = 0; i < n; i += 8)
        while (!_rdseed64_step((unsigned long long *)(o + i))) _mm_pause();
}
static void derive(Work *w, const Source *src, u32 attempt, const u8 *nonce, const u8 *tape) {
    const Run *r = &w->r;
    u32 head[16] = {1, attempt}, a[16] = {0}, u[16], zero[16] = {0};   // version 1
    size_t n = rand_len(r->x);
    memcpy(head + 8, &r->ix, 32);
    Digest rq = chain(chain(chain(src->kw, head, 64, RQ), r->st, r->x->stlen, RQ), r->w, wit_bytes(r->x), RQ), g;
    memcpy(a, nonce + 32, 32), g = compress(rq, a, 0, G1);
    for (int i = 0; i < 8; i++) a[i] = g.w[i] ^ ((const u32 *)nonce)[i];
    Digest sd = compress(rq, a, 0, G2);
    for (int i = 0; i < 8; i++) sd.w[i] ^= ((const u32 *)nonce)[8 + i];
    if (tape) g = chain16(sd, tape + 64, n, X1), compress_len(u, 16, g.w, zero, 3ull << 62 | 1, 64, X1);
    else compress_len(u, 16, sd.w, zero, 3ull << 62, 64, X1);
    for (int i = 0; i < 16 && tape; i++) u[i] ^= ((const u32 *)tape)[i];
    V key[8], m[16] = {0}, o[16];
    spread(key, compress(sd, u, 0, X2));
    for (size_t i = 0; i < n; i += 1024) {
        compress16(o, o + 8, key, m, iota(i / 64), vz(), XOUT);
        UNROLL for (int j = 0; j < 16; j++) vst(w->rand + i + 64 * j, tape ? vx(o[j], vld(tape + 64 + i + 64 * j)) : o[j]);
    }
}

// ---- The prover.
static void make_rows(Work *w) {
    Run *r = &w->r;
    u32 ws = wit_symbols(r->x), f[KK] = {0}, hr[HLEN] = {0}, fix[K1] = {0};
    for (u32 i = 0; i < ws; i++) r->omega[i] = kmake(get64(r->w, (u64)KAPPA * i), get64(r->w, (u64)KAPPA * i + 64));
    memcpy(r->omega + ws, w->rand + SYM_AT, 16 * (NSYM - ws)), kmap(r->omega, T.pack, r->omega, NSYM);
    memset(w->rows, 0, sizeof w->rows);
    for (int c = 0; c < K2; c++) interpolate(w->rows + c, K2, r->omega + c * J * R0);
    for (int e = 0; e <= NQ; e++) {   // row tails
        Col eta = ((Col *)(w->rand + TAIL_AT))[e];
        for (int i = 0; i < RP; i++) pset(eta.p[0], RP, i, i < R0 ? pget(eta.p[0], RP, i) & FMASK : 0);
        for (int a = 0; a <= K1; a++) paxpy(w->rows[a * K2 + e].p[0], RP, T.m[a], eta.p[0], RP, RP / 64);
    }
    const u32 *mask = (u32 *)(w->rand + MASK_AT);
    for (int j = 0; j < KK; j++) f[j] = mask[j] & FMASK;
    for (int j = 0; j < KK; j++)
        if (j % K2 < 3) hr[j / K2 + (j % K2 == 0 ? K1 - 1 : j % K2 == 1 ? 0 : D)] ^= f[j];
    K delta = zeta_sum(hr, HLEN);
    for (int i = 0, t = KAPPA; i < NF; i++) t = (t + 1) / 2, delta = kx(delta, kfrob(r->omega[ws + pads_needed(r->x) - NF + i], t));
    interp(fix, 0, delta);   // moves the fold mask to delta = 0
    for (int a = 0; a < K1; a++) f[1 + K2 * a] ^= fix[a];
    for (int j = 0; j < KK; j++) {
        pset(w->rows[j].p[0], RP, ROW_R, f[j]);
        for (int i = 1; i < 5; i++) pset(w->rows[j].p[0], RP, R0 + i, i > 2 && j == KK - 1 ? 0 : mask[i * KK + j] & FMASK);
    }
}
static void first_part(Work *w, const Source *src, u32 attempt, const u8 *nonce, const u8 *tape) {
    Digest root[N0];
    derive(w, src, attempt, nonce, tape), start(w), make_rows(w);
    memcpy(w->keys.t, w->rand, 64), memcpy(&w->keys.k, w->rand + 64, 32);
    commit(w->tree, &w->keys, w->rows, (V *)(w->rand + SALT_AT), w->nov, w->enc);
    for (int j = 0; j < N0; j++) root[j] = tree_get(tree_level(w->tree, TH), j);
    absorb_roots(w, root);
}
static void widen(u64 *o, const Col *c) {
    for (int i = 0; i < RP; i += 8) {
        V s = vz();
        UNROLL for (int p = 0; p < NP; p++) s = vx(s, _mm512_slli_epi64(_mm512_cvtepu8_epi64(_mm_loadl_epi64((K *)(c->p[p] + i))), 8 * p));
        vst(o + i, s);
    }
}
static int fold_mask_unit(const Work *w) {   // the multiples of psi_R by powers of theta are independent
    Res m[K2] = {w->psi[ROW_R]};
    for (int i = 1; i < K2; i++) m[i].c[0] = kmul(w->zeta, m[i - 1].c[K2 - 1]), memcpy(m[i].c + 1, m[i - 1].c, 16 * (K2 - 1));
    for (int c = 0; c < K2; c++) {
        int p = c;
        while (p < K2 && kiszero(m[p].c[c])) p++;
        if (p == K2) return 0;
        Res piv = m[p];
        m[p] = m[c];
        for (int i = c + 1; i < K2; i++)
            for (int k = K2 - 1; k >= c; k--) m[i].c[k] = kx(kmul(m[i].c[k], piv.c[c]), kmul(piv.c[k], m[i].c[c]));
    }
    return 1;
}
static long g_failures;
static int condition_g(Work *w) {   // first with PT vectors only, which almost always suffice
    for (int more = PT - K0 - 1 > 0 ? PT - K0 - 1 : 0;; more = K0 + 1) {
        int n = 0;
        for (int j = 0; j < 2; j++) {
            Big u, v;
            big_from_bytes(&u, &w->phi[ROW_P + j]);
            for (int i = 0; i < (j ? more : K0 + 1); i++, u = v) {
                u32 g0 = big_dot(&u, &w->g0[0]), g1 = big_dot(&u, &w->g0[1]);
                big_to_bytes(&w->span[n++], &u), big_mul(&v, &u, &w->xit);
                for (int l = 0; l < 2; l++) big_scale_add(&v, fmul(w->ci[l][0], g0) ^ fmul(w->ci[l][1], g1), &w->pm[l]);
            }
        }
        if (big_rank(w->span, n) == PT) return 1;
        if (more == K0 + 1) return g_failures++, 0;
    }
}
static size_t second_part(Work *w, u8 *pf) {   // returns 0 if the attempt aborts
    Run *r = &w->r;
    u32 f[RP], hd[HLEN], zq[NQ + 1];
    static _Thread_local Res ur[KK];
    memset(pf, 0, MAXPROOF), r->pf = pf, r->pos = HEAD;
    u64 end[25 * NS][8];
    for (u32 b = 0; 8 * b < r->x->nc; b++) trace8(r->x, r->w, b, r->lin + b * WIDTH, (size_t)NB8 * WIDTH, end);
    pin_challenge(w);
    for (int j = 0; j < A1 * K2; j++) widen(w->wf[j], w->rows + j);
    for (int j = KK - 1; j >= 0; j--) {   // Horner's rule at xi
        Big g;
        for (int i = 0; i < NR; i++) f[i] = w->wf[j][i];
        pin_sum(&g, w, f);
        if (j < KK - 1) big_mul(w->u + j, w->u + j + 1, &w->xit), big_add(w->u + j, &g); else w->u[j] = g;
    }
    w->y0 = w->u[0], pin_round(w), front(r), fold_weights(w);
    V hs[K1 + A1] = {0};
    for (int c = 0; c < K2; c++) {
        for (int a = 0; a < K1; a++) widen(w->wb[a], &w->bt[c][a]);
        for (int a = 0; a < K1; a++)
            for (int b = 0; b < A1; b++) {
                V s = hs[a + b];
                for (int i = 0; i <= R0; i += 8) {
                    V p = vld(w->wb[a] + i), q = vld(w->wf[c + K2 * b] + i);
                    s = vx3(s, CL(p, q, 0x00), CL(p, q, 0x11));
                }
                hs[a + b] = s;
            }
    }
    for (int i = 0; i < HLEN; i++) hd[i] = w->h[i] = fred(klo(vsum(hs[i])));
    divide(hd, HLEN, T.m, K1), divide(hd, K1, T.mminus, K1 - D);
    fields_f(r, hd + K1, HLEN - K1), fields_f(r, hd, K1 - D), fold_challenge(w);
    memset(&w->y, 0, sizeof w->y);
    for (int i = 0; i <= R0; i++) {
        Res a = {0};
        for (int c = 0; c < K2; c++) a.c[c] = w->val[1][c][i];
        a = res_mul(&a, &w->psi[i], w->zeta);
        for (int c = 0; c < K2; c++) w->y.c[c] = kx(w->y.c[c], a.c[c]);
    }
    residue_round(w);
    for (int j = KK - 1; j > 0; j--) {   // Horner's rule at theta, and the response
        for (int i = 0; i <= R0; i++) f[i] = w->wf[j][i];
        claim_sum(ur + j, w, f);
        for (int c = 0; c < K2 && j < KK - 1; c++) ur[j].c[c] = kx(ur[j].c[c], c ? ur[j + 1].c[c - 1] : kmul(w->zeta, ur[j + 1].c[K2 - 1]));
        u32 m[2] = {w->wf[j - 1][ROW_M], w->wf[j - 1][ROW_M + 1]};
        for (int l = 0; l < 2; l++) w->z[l * (KK - 1) + j - 1] = project(w, l, w->u + j, ur + j, m);
    }
    explicit_bzero(ur, sizeof ur);
    if (!cheat && (r->bad || !fold_mask_unit(w) || !condition_g(w))) return 0;
    u64 at = r->pos;
    r->pos += 2 * K0 * L, absorb_f(r, w->z, 2 * (KK - 1)), challenge(r, THR_OPEN, w->q);
    if (!cheat && (r->bad || r->s.fail || !opened(w, 0))) return 0;
    if (cheat == OTHER_POSITIONS) w->q[0] = w->q[0] ? w->q[0] - 1 : w->q[1] - 1;
    u64 last = r->pos;
    vanishing(zq, w->q), r->pos = at;
    for (int l = 0; l < 2; l++) divide(w->z + l * (KK - 1), KK - 1, zq, NQ), fields_f(r, w->z + l * (KK - 1) + NQ, K0);
    memcpy(pf, w->rand, 96), r->pos = 8 * (96 + 64 * NQ);
    for (int i = 0; i < NQ; i++) field(r, w->q[i], LOGN);
    for (int i = 0; i < NQ; i++) {
        Col s[2] = {0};
        for (int j = KK - 1; j >= 0; j--) s[j & 1] = w->rows[j], paxpy(s[j & 1].p[0], RP, w->q[i], s[~j & 1].p[0], RP, RP / 64);
        for (int j = 0; j < NR; j++) field(r, pget(s[0].p[0], RP, j), L);
        for (int k = 0; k < 16; k++) memcpy(pf + 96 + 64 * i + 4 * k, w->rand + SALT_AT + w->q[i] / 16 * 1024 + 64 * k + w->q[i] % 16 * 4, 4);
    }
    Digest d[NQ], root[N0];
    paths_walk(w, d, pf + (last + 7) / 8, root);
    return (last + 7) / 8 + 32 * siblings(w->q);
}
static size_t work_len(const Index *x) {
    size_t a = 2 * (960 * NS + glue_len(x) + 16), b = 256 * (SC - MS + x->nc) + 64;
    return 16 * (a > b ? a : b);
}
static __attribute__((noinline)) void wipe(Work *w) {
    const Index *x = w->r.x;
    u8 stack[1 << 18];
    explicit_bzero(stack, sizeof stack);
    explicit_bzero(w->rand, rand_len(x)), explicit_bzero(w->r.omega, 16 * (NSYM + RP)), explicit_bzero(w->r.work, work_len(x));
    explicit_bzero(w->r.lin, (size_t)NL * NB8 * WIDTH), explicit_bzero(w->r.state, 16l * ((x->nc + 7) / 8 + 1) * WIDTH);
    explicit_bzero(w->rows, sizeof w->rows), explicit_bzero(w->nov, sizeof w->nov), explicit_bzero(w->wf, sizeof w->wf);
    explicit_bzero(w->u, sizeof w->u), explicit_bzero(w->val, sizeof w->val), explicit_bzero(w->enc, UP(16 * 64 * NBLK + 64, 64) + FS * sizeof(Col));
}
static int digest_program(struct dl_phdr_info *p, size_t n, void *d) {   // the first object is the program
    for (int i = 0; i < p->dlpi_phnum; i++)
        if (p->dlpi_phdr[i].p_type == PT_LOAD && !(p->dlpi_phdr[i].p_flags & PF_W))
            *(Digest *)d = chain16(*(Digest *)d, (u8 *)p->dlpi_addr + p->dlpi_phdr[i].p_vaddr, p->dlpi_phdr[i].p_memsz, TABLES);
    return 1;
}
static Digest tables_digest(const Context *cx) {   // the tables, the index, and the program's code and constants
    Digest d = chain16(chain16(chain16(cx->ix, &T, sizeof T, TABLES), &FT, sizeof FT, TABLES), PERM, sizeof PERM, TABLES);
    d = chain16(d, &cx->x, sizeof cx->x, TABLES);
    return dl_iterate_phdr(digest_program, &d), d;
}
static size_t prove(Context *cx, const Source *src, const u8 *st, const u8 *wit, u8 *pf) {   // 0 stands for failure
    Work *w = cx->p;
    if (!src->skip_checks && !is_witness(&cx->x, st, wit)) return 0;
    w->r.st = st, w->r.w = wit;
    for (u32 attempt = 0; attempt < 4; attempt++) {
        u8 nonce[64], *tape = 0;
        Digest first, now;
        long fault = fault_leaf;
        src->nonce(nonce);
        if (src->tape) src->tape(tape = w->tape ? w->tape : (w->tape = zalloc(64 + rand_len(&cx->x))), 64 + rand_len(&cx->x));
        if (src->fault_check) fault_leaf = -1, first_part(w, src, attempt, nonce, tape), first = w->after_k, wipe(w), fault_leaf = fault;
        first_part(w, src, attempt, nonce, tape);
        size_t len = second_part(w, pf);
        if (src->skip_checks) { if (len) return len; continue; }
        wipe(w), explicit_bzero(nonce, 64);
        if (tape) explicit_bzero(tape, 64 + rand_len(&cx->x));
        if (!len || !verify(cx, st, pf, len)) continue;
        if (!src->fault_check) return len;
        now = tables_digest(cx);
        if (!memcmp(&first, &cx->v->after_k, 32) && !memcmp(&now, &cx->tables, 32)) return len;
    }
    return memset(pf, 0, MAXPROOF), 0;
}

// ---- Registering an index.
static int binary_irreducible(int n, const int *tap, int ntap) {   // Rabin's test for X^n + sum X^tap + 1
    enum { W = 24 };
    u64 m[W] = {1}, a[2 * W] = {2}, rest = 0;
    m[n / 64] |= 1ull << n % 64;
    for (int i = 0; i < ntap; i++) m[0] |= 1ull << tap[i];
    for (int i = 1; i <= n; i++) {
        u64 s[2 * W] = {0}, x[W + 1] = {0}, y[W + 1] = {0};
        for (int j = 0; j <= n / 64; j++) { K t = CL1(kint(a[j]), kint(a[j]), 0); s[2 * j] = klo(t), s[2 * j + 1] = khi(t); }
        for (int j = 2 * (n / 64) + 1; j >= n / 64; j--)
            for (u64 t; (t = j > n / 64 ? s[j] : s[j] >> n % 64 << n % 64);) {
                int e = 64 * j - n;   // t X^(64 j) = t X^e (tail of the modulus)
                K p = CL1(kint(e < 0 ? t >> -e : t), kint(n < 64 ? 0 : m[0]), 0);
                s[j] ^= t, e = e < 0 ? 0 : e;
                s[e / 64] ^= klo(p) << e % 64, s[e / 64 + 1] ^= khi(p) << e % 64 | (e % 64 ? klo(p) >> (64 - e % 64) : 0);
                s[e / 64 + 2] ^= e % 64 ? khi(p) >> (64 - e % 64) : 0;
            }
        memcpy(a, s, sizeof a);
        int prime = n % i == 0 && n / i > 1;
        for (int p = 2; p * p <= n / i; p++) prime &= n / i % p != 0;
        if (!prime) continue;
        memcpy(x, m, sizeof m), memcpy(y, a, sizeof m), y[0] ^= 2;   // gcd(m, X^(2^i) + X) must be 1
        for (int dx = n, dy = n - 1;;) {
            while (dy >= 0 && !getbit((u8 *)y, dy)) dy--;
            if (dy < 0) return 0;
            if (!dy) break;
            for (; dx >= dy; dx--)
                if (getbit((u8 *)x, dx))
                    for (int j = dy / 64, sh = dx - dy; j >= 0; j--) {
                        x[j + sh / 64] ^= y[j] << sh % 64;
                        if (sh % 64) x[j + sh / 64 + 1] ^= y[j] >> (64 - sh % 64);
                    }
            for (int j = 0; j < W; j++) { u64 t = x[j]; x[j] = y[j], y[j] = t; }
            int t = dx; dx = dy, dy = t;
        }
    }
    for (int j = 1; j < W; j++) rest |= a[j];
    return a[0] == 2 && !rest;
}
static Work *work_new(const Context *cx, int prover) {
    const Index *x = &cx->x;
    Work *w = zalloc(sizeof *w);
    Run *r = &w->r;
    r->x = x, r->ix = cx->ix;
    r->c = zalloc(16 * (M0 + 512 + x->nsingle)), r->alpha = zalloc(16 * (x->nlink + x->ngate + 1)), r->u = zalloc(16 * (WIDTH + 128));
    r->ups = zalloc(16l * (x->nc * MS * KAPPA + x->aux + 256));
    r->b = zalloc(16 * (NSYM + RP)), r->eq = zalloc(32 * MAXCALL), r->work = zalloc(work_len(x));
    w->enc = zalloc(UP(16 * 64 * NBLK + 64, 64) + FS * sizeof(Col));
    if (!prover) return w;
    r->omega = zalloc(16 * (NSYM + RP)), r->state = zalloc(16l * ((x->nc + 7) / 8 + 1) * WIDTH), r->lin = zalloc((size_t)NL * NB8 * WIDTH);
    w->rand = zalloc(rand_len(x)), w->tree = zalloc(64 * N + 1024 * TH);
    return w;
}
// Checks the index in cx->x and computes its digest. rounds.py checks the round errors of the parameters.
static int register_index(Context *cx) {
    int kt[8], n = 0;
    for (int i = 1; i < 64; i++) if ((u64)KTAIL >> i & 1) kt[n++] = i;
    if (!well_formed(&cx->x) || wit_symbols(&cx->x) + pads_needed(&cx->x) > NSYM) return 0;
    for (int p = 2; p <= L; p++) if (L % p == 0 && PT % p == 0) return 0;   // else K0's modulus splits over F
    if (!binary_irreducible(KAPPA, kt, n) || !binary_irreducible(PT, TAP, NTAP) || !tables_init()) return 0;
    u64 par[] = {1, L, D, K1, K2, NR, N0, TH, NQ, PT, S0, LAMBDA, NL, NU, KTAIL, THR_OPEN, SIBCAP, GR12, NTAP, TAP[0], TAP[NTAP / 2], TAP[NTAP - 1]};
    Digest iv;
    memcpy(&iv, IV, 32);
    cx->ix = chain16(chain(iv, par, sizeof par, INDEX), &cx->x, sizeof cx->x, INDEX);
    cx->tables = tables_digest(cx), cx->p = work_new(cx, 1), cx->v = work_new(cx, 0);
    return 1;
}
