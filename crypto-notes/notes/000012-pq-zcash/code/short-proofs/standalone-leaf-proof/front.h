// front.h: steps 2 to 4 of the oracle proof. One routine serves both parties: the prover computes and
// writes each message, the verifier reads it, and both update the running equation in the same way.
#pragma once
#include "commit.h"

#define MS ((1280 + KAPPA - 1) / KAPPA)   // symbols of a call that hold bits of its slots
#define NF 7
#define NB8 (1 << (NU - 3))
typedef struct { Script s; u64 thr; u32 window; int opening; } Named;   // a round that names a window
typedef struct {
    const Index *x;
    const u8 *st, *w;          // w is null for the verifier
    Digest ix;
    Script s;
    u8 *pf;
    u64 pos, end;              // bit position in the proof, and its limit
    int bad, nnamed;
    Named named[4];
    K v, tau[NU], tau0[NU], *c, *alpha, cs[64][16], *u, *ups, *b, *omega, *eq, *work, *state;
    u8 *lin;
    u32 pad;
} Run;

static void pack(u8 *p, u64 *pos, u64 v, int n) {   // p is zero from pos on
    unsigned __int128 a;
    memcpy(&a, p + *pos / 8, 16), a |= (unsigned __int128)v << *pos % 8, memcpy(p + *pos / 8, &a, 16), *pos += n;
}
static u64 field(Run *r, u64 v, int n) {   // writes or reads n bits of the proof
    if (r->w) return pack(r->pf, &r->pos, v, n), v;
    if (r->pos + n > r->end) return r->bad = 1, 0;
    v = get64(r->pf, r->pos), r->pos += n;
    return n < 64 ? v & ((1ull << n) - 1) : v;
}
static void fields_k(Run *r, K *e, int n) {
    for (int i = 0; i < n; i++) {
        K a = kcan(e[i]);
        u64 lo = field(r, klo(a), 64);
        e[i] = kmake(lo, field(r, khi(a), KAPPA - 64));
    }
}
static void fields_f(Run *r, u32 *e, int n) { for (int i = 0; i < n; i++) e[i] = field(r, e[i], L); }
static void absorb_f(Run *r, const u32 *e, int n) {
    u8 b[3 * (2 * KK + PT) + 32] = {0};
    u64 pos = 0;
    for (int i = 0; i < n; i++) pack(b, &pos, e[i], L);
    absorb(&r->s, b, (pos + 7) / 8);
}
static u64 threshold(u32 c) {   // for a round with error c/|K|
    unsigned __int128 t = ((unsigned __int128)15 << (60 + KAPPA - LAMBDA)) / c;
    return t >> 64 ? 0 : t;
}
static int position_test(Script *s, u32 *q);
// Tests make the prover pass over its first admissible window, or cheat in one of three ways: leave out its tests
// on the challenges, name an opening window without a passing nonce, or open other positions than those drawn.
static int skip_window;
static enum { HONEST, CARELESS, NO_GRINDING, OTHER_POSITIONS } cheat;
// Grinds and applies Ch. In the opening round, q receives the positions.
static void challenge(Run *r, u64 thr, u32 *q) {
    long n = -1;
    if (!thr || thr >= 1ull << 51) n = search(&r->s, thr, 0, 1 << 21);
    else if (!r->w) {
        u32 w = field(r, 0, 16);
        r->named[r->nnamed++] = (Named){r->s, thr, w, !!q};
        n = search(&r->s, thr, w << 14, 1 << 14);
    } else
        for (u32 w = 0; w < 1 << 16; w++) {
            if ((n = search(&r->s, thr, w << 14, 1 << 14)) < 0 && q && cheat == NO_GRINDING) { field(r, w, 16); break; }
            if (n < 0) continue;
            Script t = r->s;
            if ((!q || cheat == CARELESS || (apply(&t, n), position_test(&t, q))) && !(skip_window && skip_window--)) { field(r, w, 16); break; }
            n = -1;
        }
    if (n < 0) r->bad = 1, n = 0;
    apply(&r->s, n);
    if (q && !position_test(&r->s, q)) r->bad = 1;
}
static void round_k(Run *r, K *e, int n, u32 err, K *chal, int m) {
    fields_k(r, e, n), absorb(&r->s, e, 16 * n), challenge(r, threshold(err), 0), draw_k(&r->s, chal, m);
}

// ---- The weighted equations. ups holds the coefficients of the slots' symbols and of the auxiliary bits.
static K *ups_at(Run *r, u32 a) {
    u32 end = call_at(r->x->nc);
    return r->ups + (a < end ? a / (SC * KAPPA) * MS * KAPPA + a % (SC * KAPPA) : r->x->nc * MS * KAPPA + a - end);
}
static K weigh(Run *r, Bits s) {   // sum of c_(m0+b) over the set bits b
    K a = kz();
    for (int i = 0; i < 64; i++) a = kx(a, r->cs[i][s.w[i / 16] >> i % 16 * 4 & 15]);
    return a;
}
static void add_string(Run *r, Str s, u32 len, K a) {
    if (s.kind == WIT) kaxpy(ups_at(r, s.at), ups_at(r, s.at), a, r->c + M0, len);
    if (s.kind == PUB) r->v = kx(r->v, kmul(a, weigh(r, str_bits(s, len, 0, r->st))));
}
static void add_bit(Run *r, Str s, K a) {
    if (s.kind == WIT) *ups_at(r, s.at) = kx(*ups_at(r, s.at), a);
    if (s.kind == PUB && getbit(r->st, s.at)) r->v = kx(r->v, a);
}
#define WB(a) ((Str){WIT, a})
static const u8 PAIR[4][4] = {{0, 0, 1, 2}, {0, 0, 3, 4}, {0, 0, 0, 5}};   // numbers the equations e_i e_j = 0
AI K link_weight(Run *r, u32 i) { return i < r->x->nc ? r->eq[i] : r->alpha[i - r->x->nc]; }
AI const Link *link_at(const Index *x, u32 i) { return i < x->nc ? &x->out[i] : &x->link[i - x->nc]; }
static void glue_vectors(Run *r, K *y, K *u) {   // Lemma 1(b); r->eq holds eq(tau, .)
    const Index *x = r->x;
    const K *one = r->c + M0 + 256;
    for (u32 i = 0; i < x->nc + x->nlink; i++) {
        if (link_at(x, i)->right.kind != SEL) continue;
        const Sel *s = &x->sel[link_at(x, i)->right.at];
        K s0 = weigh(r, str_bits(slot(s->call, 0), 256, r->w, 0));
        for (int k = 0; k < 4; k++, y++, u++) {
            *y = kint(getbit(r->w, s->e[k]));
            *u = kmul(link_weight(r, i), kx(s0, weigh(r, str_bits(slot(s->call, k + 1), 256, r->w, 0))));
            for (int l = k + 1; l < 4; l++) *u = getbit(r->w, s->e[l]) ? kx(*u, one[s->eq + PAIR[k][l]]) : *u;
        }
    }
    for (const Gate *g = x->gate; g < x->gate + x->ngate; g++) {
        *y++ = kint(str_bit(g->e, r->w, 0) ^ str_bit(g->e2, r->w, 0) ^ g->ec);
        Bits s = bx(bx(str_bits(g->a, g->len, r->w, 0), str_bits(g->a2, g->len, r->w, 0)), str_bits(g->pub, g->len, 0, r->st));
        *u++ = kmul(r->alpha[x->nlink + (g - x->gate)], weigh(r, s));
    }
    for (const Adder *a = x->add; a < x->add + x->nadd; a++)
        for (u32 i = 0; i < a->n; i++) {
            *y++ = kint(adder_y(a, r->w, i) ^ getbit(r->w, a->z + i));
            *u++ = getbit(r->w, a->x + i) ^ getbit(r->w, a->z + i) ? one[a->eq + 1 + i] : kz();
        }
}
// Adds to ups and v the affine terms of Lemma 1(b), and the glue with coefficients cy on Y and cu on u.
static void glue_weights(Run *r, const K *cy, const K *cu) {
    const Index *x = r->x;
    const K *one = r->c + M0 + 256;
    for (u32 i = 0; i < x->nc + x->nlink; i++) {
        const Link *l = link_at(x, i);
        K a = link_weight(r, i), a0 = a;
        if (i >= x->nc) add_string(r, l->left, 256, a);
        if (l->right.kind != SEL) { add_string(r, l->right, 256, a); continue; }
        const Sel *s = &x->sel[l->right.at];
        for (int k = 0; k < 4; k++, cy++, cu++) {
            K t = kmul(a, *cu);
            add_bit(r, WB(s->e[k]), *cy), add_string(r, slot(s->call, k + 1), 256, t), a0 = kx(a0, t);
            for (int j = k + 1; j < 4; j++) add_bit(r, WB(s->e[j]), kmul(*cu, one[s->eq + PAIR[k][j]]));
        }
        add_string(r, slot(s->call, 0), 256, a0);
    }
    for (const Gate *g = x->gate; g < x->gate + x->ngate; g++, cy++, cu++) {
        K t = kmul(r->alpha[x->nlink + (g - x->gate)], *cu);
        add_bit(r, g->e, *cy), add_bit(r, g->e2, *cy), r->v = g->ec ? kx(r->v, *cy) : r->v;
        add_string(r, g->a, g->len, t), add_string(r, g->a2, g->len, t), add_string(r, g->pub, g->len, t);
    }
    for (const Adder *a = x->add; a < x->add + x->nadd; a++) {
        if (a->cin) r->v = kx(r->v, one[a->eq]);
        for (u32 i = 0; i < a->n; i++, cy++, cu++) {   // the carry c_i is in equations eq + i and eq + i + 1
            K carry = kx(one[a->eq + i], one[a->eq + i + 1]), t = kmul(*cu, one[a->eq + i + 1]);
            add_bit(r, WB(a->x + i), kx(carry, t)), add_bit(r, WB(a->z + i), kx(carry, kx(t, *cy)));
            if (i < a->ny) add_bit(r, WB(a->y + i), kx(carry, *cy));
        }
    }
    for (const Affine *a = x->aff; a < x->aff + x->naff; a++) {
        for (u32 k = 0; k < a->n; k++) add_bit(r, a->term[k], one[a->eq]);
        if (a->c) r->v = kx(r->v, one[a->eq]);
    }
}

// ---- A layer.
static int halvings(u32 n, u32 *len) {   // with the least number of tail pads; returns the number of rounds
    for (u32 pads = 1;; pads++) {
        int f = 0;
        for (len[0] = n + pads; len[f] > 5; f++) len[f + 1] = (len[f] + 1) / 2;
        if (pads >= len[f]) return f;
    }
}
// The sums over the first three variables at the points of {0, 1, infinity}^3, from the bits.
static void small_points(Run *r, const u8 *lin, const K *tail, K *a) {
    static _Thread_local K bucket[4][128];
    for (int p = 0; p < 27; p++) a[p] = kz();
    for (u32 b = 0; 8 * b < r->x->nc; b++, lin += WIDTH) {
        memset(bucket, 0, sizeof bucket);
        for (int row = 0; row < WIDTH; row += 320)
            for (int z = row; z < row + 64; z++) {
                u32 e[5];
                UNROLL for (int i = 0; i < 5; i++) e[i] = T.e27[lin[z + 64 * i]];
                UNROLL for (int i = 0; i < 5; i++) {
                    u32 s = (e[(i + 1) % 5] & e[(i + 2) % 5]) ^ T.e8[lin[z + 64 * i] ^ lin[z + 64 * ((i + 2) % 5)]];
                    K u = r->u[z + 64 * i];
                    UNROLL for (int k = 0; k < 4; k++) bucket[k][s >> 7 * k & 127] = kx(bucket[k][s >> 7 * k & 127], u);
                }
            }
        for (int k = 0; k < 4; k++)
            for (int i = 6; i >= 0; i--) {
                K s = kz();
                for (int j = 0; j < 1 << i; j++) s = kx(s, bucket[k][j | 1 << i]), bucket[k][j] = kx(bucket[k][j], bucket[k][j | 1 << i]);
                if (7 * k + i < 27) a[7 * k + i] = kx(a[7 * k + i], kmul(s, tail[b]));
            }
    }
    explicit_bzero(bucket, sizeof bucket);
}
AI void row_terms(V *u, const V *w, const V *x) {   // Lemma 1(c)
    Acc s = acc0(), t = acc0();
    mac(&s, w[0], x[2]), mac(&s, w[4], x[0]), mac(&t, w[1], x[2]), mac(&t, w[2], x[4]);
    u[0] = vred(s), u[1] = vred(t), u[2] = vmul(w[3], x[4]);
}
// <U, chi(x)> for x = lo (point 0) or hi (point 1), or its quadratic part for x = lo + hi (point 2)
static K chi_sum(const K *w, const K *lo, const K *hi, int point) {
    Acc s = acc0();
    for (int row = 0; row < WIDTH; row += 320)
        for (int z = row; z < row + 64; z += 4) {
            V x[5], a[5], u[3];
            UNROLL for (int i = 0; i < 5; i++) {
                a[i] = vld(w + z + 64 * i), x[i] = vld((point == 1 ? hi : lo) + z + 64 * i);
                if (point == 2) x[i] = vx(x[i], vld(hi + z + 64 * i));
            }
            row_terms(u, a, x), mac(&s, x[1], u[0]), mac(&s, x[3], u[1]), mac(&s, x[0], u[2]);
            if (point < 2) UNROLL for (int i = 0; i < 5; i++) mac(&s, x[i], vx(a[i], a[(i + 3) % 5]));
        }
    return vsum(vred(s));
}
AI K quad(K h0, K h1, K h2, K x) { return kx(h0, kmul(x, kx(h1, kmul(x, h2)))); }
static void layer(Run *r, int l) {
    const Index *x = r->x;
    K om[NU], e[5], s = kz(), t = kz(), a[27], tail[NB8], *pads = r->omega, claim = kz();
    u32 len[24], glue = l == NL - 1 ? glue_len(x) : 0, nb = (x->nc + 7) / 8;
    for (u32 j = 0; j < x->nc; j++) s = kx(s, r->eq[j]);
    for (int g = 0; g < NS; g++)
        for (int z = 0; z < 64; z++) t = RC[g * NL + l] >> z & 1 ? kx(t, r->u[1600 * g + z]) : t;
    r->v = kx(r->v, kmul(s, t));
    const u8 *lin = r->w ? r->lin + (size_t)l * NB8 * WIDTH : 0;
    K *X = r->state, *zero = r->w ? X + (size_t)nb * WIDTH : 0;
    for (int i = 0; i < NU; i++) {   // (a) instance rounds
        K h[3] = {kz(), kz(), kz()};
        if (r->w && i < 3) {
            if (!i) eqtable(tail, r->tau + 3, NU - 3), small_points(r, lin, tail, a);
            K q[4];
            eqtable(q, r->tau + i + 1, 2 - i);
            for (int c = 0; c < 4 >> i; c++)
                for (int p = 0; p < 3; p++) h[p] = kx(h[p], kmul(q[c], a[p + 3 * (c & 1) + 9 * (c >> 1)]));
            h[1] = kx(h[1], kx(h[0], h[2]));
        } else if (r->w) {
            int direct = kiszero(r->tau[i]);
            eqtable(tail, r->tau + i + 1, NU - i - 1);
            for (u32 b = 0; b < nb; b += 2)
                for (int p = 0; p < 3; p++)
                    if (p != 1 || direct)
                        h[p] = kx(h[p], kmul(tail[b / 2], chi_sum(r->u, X + b * WIDTH, b + 1 < nb ? X + (b + 1) * WIDTH : zero, p)));
            h[1] = kx(h[2], direct ? kx(h[1], h[0]) : kmul(kx(claim, h[0]), kinv(r->tau[i])));
        }
        if (r->w) e[0] = kx(h[1], pads[r->pad]), e[1] = kx(h[2], pads[r->pad + 1]);
        round_k(r, e, 2, 2, om + i, 1);
        K c1 = kx(om[i], r->tau[i]), c2 = kx(ksq(om[i]), r->tau[i]);
        r->v = kx(r->v, kx(kmul(c1, e[0]), kmul(c2, e[1]))), r->b[r->pad++] = c1, r->b[r->pad++] = c2;
        if (!r->w) continue;
        claim = quad(h[0], h[1], h[2], om[i]);
        if (i < 3)
            for (int p = 0; p < 9; p++) a[p] = quad(a[3 * p], kx(a[3 * p], kx(a[3 * p + 1], a[3 * p + 2])), a[3 * p + 2], om[i]);
        if (i == 2) {
            K q[8], tab[256];
            eqtable(q, om, 3), subsets(tab, q, 8);
            for (size_t m = 0; m < (size_t)nb * WIDTH; m++) X[m] = tab[lin[m]];
            memset(zero, 0, 16 * WIDTH);
        } else if (i > 2) {
            V c = vk(om[i]);
            for (u32 b = 0; b < nb; b += 2) {
                const K *lo = X + b * WIDTH, *hi = b + 1 < nb ? lo + WIDTH : zero;
                for (int m = 0; m < WIDTH; m += 4) vst(X + b / 2 * WIDTH + m, vx(vld(lo + m), vmul(c, vx(vld(lo + m), vld(hi + m)))));
            }
            nb = (nb + 1) / 2;
        }
    }
    int f = halvings(960 * NS + glue, len);   // (b) halving rounds
    u32 np = len[0] - 960 * NS - glue, tailpad = r->pad;
    K *y = r->work, *u = y + UP(len[0] + 4, 4), beta[24], ibeta[24], th[5];
    r->pad += np;
    if (r->w) {
        for (u32 i = 0; i < np; i++) y[i] = pads[tailpad + i], u[i] = kz();
        for (int row = 0; row < 5 * NS; row++)
            for (int z = 0; z < 64; z += 4) {
                V s5[5], w5[5], o[3];
                UNROLL for (int i = 0; i < 5; i++) s5[i] = vld(X + 320 * row + 64 * i + z), w5[i] = vld(r->u + 320 * row + 64 * i + z);
                row_terms(o, w5, s5);
                UNROLL for (int i = 0; i < 3; i++) vst(y + np + 192 * row + 64 * i + z, s5[(2 * i + 1) % 5]), vst(u + np + 192 * row + 64 * i + z, o[i]);
            }
        if (l == NL - 1) glue_vectors(r, y + np + 960 * NS, u + np + 960 * NS);
    }
    for (int i = 0; i < f; i++) {
        u32 lo = len[i + 1], hi = len[i] - lo;
        if (r->w) e[0] = kx(kdot(y, u + lo, hi), pads[r->pad]), e[1] = kx(kdot(y + lo, u, hi), pads[r->pad + 1]);
        round_k(r, e, 2, 2, beta + i, 1);
        r->bad |= kiszero(beta[i]), ibeta[i] = kinv(beta[i]);
        r->v = kx(r->v, kx(kmul(ibeta[i], e[0]), kmul(beta[i], e[1]))), r->b[r->pad++] = ibeta[i], r->b[r->pad++] = beta[i];
        if (r->w) kaxpy(y, y, beta[i], y + lo, hi), kaxpy(u, u, ibeta[i], u + lo, hi);
    }
    if (r->w) memcpy(e, y, 16 * len[f]);   // (c) the tail round
    round_k(r, e, len[f], 1, th, len[f]);
    r->v = kx(r->v, kdot(th, e, len[f]));
    K *cy = y, *cu = u;   // the coefficients of the first Y and u
    memcpy(cy, th, 16 * len[f]), memcpy(cu, e, 16 * len[f]);
    for (int i = f - 1; i >= 0; i--)
        for (long m = 0, lo = len[i + 1], hi = len[i] - lo; m < hi; m += 4)
            vstn(cy + lo + m, vmul(vk(beta[i]), vld(cy + m)), hi - m), vstn(cu + lo + m, vmul(vk(ibeta[i]), vld(cu + m)), hi - m);
    memcpy(r->b + tailpad, cy, 16 * np);
    if (l == NL - 1) glue_weights(r, cy + np + 960 * NS, cu + np + 960 * NS);
    for (int g = 0; g < NS; g++) {
        K n[1600];
        for (int row = 0; row < 5; row++)
            for (int z = 0; z < 64; z += 4) {
                V w[5], p[3], q[3];
                UNROLL for (int i = 0; i < 5; i++) w[i] = vld(r->u + 1600 * g + 320 * row + 64 * i + z);
                UNROLL for (int i = 0; i < 3; i++) p[i] = vld(cy + np + 960 * g + 192 * row + 64 * i + z), q[i] = vld(cu + np + 960 * g + 192 * row + 64 * i + z);
                Acc s2 = acc0(), s4 = acc0();
                mac(&s2, q[0], w[0]), mac(&s2, q[1], w[1]), mac(&s4, q[1], w[2]), mac(&s4, q[2], w[3]);
                V o[5] = {vx(p[2], vmul(q[0], w[4])), p[0], vred(s2), p[1], vred(s4)};
                UNROLL for (int i = 0; i < 5; i++) vst(n + 320 * row + 64 * i + z, vx3(o[i], w[i], w[(i + 3) % 5]));
            }
        keccak_linear_transpose(r->u + 1600 * g, n);
    }
    memcpy(r->tau, om, sizeof om), eqtable(r->eq, r->tau, NU);
}

// ---- The Frobenius rounds. With C_k = sum_b (bit k of ups_b) eps*_b for each symbol, Phi^(o) is the sum of
// g^k Fr^o(Z_k) for Z_k = sum of C_k Omega, and B is the sum of Lambda(g^k) C_k (Lemma 7).
static void frobenius(Run *r) {
    const Index *x = r->x;
    enum { RS = SC - MS };
    u32 nx = x->nc * MS + wit_symbols(x) - x->nc * SC;
    K *eq0 = r->eq + MAXCALL, *term[2] = {r->c, r->u + 1600}, *cc = r->work, *sh = cc + 2 * RS * 128, phi[128], co[128], lam[128], col[128];
#define SYMBOL(i) (i < x->nc * MS ? i / MS * SC + i % MS : i + x->nc * RS)   // of the array, for entry i of ups
    eqtable(eq0, r->tau0, NU);   // term[t][m] goes with bit m of a call's checkpoints
    for (u32 j = 0; j < x->nc; j++) {
        K *p = r->ups + j * MS * KAPPA, s = kz();
        kaxpy(p, p, r->eq[j], r->u, 1280);
        for (int t = 0; t < 2; t++) kaxpy(p + 1280, p + 1280, t ? r->eq[j] : eq0[j], term[t], MS * KAPPA - 1280);
        for (int z = 0; z < 64; z++) {
            if (x->lane16[j] >> z & 1) s = kx(s, r->u[1024 + z]);
            if (x->lane20[j] >> z & 1) s = kx(s, r->u[1280 + z]);
        }
        r->v = kx(r->v, kmul(s, r->eq[j]));
    }
    for (int t = 0; t < 2; t++)
        for (int m = 0; m < RS; m++) {
            K in[128] = {0};
            int n = CALLBITS - (MS + m) * KAPPA;
            memcpy(in, term[t] + (MS + m) * KAPPA - 1280, 16 * (n < KAPPA ? n : KAPPA)), bit_columns(cc + 128 * (t * RS + m), T.dual, in);
        }
    for (u32 i = 0; i < 2 * x->nc; i++) {   // the factors of the calls, times g^k
        sh[128 * i] = i & 1 ? r->eq[i / 2] : eq0[i / 2];
        for (int k = 1; k < 4; k++) sh[128 * i + k] = kmul(sh[128 * i + k - 1], kint(2));
        for (int k = 4; k < 128; k += 4) vst(sh + 128 * i + k, vmul(vld(sh + 128 * i + k - 4), vk(kint(16))));
    }
    if (r->w) {
        static _Thread_local K bucket[16][256];
        K z[128];
        memset(bucket, 0, sizeof bucket);
        Acc zs[32] = {0};
        for (u32 i = 0; i < nx; i++) {
            V o = vk(r->omega[SYMBOL(i)]);
            bit_columns(col, T.dual, r->ups + (long)KAPPA * i);
            for (int k = 0; k < 32; k++) mac(zs + k, vld(col + 4 * k), o);
        }
        for (int k = 0; k < 32; k++) vst(z + 4 * k, vred(zs[k]));
        for (u32 i = 0; i < 2 * x->nc; i++)
            for (int k = 0; k < 128; k += 4) {
                Acc s = acc0();
                K p[4];
                for (int m = 0; m < RS; m++) mac(&s, vld(cc + 128 * ((i & 1) * RS + m) + k), vk(r->omega[i / 2 * SC + MS + m]));
                vst(p, vred(s));
                for (int c = 0; c < 4; c++)
                    UNROLL for (int q = 0; q < 16; q++) { K *o = &bucket[q][((u8 *)&sh[128 * i + k + c])[q]]; *o = kx(*o, p[c]); }
            }
        for (int q = 0; q < 16; q++)
            for (int i = 7; i >= 0; i--)
                for (int j = 0; j < 1 << i; j++) z[8 * q + i] = kx(z[8 * q + i], bucket[q][j | 1 << i]), bucket[q][j] = kx(bucket[q][j], bucket[q][j | 1 << i]);
        explicit_bzero(bucket, sizeof bucket);
        for (int o = 0; o < KAPPA; o++) {
            phi[o] = kdot(z, T.unfrob[0], 128);
            for (int k = 0; k < 128; k += 4) vst(z + k, vsq(vld(z + k)));
        }
    }
    int place[KAPPA];
    for (int o = 0; o < KAPPA; o++) co[o] = kint(1), place[o] = o;
    for (int i = 0, prev = KAPPA; i < NF; i++, prev = (prev + 1) / 2) {
        int t = (prev + 1) / 2;
        K e = kz(), beta;
        if (r->w) {
            e = kfrob(r->omega[r->pad], t);
            for (int o = t; o < prev; o++) e = kx(e, phi[o]);
        }
        round_k(r, &e, 1, 1, &beta, 1);
        r->v = kx(r->v, kx(e, kmul(beta, kfrobinv(e, t)))), r->b[r->pad++] = beta;
        for (int o = 0; o < KAPPA; o += 4) {
            V a = vld(co + o), p = r->w && o < prev - t ? vld(phi + t + o) : vz();
            K c4[4], p4[4];
            for (int n = 0; n < KAPPA - t; n++) a = vsq(a), p = vsq(p);
            vst(c4, vmul(a, vk(beta))), vst(p4, vmul(p, vk(beta)));
            for (int c = 0; c < 4 && o + c < KAPPA; c++) {
                if (place[o + c] >= t) place[o + c] -= t, co[o + c] = c4[c];
                if (r->w && o + c < prev - t) phi[o + c] = kx(phi[o + c], p4[c]);
            }
        }
    }
    for (int k = 0; k < 128; k += 4) {
        Acc s = acc0();
        for (int o = 0; o < KAPPA; o++) mac(&s, vk(co[o]), vld(&T.unfrob[o][k]));
        vst(lam + k, vred(s));
    }
    u64 blk[256];
    blocks(blk, 16, 16, (u8 *)lam, 16), kmap(sh, blk, sh, 256l * x->nc);
    for (u32 i = 0; i < nx; i++) bit_columns(col, T.dual, r->ups + (long)KAPPA * i), r->b[SYMBOL(i)] = kdot(lam, col, 128);
    for (u32 j = 0; j < x->nc; j++)
        for (int m = 0; m < RS; m++)
            r->b[j * SC + MS + m] = kx(kdot(sh + 256 * j, cc + 128 * m, 128), kdot(sh + 256 * j + 128, cc + 128 * (RS + m), 128));
}
static u32 pads_needed(const Index *x) {
    u32 n = NF, len[24];
    for (int l = 0; l < NL; l++) {
        u32 m = 960 * NS + (l ? 0 : glue_len(x)), f = halvings(m, len);
        n += 2 * NU + 2 * f + len[0] - m;
    }
    return n;
}
static void front(Run *r) {   // from the challenge of step 2 to the array B
    const Index *x = r->x;
    u32 nw = M0 + 256 + x->nsingle;
    K g[128] = {kint(1)}, *a = r->work;
    draw_k(&r->s, r->tau, NU), draw_k(&r->s, r->alpha, x->nlink + x->ngate), draw_k(&r->s, a, (nw + KAPPA - 1) / KAPPA);
    for (int i = 1; i < KAPPA; i++) g[i] = kbit(i);
    for (u32 m = 0; m < nw; m += KAPPA)
        for (int i = 0; i < KAPPA; i += 4) vst(r->c + m + i, vmul(vk(a[m / KAPPA]), vld(g + i)));
    for (int i = 0; i < 64; i++) subsets(r->cs[i], r->c + M0 + 4 * i, 4);
    memset(r->u, 0, 16 * WIDTH), memcpy(r->u, r->c, 16 * (M0 + 256));
    memset(r->ups, 0, 16l * (x->nc * MS * KAPPA + x->aux + 256)), memset(r->b, 0, 16 * NSYM);
    memcpy(r->tau0, r->tau, sizeof r->tau), eqtable(r->eq, r->tau, NU);
    r->v = kz(), r->pad = wit_symbols(x);
    for (int l = NL - 1; l >= 0; l--) layer(r, l);
    frobenius(r);
}
