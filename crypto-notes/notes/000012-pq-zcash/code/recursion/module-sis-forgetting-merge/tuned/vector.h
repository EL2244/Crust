// Arithmetic on eight elements of K at once, and eight Keccak permutations at once.
#pragma once
typedef __m512i Z;
#define AI static inline __attribute__((always_inline))
#define BC _mm512_set1_epi64
#define P2 _mm512_permutex2var_epi64
#define IX _mm512_setr_epi64

// Eight elements by part, and an accumulator with low and high halves for each part.
struct K8 {
    Z a[3];
};
struct A8 {
    Z s[6];
    A8() {
        for (auto &x : s) x = ZI;
    }
};

// Load and store eight consecutive elements, broadcast one, and reverse the order.
AI K8 ld8(const void *p) {
    Z x = _mm512_loadu_si512(p), y = _mm512_loadu_si512((Z *)p + 1), z = _mm512_loadu_si512((Z *)p + 2);
    return {{P2(P2(x, IX(0, 3, 6, 9, 12, 15, 0, 0), y), IX(0, 1, 2, 3, 4, 5, 10, 13), z),
             P2(P2(x, IX(1, 4, 7, 10, 13, 0, 0, 0), y), IX(0, 1, 2, 3, 4, 8, 11, 14), z),
             P2(P2(x, IX(2, 5, 8, 11, 14, 0, 0, 0), y), IX(0, 1, 2, 3, 4, 9, 12, 15), z)}};
}
AI void st8(void *p, const K8 &k) {
    _mm512_storeu_si512(p, P2(P2(k.a[0], IX(0, 8, 0, 1, 9, 0, 2, 10), k.a[1]), IX(0, 1, 8, 3, 4, 9, 6, 7), k.a[2]));
    _mm512_storeu_si512((Z *)p + 1,
                        P2(P2(k.a[0], IX(0, 3, 11, 0, 4, 12, 0, 5), k.a[1]), IX(10, 1, 2, 11, 4, 5, 12, 7), k.a[2]));
    _mm512_storeu_si512((Z *)p + 2,
                        P2(P2(k.a[0], IX(13, 0, 6, 14, 0, 7, 15, 0), k.a[1]), IX(0, 13, 2, 3, 14, 5, 6, 15), k.a[2]));
}
AI K8 bc8(const K &k) { return {{BC(k.a[0]), BC(k.a[1]), BC(k.a[2])}}; }
AI K8 rv8(K8 k) {
    Z r = IX(7, 6, 5, 4, 3, 2, 1, 0);
    for (auto &x : k.a) x = _mm512_permutexvar_epi64(r, x);
    return k;
}

// s += a b, for b in K or modulo q.
AI void kmac(A8 &s, const K8 &a, const K8 &b) { kk(s.s, a.a, b.a); }
AI void fmac(A8 &s, const K8 &a, Z b) {
    mac(s.s[0], s.s[1], a.a[0], b);
    mac(s.s[2], s.s[3], a.a[1], b);
    mac(s.s[4], s.s[5], a.a[2], b);
}

// Reduces an accumulator.
AI K8 fin8(const A8 &s) { return {{rdq(s.s[0], s.s[1]), rdq(s.s[2], s.s[3]), rdq(s.s[4], s.s[5])}}; }
AI K8 mul8(const K8 &a, const K8 &b) {
    A8 s;
    kmac(s, a, b);
    return fin8(s);
}
AI Z fm8(Z a, Z b) { return rdq(LO(ZI, a, b), HI(ZI, a, b)); }
AI K8 add8(const K8 &a, const K8 &b) {
    return {{csq(AD(a.a[0], b.a[0])), csq(AD(a.a[1], b.a[1])), csq(AD(a.a[2], b.a[2]))}};
}
AI K8 sub8(const K8 &a, const K8 &b) {
    return {{posq(SB(a.a[0], b.a[0])), posq(SB(a.a[1], b.a[1])), posq(SB(a.a[2], b.a[2]))}};
}

// From signed lanes below 2^62 in size to values below 2^48 + 2^28.
AI Z nr1(Z x) { return fo(AD(x, BC(q << 14))); }
AI K8 nr8(const K8 &a) { return {{nr1(a.a[0]), nr1(a.a[1]), nr1(a.a[2])}}; }

// The sum of the lanes, after at most 680 products.
AI K hsum(const A8 &s) {
    K r;
    for (int c = 0; c < 3; c++) {
        Z l = fo(s.s[2 * c]);
        r.a[c] = red((U)(u64)_mm512_reduce_add_epi64(l) + ((U)(u64)_mm512_reduce_add_epi64(s.s[2 * c + 1]) << 52));
    }
    return r;
}
static K vdot(const K *a, const K *b, int n) {
    A8 s;
    int i = 0;
    for (; i + 8 <= n; i += 8) kmac(s, ld8(a + i), ld8(b + i));
    K r = hsum(s);
    for (; i < n; i++) r += a[i] * b[i];
    return r;
}

// o[i] = s x^i. Writes up to n + 31 entries.
static void vpow(K x, int n, K *o, K s = K(1)) {
    o[0] = s;
    for (int i = 1; i < 8; i++) o[i] = o[i - 1] * x;
    x *= x;
    x *= x;
    x *= x;
    K8 a[4];
    a[0] = ld8(o);
    K8 y = bc8(x);
    a[1] = mul8(a[0], y);
    x *= x;
    y = bc8(x);
    a[2] = mul8(a[0], y);
    a[3] = mul8(a[1], y);
    y = bc8(x * x);
    for (int i = 0;; i += 32) {
        for (int t = 0; t < 4; t++) st8(o + i + 8 * t, a[t]);
        if (i + 32 >= n) break;
        for (int t = 0; t < 4; t++) a[t] = mul8(a[t], y);
    }
}

// o[i] = a[i] s, o[i] += a[i] s, o[-i] += a[i] s and o[i] += a[i].
static void vscale(K *o, const K *a, K s, int n) {
    K8 y = bc8(s);
    int i = 0;
    for (; i + 8 <= n; i += 8) st8(o + i, mul8(ld8(a + i), y));
    for (; i < n; i++) o[i] = a[i] * s;
}
static void vaxpy(K *o, const K *a, K s, int n) {
    K8 y = bc8(s);
    int i = 0;
    for (; i + 8 <= n; i += 8) {
        A8 t;
        K8 z = ld8(o + i);
        t.s[0] = z.a[0];
        t.s[2] = z.a[1];
        t.s[4] = z.a[2];
        kmac(t, ld8(a + i), y);
        st8(o + i, fin8(t));
    }
    for (; i < n; i++) o[i] += a[i] * s;
}
static void vaxpyr(K *o, const K *a, K s, int n) {
    K8 y = bc8(s);
    int i = 0;
    for (; i + 8 <= n; i += 8) {
        A8 t;
        K8 z = ld8(o - i - 7);
        t.s[0] = z.a[0];
        t.s[2] = z.a[1];
        t.s[4] = z.a[2];
        kmac(t, rv8(ld8(a + i)), y);
        st8(o - i - 7, fin8(t));
    }
    for (; i < n; i++) o[-i] += a[i] * s;
}
static void vadd(K *o, const K *a, int n) {
    u64 *x = o->a;
    const u64 *y = a->a;
    int i = 0;
    for (; i + 8 <= 3 * n; i += 8)
        _mm512_storeu_si512(x + i, csq(AD(_mm512_loadu_si512(x + i), _mm512_loadu_si512(y + i))));
    for (; i < 3 * n; i++) x[i] = ad(x[i], y[i]);
}

// The values L_u(x) = (x^n - 1) w^u / (n (x - w^u)) on the subgroup of order n, for several
// (x, n) with one inversion. The inverse of x - w is its adjugate over its norm, which is a cubic
// in w. xn is x^n, and o has room for n + 7 entries.
struct LJ {
    K x, xn;
    int n;
    K *o;
};
static void vlag(const LJ *J, int nj) {
    static Z *tb[82], N_[400], pf[400];
    static u64 in_[82];
    int nv = 0;
    for (int j = 0; j < nj; j++) {
        int n = J[j].n, u = M / n, v = (n + 7) / 8;
        if (!tb[u]) {
            tb[u] = alc<Z>(3 * v);
            for (int i = 0; i < 8 * v; i++)
                for (int e = 0; e < 3; e++) ((u64 *)(tb[u] + 3 * (i / 8) + e))[i % 8] = om[(i % n) * u * (e + 1) % M];
            in_[u] = inv(n);
        }
        const u64 *x = J[j].x.a;
        u64 bc = mu(x[1], x[2]), a2 = mu(x[0], x[0]),
            n0 = ad(sb(mu(a2, x[0]), mu(6, mu(x[0], bc))),
                    ad(mu(2, mu(x[1], mu(x[1], x[1]))), mu(4, mu(x[2], mu(x[2], x[2]))))),
            n1 = sb(mu(6, bc), mu(3, a2)), n2 = mu(3, x[0]);
        for (int i = 0; i < v; i++) {
            Z *t = tb[u] + 3 * i, l = SB(BC(n0 + q), t[2]), h = ZI;
            mac(l, h, t[0], BC(n1));
            mac(l, h, t[1], BC(n2));
            N_[nv++] = rd0(l, h);
        }
    }
    while (nv & 3) N_[nv++] = BC(1);
    Z a[4] = {BC(1), BC(1), BC(1), BC(1)};
    for (int i = 0; i < nv; i += 4)
        for (int t = 0; t < 4; t++) {
            pf[i + t] = a[t];
            a[t] = rd0(LO(ZI, a[t], N_[i + t]), HI(ZI, a[t], N_[i + t]));
        }
    Z b0 = fm8(a[0], a[1]), b1 = fm8(a[2], a[3]), c = fm8(b0, b1);
    u64 *e = (u64 *)&c, p[8], s = 1;
    for (int i = 0; i < 8; i++) p[i] = s, s = mu(s, e[i]);
    s = inv(s);
    for (int i = 7; i >= 0; i--) {
        u64 t = mu(s, p[i]);
        s = mu(s, e[i]);
        p[i] = t;
    }
    c = _mm512_loadu_si512(p);
    Z i0 = fm8(c, b1), i1 = fm8(c, b0), t0 = a[0], t2 = a[2];
    a[0] = fm8(i0, a[1]);
    a[1] = fm8(i0, t0);
    a[2] = fm8(i1, a[3]);
    a[3] = fm8(i1, t2);
    for (int i = nv - 4; i >= 0; i -= 4)
        for (int t = 0; t < 4; t++) {
            pf[i + t] = rd0(LO(ZI, a[t], pf[i + t]), HI(ZI, a[t], pf[i + t]));
            a[t] = rd0(LO(ZI, a[t], N_[i + t]), HI(ZI, a[t], N_[i + t]));
        }
    nv = 0;
    for (int j = 0; j < nj; j++) {
        int n = J[j].n, u = M / n, v = (n + 7) / 8;
        const u64 *x = J[j].x.a;
        K z = (J[j].xn - K(1)).s(in_[u]);
        K8 z0 = bc8(z * K(sb(mu(x[0], x[0]), mu(2, mu(x[1], x[2]))), sb(mu(2, mu(x[2], x[2])), mu(x[0], x[1])),
                          sb(mu(x[1], x[1]), mu(x[0], x[2])))),
           z1 = bc8(z * K(sb(0, ad(x[0], x[0])), x[1], x[2])), z2 = bc8(z);
        for (int i = 0; i < v; i++) {
            Z *t = tb[u] + 3 * i, w = pf[nv++], w1 = rd0(LO(ZI, w, t[0]), HI(ZI, w, t[0])),
              w2 = rd0(LO(ZI, w, t[1]), HI(ZI, w, t[1])), w3 = rd0(LO(ZI, w, t[2]), HI(ZI, w, t[2]));
            A8 s;
            fmac(s, z0, w1);
            fmac(s, z1, w2);
            fmac(s, z2, w3);
            st8(J[j].o + 8 * i, fin8(s));
        }
    }
}

// Keccak-f[1600] on eight states.
typedef u64 W8 __attribute__((vector_size(64)));
__attribute__((optimize("no-schedule-insns"))) static void kf8(Z *s) {
    static const u64 RC[24] = {1ULL,
                               0x8082ULL,
                               0x800000000000808aULL,
                               0x8000000080008000ULL,
                               0x808bULL,
                               0x80000001ULL,
                               0x8000000080008081ULL,
                               0x8000000000008009ULL,
                               0x8aULL,
                               0x88ULL,
                               0x80008009ULL,
                               0x8000000aULL,
                               0x8000808bULL,
                               0x800000000000008bULL,
                               0x8000000000008089ULL,
                               0x8000000000008003ULL,
                               0x8000000000008002ULL,
                               0x8000000000000080ULL,
                               0x800aULL,
                               0x800000008000000aULL,
                               0x8000000080008081ULL,
                               0x8000000000008080ULL,
                               0x80000001ULL,
                               0x8000000080008008ULL};
    static constexpr int R[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                                  25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};
    Z a[25], b[25], c[5], d[5];
#define U25 _Pragma("GCC unroll 25")
    U25 for (int i = 0; i < 25; i++) a[i] = s[i];
    auto rd = [&](Z * a, Z * o, int r) __attribute__((always_inline)) {
        U25 for (int x = 0; x < 5; x++) c[x] = _mm512_ternarylogic_epi64(
            _mm512_ternarylogic_epi64(a[x], a[x + 5], a[x + 10], 0x96), a[x + 15], a[x + 20], 0x96);
        U25 for (int x = 0; x < 5; x++) {
            Z e = _mm512_rol_epi64(c[(x + 1) % 5], 1);
            U25 for (int y = 0; y < 25; y += 5) {
                a[x + y] = _mm512_ternarylogic_epi64(a[x + y], c[(x + 4) % 5], e, 0x96);
                asm("" : "+v"(a[x + y]));
            }
        }
        U25 for (int y = 0; y < 5; y++) {
            U25 for (int x = 0; x < 5; x++) {
                const int i = (x + 3 * y) % 5 + 5 * x;
                W8 v = (W8)a[i];
                d[x] = (Z)(R[i] ? v << R[i] | v >> (64 - R[i]) : v);
            }
            U25 for (int x = 0; x < 5; x++) {
                o[5 * y + x] = _mm512_ternarylogic_epi64(d[x], d[(x + 1) % 5], d[(x + 2) % 5], 0xd2);
                asm("" : "+v"(o[5 * y + x]));
            }
        }
        o[0] = _mm512_xor_si512(o[0], BC(RC[r]));
    };
    for (int r = 0; r < 24; r += 4) {
        rd(a, b, r);
        rd(b, a, r + 1);
        rd(a, b, r + 2);
        rd(b, a, r + 3);
    }
    U25 for (int i = 0; i < 25; i++) s[i] = a[i];
}
