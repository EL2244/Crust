// g++ -O3 -march=native -fno-strict-aliasing indexed_digest.cpp -o indexed_digest && ./indexed_digest
// The indexed digest of Section C at the parameters of Section G: the element map, sums, the witness of an opening, its
// three parts, and the reduction of the two ring equations to one claim about the witness. Checks go to stdout, times
// to stderr.
#include "opening.h"

enum {
    R1 = 9,
    R2 = 26,
    R3 = 19,
    ARITY = 16,
    TOP = 16,
    LOW = 15,
    STAR = -1
}; // ring rows of B, of the tree and of A_3; Split steps
static const i64 RADIX[4] = {255, 257, 255, 257}, HI_RADIX[4] = {64, 64, 63, 13}, D1 = 1280, D2 = 128,
                 P2 = (Q - 1) / D2;
typedef vector<i64> Ints; // integer vectors, 64 coefficients per ring element

// ---- matrices, held as coefficients and as transforms; eight elements are processed at once, one per lane
static u64 psi_pow[2 * DEG];
static int point_exp[DEG];
static Shoup twist[DEG], untwist[DEG];
static void ring_fwd(V *a) {
    for (int i = 1; i < DEG; i++) a[i] = mul(a[i], twist[i]);
    fwd(a, DEG);
} // a(psi^point_exp[k]) in a[k]
static void ring_bwd(V *a) {
    bwd(a, DEG);
    for (int i = 0; i < DEG; i++) a[i] = mul(a[i], untwist[i]);
}
struct Matrix {
    int rows, cols;
    Vec coef, hat; // coef[(r * cols + c) * 64 + i], hat[(k * rows + r) * cols + c]
    void draw(Xof &x, int r, int c) {
        rows = r;
        cols = c;
        coef.resize(r * c * DEG);
        hat.resize(r * c * DEG);
        for (auto &v : coef) v = x.f();
        for (int e = 0; e < r * c; e++) {
            V a[DEG];
            for (int i = 0; i < DEG; i++) a[i] = BC(coef[e * DEG + i]);
            ring_fwd(a);
            for (int k = 0; k < DEG; k++) hat[(size_t)k * r * c + e] = lane(a[k], 0);
        }
    }
};
static Matrix A1, A2, A3, Vm; // Vm has the column for the leading 1 last
static Vec dither0, dither_top[TOP], dither_low[LOW], dither1, dither2;
static u64 products = 0;
// out = M * in + out, on transforms; in[c * 64 + k]
static void mat_mul(const Matrix &M, const V *in, V *out) {
    static V col[4 * R2];
    for (int k = 0; k < DEG; k++) {
        for (int c = 0; c < M.cols; c++) col[c] = in[c * DEG + k];
        int r = 0;
        for (; r + 1 < M.rows; r += 2) {
            const u64 *p = &M.hat[((size_t)k * M.rows + r) * M.cols], *p2 = p + M.cols;
            V lo = out[r * DEG + k], hi = BC(0), lo2 = out[(r + 1) * DEG + k], hi2 = hi;
            for (int c = 0; c < M.cols; c++) {
                V a = BC(p[c]), b = BC(p2[c]);
                lo = LO(lo, a, col[c]);
                hi = HI(hi, a, col[c]);
                lo2 = LO(lo2, b, col[c]);
                hi2 = HI(hi2, b, col[c]);
            }
            out[r * DEG + k] = reduce_wide(lo, hi);
            out[(r + 1) * DEG + k] = reduce_wide(lo2, hi2);
        }
        if (r < M.rows) {
            const u64 *p = &M.hat[((size_t)k * M.rows + r) * M.cols];
            V lo = out[r * DEG + k], hi = BC(0);
            for (int c = 0; c < M.cols; c++) {
                V a = BC(p[c]);
                lo = LO(lo, a, col[c]);
                hi = HI(hi, a, col[c]);
            }
            out[r * DEG + k] = reduce_wide(lo, hi);
        }
    }
    products += (u64)M.rows * M.cols * DEG;
}
static void tree_setup(const Hash &id) {
    u64 psi = root_of_unity(2 * DEG);
    psi_pow[0] = 1;
    for (int i = 1; i < 2 * DEG; i++) psi_pow[i] = mul(psi_pow[i - 1], psi);
    for (int i = 0; i < DEG; i++) {
        twist[i] = shoup(psi_pow[i]);
        untwist[i] = shoup(mul(psi_pow[(2 * DEG - i) % (2 * DEG)], inverse(DEG)));
    }
    V a[DEG] = {};
    a[1] = BC(1);
    ring_fwd(a);
    for (int k = 0; k < DEG; k++)
        for (int e = 0; e < 2 * DEG; e++)
            if (psi_pow[e] == lane(a[k], 0)) point_exp[k] = e;
    Xof x(id, 2);
    A1.draw(x, R2, 3 * R2);
    A2.draw(x, R2, 3 * R2);
    A3.draw(x, R3, 4 * R2);
    Vm.draw(x, R2, 4 * R1 + 1);
    auto draw = [&](Vec &d, int rows) {
        d.resize(rows * DEG);
        for (auto &v : d) v = x.f();
    };
    draw(dither0, R1);
    draw(dither1, R2);
    draw(dither2, R3);
    for (auto &d : dither_top) draw(d, R2);
    for (auto &d : dither_low) draw(d, R2);
}

// ---- digits
static inline V floor_div(V x, i64 d) {
    return HI(BC(0), x, BC(((1ULL << 52) + d - 1) / d));
} // exact for 0 <= x < 2^33 and d < 2^11
static inline V small_mul(V x, i64 d) { return LO(BC(0), x, BC(d)); }
static inline V lift(V x) { return _mm512_mask_add_epi64(x, _mm512_movepi64_mask(x), x, BC(Q)); }
// balanced digits of the centered word: adding half the product of the radices makes them ordinary digits
static inline void balanced(V v, V *d) {
    const i64 half = (RADIX[0] * RADIX[1] * RADIX[2] * RADIX[3] - 1) / 2;
    v = _mm512_mask_sub_epi64(v, _mm512_cmpgt_epu64_mask(v, BC(Q / 2)), v, BC(Q)) + BC(half);
    for (int j = 0; j < 3; j++) {
        V h = floor_div(v, RADIX[j]);
        d[j] = v - small_mul(h, RADIX[j]) - BC(RADIX[j] / 2);
        v = h;
    }
    d[3] = v - BC(RADIX[3] / 2);
}
static inline void dec(V v, i64 delta, V &hi, V &lo) {
    __mmask8 wrap = _mm512_cmpge_epu64_mask(v, BC(Q - delta / 2));
    hi = _mm512_maskz_mov_epi64(~wrap, floor_div(v + BC(delta / 2 - 1), delta));
    lo = _mm512_mask_sub_epi64(v - small_mul(hi, delta), wrap, v, BC(Q));
}

// ---- the digits of eight elements. In every block, digit j of ring element r sits at (j * rows + r) * 64.
struct Digits {
    V leaf[4 * R1 * DEG], xi_low[LOW][3 * R2 * DEG], l_low[LOW][R2 * DEG], xi_top[TOP][3 * R2 * DEG],
        l_top[TOP][R2 * DEG];
    V psi[4 * R2 * DEG], lo[R2 * DEG], eps[R3 * DEG], g[R3 * DEG];
};
static int path(const Slot &s, int level) { return s.word[8] >> (level == 1 ? 4 : 0) & 15; }
// the node of the polynomial whose coefficient i has transform coef(i, index); the result is left in c
template <class F>
static void node(const Matrix &A, int steps, F coef, const Vec *dither, V (*xi)[3 * R2 * DEG], V (*low)[R2 * DEG],
                 V *c) {
    static V hat[3 * R2 * DEG];
    for (int e = 0; e < R2 * DEG; e++) c[e] = coef(steps, e);
    for (int i = steps - 1; i >= 0; i--) {
        for (int r = 0; r < R2; r++) ring_bwd(c + r * DEG);
        for (int e = 0; e < R2 * DEG; e++) {
            V d[4];
            balanced(add(c[e], BC(dither[i][e])), d);
            low[i][e] = d[0];
            for (int j = 0; j < 3; j++) {
                xi[i][j * R2 * DEG + e] = d[j + 1];
                hat[j * R2 * DEG + e] = lift(d[j + 1]);
            }
        }
        for (int r = 0; r < 3 * R2; r++) ring_fwd(hat + r * DEG);
        for (int e = 0; e < R2 * DEG; e++) c[e] = coef(i, e);
        mat_mul(A, hat, c);
    }
}
static void element_map(const Slot *s, Digits &D) {
    static V hat[4 * R2 * DEG], u[R2 * DEG], p2[R2 * DEG], p1[R2 * DEG], t[R3 * DEG], rot[2][ARITY][DEG];
    for (int l = 0; l < 8; l++) {
        static Wide acc;
        memset(&acc, 0, sizeof acc);
        add_columns(s[l], 1, acc);
        Vec y = wrap(acc);
        for (int e = 0; e < ROWS; e++) lane(hat[e], l) = add(y[e], dither0[e]);
    }
    for (int e = 0; e < ROWS; e++) {
        V d[4];
        balanced(hat[e], d);
        for (int j = 0; j < 4; j++) D.leaf[j * ROWS + e] = d[j];
    }
    for (int e = 0; e < 4 * ROWS; e++) hat[e] = lift(D.leaf[e]);
    for (int r = 0; r < 4 * R1; r++) ring_fwd(hat + r * DEG);
    for (int k = 0; k < DEG; k++) hat[4 * ROWS + k] = BC(1);
    memset(u, 0, sizeof u);
    mat_mul(Vm, hat, u);
    // coefficient i of Lambda_z is omega_z^(-i) / 16, with omega_z = X^(8z)
    for (int level = 0; level < 2; level++)
        for (int i = 0; i < ARITY; i++)
            for (int k = 0; k < DEG; k++)
                for (int l = 0; l < 8; l++)
                    lane(rot[level][i][k], l) =
                        mul(psi_pow[(2 * DEG - 8 * path(s[l], level + 1) * i * point_exp[k] % (2 * DEG)) % (2 * DEG)],
                            Q - (Q - 1) / ARITY);
    node(A2, LOW, [&](int i, int e) { return mul(u[e], rot[1][i][e % DEG]); }, dither_low, D.xi_low, D.l_low, p2);
    node(
        A1, TOP,
        [&](int i, int e) {
            return i == 0 ? u[e] : i < ARITY ? mul(p2[e], rot[0][i][e % DEG]) : sub(mul(p2[e], rot[0][0][0]), u[e]);
        },
        dither_top, D.xi_top, D.l_top, p1);
    for (int r = 0; r < R2; r++) ring_bwd(p1 + r * DEG);
    for (int e = 0; e < R2 * DEG; e++) {
        V hi;
        dec(add(p1[e], BC(dither1[e])), D1, hi, D.lo[e]);
        for (int j = 0; j < 4; j++) {
            V h = floor_div(hi, HI_RADIX[j]);
            hat[j * R2 * DEG + e] = D.psi[j * R2 * DEG + e] = hi - small_mul(h, HI_RADIX[j]);
            hi = h;
        }
    }
    for (int r = 0; r < 4 * R2; r++) ring_fwd(hat + r * DEG);
    memset(t, 0, sizeof t);
    mat_mul(A3, hat, t);
    for (int r = 0; r < R3; r++) ring_bwd(t + r * DEG);
    for (int e = 0; e < R3 * DEG; e++) dec(add(t[e], BC(dither2[e])), D2, D.g[e], D.eps[e]);
}

// ---- sums over a multiset. Everything an opening needs is a sum of digits: at the top over all elements, in a lower
// node over the elements under it, in a leaf over its own. These sums are what a prover caches, and they add under
// unions.
struct Sums {
    i64 size = 0, under[ARITY] = {}, in_leaf[ARITY * ARITY] = {};
    Ints psi, lo, eps, g, xi_top[TOP], l_top[TOP], xi_low[ARITY][LOW], l_low[ARITY][LOW], leaf[ARITY * ARITY];
    template <class F> void each(F f) {
        f(psi, 4 * R2);
        f(lo, R2);
        f(eps, R3);
        f(g, R3);
        for (int i = 0; i < TOP; i++) {
            f(xi_top[i], 3 * R2);
            f(l_top[i], R2);
        }
        for (int z = 0; z < ARITY; z++)
            for (int i = 0; i < LOW; i++) {
                f(xi_low[z][i], 3 * R2);
                f(l_low[z][i], R2);
            }
        for (auto &v : leaf) f(v, 4 * R1);
    }
    Sums() {
        each([](Ints &v, int rows) { v.assign(rows * DEG, 0); });
    }
    void add_eight(const Digits &D, const Slot *s) { // faster if the eight share a lower node
        auto in = [&](Ints &v, const V *d, __mmask8 m) {
            for (size_t e = 0; e < v.size(); e++) v[e] += _mm512_mask_reduce_add_epi64(m, d[e]);
        };
        size += 8;
        in(psi, D.psi, 255);
        in(lo, D.lo, 255);
        in(eps, D.eps, 255);
        in(g, D.g, 255);
        for (int i = 0; i < TOP; i++) {
            in(xi_top[i], D.xi_top[i], 255);
            in(l_top[i], D.l_top[i], 255);
        }
        for (int l = 0; l < 8; l++) {
            int z = path(s[l], 1) * ARITY + path(s[l], 2);
            under[z / ARITY]++;
            in_leaf[z]++;
            in(leaf[z], D.leaf, 1 << l);
        }
        for (int z1 = 0; z1 < ARITY; z1++) {
            int m = 0;
            for (int l = 0; l < 8; l++) m |= (path(s[l], 1) == z1) << l;
            if (m)
                for (int i = 0; i < LOW; i++) {
                    in(xi_low[z1][i], D.xi_low[i], m);
                    in(l_low[z1][i], D.l_low[i], m);
                }
        }
    }
    void add_lane(const Digits &D, const Slot &s, int l, i64 m) {
        auto in = [&](Ints &v, const V *d) {
            for (size_t e = 0; e < v.size(); e++) v[e] += m * (i64)lane(d[e], l);
        };
        int z1 = path(s, 1), z = z1 * ARITY + path(s, 2);
        size += m;
        under[z1] += m;
        in_leaf[z] += m;
        in(psi, D.psi);
        in(lo, D.lo);
        in(eps, D.eps);
        in(g, D.g);
        in(leaf[z], D.leaf);
        for (int i = 0; i < TOP; i++) {
            in(xi_top[i], D.xi_top[i]);
            in(l_top[i], D.l_top[i]);
        }
        for (int i = 0; i < LOW; i++) {
            in(xi_low[z1][i], D.xi_low[i]);
            in(l_low[z1][i], D.l_low[i]);
        }
    }
};
struct Digest {
    Ints y;
    i64 size;
};
static i64 floor_mod(i64 a, i64 m) {
    a %= m;
    return a < 0 ? a + m : a;
}
static Digest digest(const Sums &s) {
    Digest d{s.g, s.size};
    for (auto &v : d.y) v = floor_mod(v, P2);
    return d;
}
static Digest combine(const Digest &a, const Digest &b, int sign) {
    Digest d = a;
    d.size += sign * b.size;
    for (size_t e = 0; e < d.y.size(); e++) d.y[e] = floor_mod(a.y[e] + sign * b.y[e], P2);
    return d;
}

// ---- the witness of an opening along (z1, z2), or along * if z1 = STAR
struct Witness {
    int z1, z2;
    i64 nz, n1;
    Ints Psi, E3, L, S1, S2, E;
};
static void add_rotated(Ints &out, const Ints &in, int shift) { // out += X^shift * in
    shift %= 2 * DEG;
    i64 sign = shift < DEG ? 1 : -1;
    shift %= DEG;
    for (size_t r = 0; r < in.size(); r += DEG) {
        for (int i = 0; i < DEG - shift; i++) out[r + i + shift] += sign * in[r + i];
        for (int i = DEG - shift; i < DEG; i++) out[r + i + shift - DEG] -= sign * in[r + i];
    }
}
static Witness witness(const Sums &s, int z1, int z2) {
    Witness w{z1, z2, s.size, 0, s.psi, s.eps, Ints(4 * ROWS), Ints(3 * R2 * DEG), Ints(3 * R2 * DEG), s.lo};
    for (size_t e = 0; e < w.E3.size(); e++) w.E3[e] -= (s.g[e] - floor_mod(s.g[e], P2)) / P2;
    if (z1 == STAR) {
        w.S1 = s.xi_top[0];
        for (auto &l : s.leaf) add_rotated(w.L, l, 0);
        return w;
    }
    for (int i = 0; i < TOP; i++) {
        add_rotated(w.S1, s.xi_top[i], 8 * z1 * i);
        add_rotated(w.E, s.l_top[i], 8 * z1 * (i + 1));
    }
    for (int i = 0; i < LOW; i++) {
        add_rotated(w.S2, s.xi_low[z1][i], 8 * z2 * i);
        add_rotated(w.E, s.l_low[z1][i], 8 * z2 * (i + 1));
    }
    w.L = s.leaf[z1 * ARITY + z2];
    w.nz = s.in_leaf[z1 * ARITY + z2];
    w.n1 = s.under[z1];
    return w;
}

// rho and rho_3, from Lemma 4
static double rho, rho3;
static void radii() {
    auto var = [](double r) { return (r * r - 1) / 12; };
    auto dec_factor = [](vector<double> radices, double d) {
        double c = 1.5 * (d + 1) / (d - 1);
        for (double r : radices) c += 1.5 * (r - 1) / (r + 1);
        return log1p(exp(c) / Q);
    };
    double r1 = ROWS, r2 = R2 * DEG, r3 = R3 * DEG;
    double u = 128 * log(2) + 8 * log(Q) + log(257) + (r1 + (TOP + LOW) * r2) * log(65535. * 65535 / Q) +
               r2 * dec_factor({64, 64, 63, 13}, D1) + r3 * dec_factor({(double)P2}, D2);
    auto bound = [&](vector<std::pair<double, double>> b) {
        double s = 0, s2 = 0, m = 0;
        for (auto [k, v] : b) {
            s += k * v;
            s2 += k * v * v;
            m = std::max(m, v);
        }
        return s + 2 * sqrt(u * s2) + 2 * u * m;
    };
    vector<std::pair<double, double>> leaf, tree = {{r2, (TOP + LOW) * var(RADIX[0]) + var(D1)}},
                                            root = {{r3, var(D2) + var(P2) / P2 / P2}};
    for (int j = 0; j < 4; j++) {
        leaf.push_back({r1, var(RADIX[j])});
        root.push_back({r2, var(HI_RADIX[j])});
    }
    for (int j = 1; j < 4; j++) {
        tree.push_back({r2, TOP * var(RADIX[j])});
        tree.push_back({r2, LOW * var(RADIX[j])});
    }
    rho = sqrt(bound(leaf) + 2 + bound(tree));
    rho3 = sqrt(bound(root)) + sqrt(r3) / (2 * P2);
}
// the two centered norms, computed on doubled vectors over the integers
static double norm_root(const Witness &w, i64 size) {
    u128 s = 0;
    for (size_t e = 0; e < w.Psi.size(); e++) {
        i64 v = 2 * w.Psi[e] - size * (HI_RADIX[e / (R2 * DEG)] - 1);
        s += (__int128)v * v;
    }
    for (i64 v : w.E3) s += (__int128)4 * v * v;
    return sqrt((double)s) / 2;
}
static double norm_path(const Witness &w, i64 size) {
    u128 s = (__int128)4 * (w.nz * w.nz + w.n1 * w.n1);
    for (auto *b : {&w.L, &w.S1, &w.S2})
        for (i64 v : *b) s += (__int128)4 * v * v;
    for (i64 v : w.E) s += (__int128)(2 * v - size) * (2 * v - size);
    return sqrt((double)s) / 2;
}

// ---- the witness in bits, every variable at its worst-case range
static size_t packed_bits(const Witness &w, bool &fits) {
    size_t bits = 0;
    fits = true;
    auto block = [&](const i64 *v, size_t n, i64 low,
                     i64 high) { // n values, each a sum of up to CAP terms from [low, high]
        int width = 64 - __builtin_clzll((high - low) * CAP);
        for (size_t e = 0; e < n; e++) fits &= v[e] >= low * (i64)CAP && v[e] <= high * (i64)CAP;
        bits += n * width;
    };
    for (int j = 0; j < 4; j++) {
        block(&w.Psi[j * R2 * DEG], R2 * DEG, 0, HI_RADIX[j] - 1);
        block(&w.L[j * ROWS], ROWS, -RADIX[j] / 2, RADIX[j] / 2);
    }
    block(w.E3.data(), R3 * DEG, -D2 / 2 - 1, D2 / 2);
    for (int j = 1; j < 4; j++) {
        block(&w.S1[(j - 1) * R2 * DEG], R2 * DEG, -TOP * (RADIX[j] / 2), TOP * (RADIX[j] / 2));
        block(&w.S2[(j - 1) * R2 * DEG], R2 * DEG, -LOW * (RADIX[j] / 2), LOW * (RADIX[j] / 2));
    }
    i64 e = (TOP + LOW) * (RADIX[0] / 2) + D1 / 2;
    block(w.E.data(), R2 * DEG, -e, e);
    block(&w.nz, 1, 0, 1);
    block(&w.n1, 1, 0, 1);
    return bits + R3 * DEG * 25 + 14; // and the digest itself
}

// ---- the two ring equations as one claim. Rows are combined with powers of gamma, the quotient by X^64 + 1 is sent,
// the equation is evaluated at xi, and a sumcheck over the columns leaves one claim about the matrices and one about
// the witness.
enum { COLS = 512 };
struct Column {
    const i64 *w;
    vector<K> a;
}; // a ring element of the witness, and its coefficient, a polynomial over K
static vector<Column> columns(const Witness &w, const Digest &d, const vector<K> &gp, Ints &scalars) {
    vector<Column> col;
    auto mono = [&](vector<K> &a, int shift, const K &k) {
        shift %= 2 * DEG;
        a[shift % DEG] = shift < DEG ? a[shift % DEG] + k : a[shift % DEG] - k;
    };
    auto from = [&](const Matrix &M, int c, int row0) {
        vector<K> a(DEG);
        for (int i = 0; i < DEG; i += 8) {
            VK s;
            for (int j = 0; j < 4; j++) {
                V lo = BC(0), hi = lo;
                for (int r = 0; r < M.rows; r++) {
                    V m = _mm512_loadu_si512(&M.coef[(r * M.cols + c) * DEG + i]), g = BC(gp[row0 + r].c[j]);
                    lo = LO(lo, m, g);
                    hi = HI(hi, m, g);
                }
                s.c[j] = reduce_wide(lo, hi);
            }
            for (int l = 0; l < 8; l++) a[i + l] = get(&s, l);
        }
        return a;
    };
    auto vec = [&](const Vec &v, int row0, int shift, vector<K> &a, bool minus) { // a += X^shift * sum_r gamma^r v_r
        for (size_t e = 0; e < v.size(); e++)
            mono(a, shift + e % DEG + (minus ? DEG : 0), scale(gp[row0 + e / DEG], v[e]));
    };
    const int T =
        R3; // rows 0 to 18: A_3 Psi + sigma delta'' - E_3 - Delta_2 y; rows 19 to 44: the path, right minus left
    u64 G = 1;
    for (int j = 0; j < 4; G = mul(G, HI_RADIX[j++]))
        for (int r = 0; r < R2; r++) {
            col.push_back({&w.Psi[(j * R2 + r) * DEG], from(A3, j * R2 + r, 0)});
            mono(col.back().a, DEG, scale(gp[T + r], mul(G, D1)));
        }
    for (int r = 0; r < R3; r++) {
        col.push_back({&w.E3[r * DEG], vector<K>(DEG, K0)});
        mono(col.back().a, DEG, gp[r]);
        col.push_back({&d.y[r * DEG], vector<K>(DEG, K0)});
        mono(col.back().a, DEG, scale(gp[r], (u64)D2));
    }
    for (int c = 0; c < 4 * R1; c++) col.push_back({&w.L[c * DEG], from(Vm, c, T)});
    for (int level = 1; level <= 2; level++) {
        G = RADIX[0];
        for (int j = 0; j < 3; G = mul(G, RADIX[++j]))
            for (int r = 0; r < R2; r++) {
                col.push_back(
                    {&(level == 1 ? w.S1 : w.S2)[(j * R2 + r) * DEG], from(level == 1 ? A1 : A2, j * R2 + r, T)});
                if (w.z1 != STAR) mono(col.back().a, DEG + 8 * (level == 1 ? w.z1 : w.z2), scale(gp[T + r], G));
            }
    }
    for (int r = 0; r < R2; r++) {
        col.push_back({&w.E[r * DEG], vector<K>(DEG, K0)});
        mono(col.back().a, DEG, gp[T + r]);
    }
    scalars.assign(3 * DEG, 0);
    scalars[0] = w.nz;
    scalars[DEG] = d.size;
    scalars[2 * DEG] = w.n1;
    col.push_back({&scalars[0], from(Vm, 4 * R1, T)});
    vector<K> a(DEG, K0), b(DEG, K0);
    vec(dither2, 0, 0, a, false);
    vec(dither1, T, 0, a, false);
    if (w.z1 != STAR) {
        for (int i = 0; i < TOP; i++) vec(dither_top[i], T, 8 * w.z1 * (i + 1), a, false);
        for (int i = 0; i < LOW; i++) vec(dither_low[i], T, 8 * w.z2 * (i + 1), b, false);
    }
    col.push_back({&scalars[DEG], a});
    col.push_back({&scalars[2 * DEG], b});
    return col;
}
static void evaluate(const vector<Column> &col, const vector<K> &xp, VK *A, VK *W) {
    memset(A, 0, COLS * sizeof(K));
    memset(W, 0, COLS * sizeof(K));
    for (size_t c = 0; c < col.size(); c++) {
        K a = K0, v = K0;
        for (int i = 0; i < DEG; i++) {
            a = a + col[c].a[i] * xp[i];
            v = v + scale(xp[i], from_int(col[c].w[i]));
        }
        put(A, c, a);
        put(W, c, v);
    }
}
static double tree_ms;
static size_t tree_bytes;
static u64 tree_products;
static int ring_equations(const Witness &w, const Digest &d) {
    static VK A[COLS / 8], W[COLS / 8], C[COLS / 8];
    Transcript t(network);
    t.absorb("tree", 4);
    t.absorb(d.y.data(), 8 * d.y.size());
    for (auto *b : {&w.Psi, &w.E3, &w.L, &w.S1, &w.S2, &w.E}) t.absorb(b->data(), 8 * b->size());
    i64 head[5] = {w.z1, w.z2, w.nz, w.n1, d.size};
    t.absorb(head, sizeof head);
    Hash start = t.state;
    Ints scalars;
    Point r;
    double a0 = now();
    vector<K> gp = powers(t.coin(), R3 + R2), quotient(DEG - 1);
    vector<Column> col = columns(w, d, gp, scalars);
    V lo[DEG][4] = {}; // coefficient 64 + i of the unreduced sum, eight columns at a time
    for (size_t c0 = 0; c0 < col.size(); c0 += 8) {
        VK a[DEG] = {};
        V v[DEG] = {};
        for (size_t c = c0; c < std::min(c0 + 8, col.size()); c++)
            for (int i = 0; i < DEG; i++) {
                put(a + i, c - c0, col[c].a[i]);
                lane(v[i], c - c0) = from_int(col[c].w[i]);
            }
        for (int i = 0; i < DEG - 1; i++)
            for (int j = 0; j < 4; j++) {
                V l = BC(0), h = l;
                for (int k = i + 1; k < DEG; k++) {
                    l = LO(l, a[k].c[j], v[DEG + i - k]);
                    h = HI(h, a[k].c[j], v[DEG + i - k]);
                }
                lo[i][j] = add(lo[i][j], reduce_wide(l, h));
            }
    }
    for (int i = 0; i < DEG - 1; i++) quotient[i] = total(VK{{lo[i][0], lo[i][1], lo[i][2], lo[i][3]}});
    t.send(quotient.data(), DEG - 1);
    vector<K> xp = powers(t.coin(), DEG + 1);
    auto target = [&] {
        K v = K0;
        for (int i = 0; i < DEG - 1; i++) v = v + xp[i] * quotient[i];
        return v * (xp[DEG] + K1);
    };
    K claim = target();
    evaluate(col, xp, A, W);
    prove_rounds<K>(t, A, W, nullptr, COLS, 1, claim, r);
    send_ends(t, get(A, 0), get(W, 0), claim, K1, aims(32, 32), aims(33, 33));
    tree_ms = now() - a0;
    tree_bytes = t.bytes();

    t.rewind(start);
    r.clear();
    k_products = 0;
    t.coin();
    t.receive(quotient.data(), DEG - 1);
    xp = powers(t.coin(), DEG + 1);
    claim = target();
    K f[2];
    verify_rounds(t, 9, 2, claim, r);
    t.receive(f, 2);
    if (t.bad || t.at != t.data.size()) return -30;
    NEED(same(claim, f[0] * f[1]), 31);
    tree_products = k_products;
    evaluate(col, xp, A, W);
    eq_table(C, r.data(), 9);
    NEED(same(dot(A, C, COLS), f[0]), 32); // deferred: the claim about the matrices and dithers
    NEED(same(dot(W, C, COLS), f[1]), 33); // a claim about the witness
    return 1;
}

// ---- an opening: 1 if it is accepted. For a point opening, slot 0 holds x and the output is l.mult[0].
static int check(const Digest &d, const Witness &w, const List &l) {
    bool full = w.z1 == STAR, fits;
    double nu = full ? d.size : CAP;
    if (w.Psi.size() != 4 * R2 * DEG || w.E3.size() != R3 * DEG || w.L.size() != 4 * ROWS ||
        w.S1.size() != 3 * R2 * DEG || w.S2.size() != 3 * R2 * DEG || w.E.size() != R2 * DEG ||
        d.y.size() != R3 * DEG || l.slot.empty() || l.mult.size() != l.slot.size())
        return -39;
    if (!full && (w.z1 < 0 || w.z1 >= ARITY || w.z2 < 0 || w.z2 >= ARITY)) return -39;
    packed_bits(w, fits);
    for (i64 v : d.y) fits &= v >= 0 && v < P2;
    NEED(fits && d.size >= 0 && d.size <= (i64)CAP, 40);
    NEED(norm_root(w, d.size) <= nu * rho3 + sqrt(R3 * DEG), 41);
    NEED(norm_path(w, d.size) <= nu * rho, 42);
    if (w.nz > d.size ||
        (full && (w.nz != d.size || w.n1 || std::any_of(w.S2.begin(), w.S2.end(), [](i64 v) { return v; }))))
        return -43;
    if (!full) {
        NEED(path(l.slot[0], 1) == w.z1 && path(l.slot[0], 2) == w.z2, 44);
        for (size_t i = 1; i < l.slot.size(); i++)
            NEED(!l.mult[i] || !same(slot_value(l.slot[i], 0), slot_value(l.slot[0], 0)), 45);
        NEED(l.slot[0].word[8] < Q, 46); // Lemma 5: the word that gives the path is reduced
    }
    int ok = ring_equations(w, d);
    if (ok != 1) return ok;
    Vec leaf(ROWS);
    for (int e = 0; e < ROWS; e++) {
        u64 v = 0, G = 1;
        for (int j = 0; j < 4; G = mul(G, RADIX[j++])) v = add(v, mul(G, from_int(w.L[j * ROWS + e])));
        leaf[e] = sub(v, mul(w.nz, dither0[e]));
    }
    return open_list(l, leaf, w.nz);
}

static Digits D;
static double worst_path, worst_root;
static void add_all(Sums &s, const vector<Slot> &set, size_t from, size_t to, bool norms = false) {
    vector<Slot> x(set.begin() + from, set.begin() + to);
    std::sort(x.begin(), x.end(), [](const Slot &a, const Slot &b) { return path(a, 1) < path(b, 1); });
    for (size_t i = 0; i < x.size(); i += 8) {
        element_map(&x[i], D);
        s.add_eight(D, &x[i]);
        if (norms)
            for (int l = 0; l < 8; l++) { // one element's witness along its own path, where both nodes contribute
                Sums *one = new Sums;
                one->add_lane(D, x[i + l], l, 1);
                Witness w = witness(*one, path(x[i + l], 1), path(x[i + l], 2));
                worst_path = std::max(worst_path, norm_path(w, 1) / rho);
                worst_root = std::max(worst_root, norm_root(w, 1) / rho3);
                delete one;
            }
    }
}
// the list for a point opening at x: slot 0 holds x, then the other survivors, padded to a power of two
static List survivors(const Slot &x, const vector<Slot> &set, size_t from, size_t to, size_t pad) {
    List l{{x}, {0}};
    for (size_t i = from; i < to; i++) {
        if (!memcmp(set[i].word, x.word, 32))
            l.mult[0]++;
        else if (path(set[i], 1) == path(x, 1) && path(set[i], 2) == path(x, 2)) {
            l.slot.push_back(set[i]);
            l.mult.push_back(1);
        }
    }
    while (l.slot.size() < pad) {
        l.slot.push_back(x);
        l.mult.push_back(0);
    }
    return l;
}

int main() {
    ntt_init(2 * LEN_H);
    Hash id = blake3("id", 2);
    table_setup(id);
    tree_setup(id);
    radii();
    Xof r(id, 1);
    const size_t n = CAP;
    vector<Slot> set = random_slots(r, n + 8);
    Sums *left = new Sums, *right = new Sums, *all = new Sums, *few = new Sums;
    products = 0;
    element_map(&set[0], D);
    size_t singleton = 32 * (ROWS + (TOP + LOW + 1) * R2 * DEG + R3 * DEG) + 8 * sizeof(Slot);
    printf("digest %d bytes; log2 of 2 n rho %.2f, of 2 n rho_3 + 2 sqrt(r_3) %.2f\n", (R3 * DEG * 25 + 14 + 7) / 8,
           log2(2 * n * rho), log2(2 * n * rho3 + 2 * sqrt(R3 * DEG)));
    printf("one element: %.2e products in the matrices; digits %zu bits, %.0f calls\n", (double)products, singleton,
           singleton / 14000.);
    double best = 1e9;
    for (int i = 0; i < 20; i++) {
        double a = now();
        element_map(&set[8 * i], D);
        best = std::min(best, now() - a);
    }
    fprintf(stderr, "g(x) from the polynomial values: %.2f ms per element\n", best / 8);
    double a = now();
    add_all(*all, set, 0, n);
    fprintf(stderr, "sums over 2^13 elements from their polynomial values: %.1f s\n", (now() - a) / 1e3);
    add_all(*left, set, 0, n / 2);
    add_all(*right, set, n / 2, n);
    add_all(*few, set, 0, 256, true);
    size_t entries = 0;
    all->each([&](Ints &v, int) { entries += v.size(); });
    printf("cached sums: %zu entries, %.1f MB at 32 bits (40 for g)\n", entries, (entries * 4 + R3 * DEG) / 1e6);
    printf("largest norm of 256 single elements, over rho %.3f, over rho_3 %.3f\n", worst_path, worst_root);
    Digest d = digest(*all), dl = digest(*left), dr = digest(*right);
    printf("digest of a union equals the sum of the digests: %d\n", combine(dl, dr, 1).y == d.y);
    printf("fullest leaf: %lld elements\n", (long long)*std::max_element(all->in_leaf, all->in_leaf + ARITY * ARITY));

    auto at = [&](const Sums &s, const Slot &x) { return witness(s, path(x, 1), path(x, 2)); };
    auto line = [&](const char *name, int ok) { printf("%-60s %4d\n", name, ok); };
    {
        List l = survivors(set[0], set, 0, n, 128);
        Witness w = at(*all, set[0]);
        bool fits;
        size_t bits = packed_bits(w, fits);
        double tw = 1e9, tt = 1e9, tl = 1e9;
        int ok = 0;
        for (int i = 0; i < 5; i++) {
            a = now();
            w = at(*all, set[0]);
            tw = std::min(tw, now() - a);
            ok = check(d, w, l);
            tt = std::min(tt, tree_ms);
            tl = std::min(tl, took.columns + took.pass + took.table + took.windows + took.sums + took.values);
        }
        fprintf(
            stderr,
            "point opening on 128 slots, prover in ms: witness from cached sums %.2f, ring equations %.1f, leaf %.0f; total %.0f\n",
            tw, tt, tl, tw + tt + tl);
        size_t leaf_bytes = counted.bytes_table + counted.bytes_values;
        printf(
            "witness without slots %zu bits, %.1f calls; messages: tree %zu bytes, leaf of 128 slots %zu bytes; deferred claim on the tree %d bytes\n",
            bits, bits / 14000., tree_bytes, leaf_bytes, (2 + 9 + 1) * 16 + 1);
        printf("verifier's products in K: tree %llu, leaf %llu\n", (unsigned long long)tree_products,
               (unsigned long long)counted.products);
        printf("norms at 2^13 honest elements, over their bounds: path %.4f, root %.4f\n", norm_path(w, n) / (n * rho),
               norm_root(w, n) / (n * rho3));
        for (size_t c : {(size_t)80, (size_t)128})
            printf("%zu slots: %.1f calls\n", c, (bits + 2062 * c + 8 * (tree_bytes + leaf_bytes)) / 14000.);
        line("member (accept), multiplicity 1", ok * l.mult[0]);
        List m = l;
        m.mult[0] = 0;
        line("member claimed absent (reject)", check(d, w, m));
        Witness v = w;
        v.nz--;
        line("  with the leaf count lowered (reject)", check(d, v, m));
        element_map(&set[0], D);
        Sums *x = new Sums;
        x->add_lane(D, set[0], 0, 1);
        Witness one = at(*x, set[0]);
        for (size_t e = 0; e < v.L.size(); e++) v.L[e] -= one.L[e];
        line("  with its digits removed from the leaf (reject)", check(d, v, m));
        for (size_t e = 0; e < v.S2.size(); e++) {
            v.S2[e] -= one.S2[e];
            v.S1[e] -= one.S1[e];
        }
        line("  and from both nodes (reject)", check(d, v, m));
        aim = bit(33);
        line("  the same, end values solved (reject)", check(d, v, m));
        aim = 0;
        v = witness(*all, w.z1, w.z2 ^ 1);
        line("member opened along another path (reject)", check(d, v, m));
        v = w;
        v.E.push_back(n / 2);
        line("a witness with one entry more (reject)", check(d, v, l));
        v.E.resize(DEG);
        line("a witness cut short (reject)", check(d, v, l));
        line("an empty list (reject)", check(d, w, List{}));
    }
    {
        List l = survivors(set[n], set, 0, n, 128);
        int ok = check(d, at(*all, set[n]), l);
        line("non-member (accept), multiplicity 0", ok + l.mult[0]);
        l.mult[0] = 1;
        l.mult[1] = 0;
        line("non-member claimed present (reject)", check(d, at(*all, set[n]), l));
    }
    {
        List l{vector<Slot>(set.begin(), set.begin() + n), vector<i64>(n, 1)};
        Witness w = witness(*all, STAR, 0);
        line("full opening of 2^13 elements (accept)", check(d, w, l));
        size_t bytes = tree_bytes + counted.bytes_table + counted.bytes_values;
        bool fits;
        printf("  messages %zu bytes; 2^13 slots: %.0f calls\n", bytes,
               (packed_bits(w, fits) + 2062 * n + 8 * bytes) / 14000.);
        l.slot.resize(n / 2);
        l.mult.resize(n / 2);
        line("quotient by a subset, opened fully (accept)", check(combine(d, dr, -1), witness(*left, STAR, 0), l));
        Sums *other = new Sums(*right);
        element_map(&set[n - 8], D);
        other->add_lane(D, set[n - 1], 7, -1);
        element_map(&set[n], D);
        other->add_lane(D, set[n], 0, 1);
        line("quotient not contained, the list of the rest (reject)",
             check(combine(d, digest(*other), -1), witness(*left, STAR, 0), l));
    }
    {
        Sums *copies = new Sums;
        element_map(&set[0], D);
        copies->add_lane(D, set[0], 0, n);
        List l = survivors(set[0], set, 0, 0, 128);
        l.mult[0] = n;
        Witness w = at(*copies, set[0]);
        line("2^13 copies of one element (accept)", check(digest(*copies), w, l));
        printf("  norms over their bounds: path %.3f, root %.3f\n", norm_path(w, n) / (n * rho),
               norm_root(w, n) / (n * rho3 + sqrt(R3 * DEG)));
    }
    {
        vector<Slot> aimed; // elements aimed at the leaf of set[n]
        for (auto &s : set)
            if (path(s, 1) == path(set[n], 1) && path(s, 2) == path(set[n], 2) && memcmp(s.word, set[n].word, 32))
                aimed.push_back(s);
        while (aimed.size() < 64)
            for (auto &s : random_slots(r, 8))
                if (path(s, 1) == path(set[n], 1) && path(s, 2) == path(set[n], 2)) aimed.push_back(s);
        aimed.resize(64);
        Sums *s = new Sums;
        for (int i = 0; i < 64; i += 8) {
            element_map(&aimed[i], D);
            for (int l = 0; l < 8; l++) s->add_lane(D, aimed[i + l], l, n / 64);
        }
        List l = survivors(set[n], aimed, 0, 64, 128);
        for (int i = 1; i <= 64; i++) l.mult[i] = n / 64;
        line("mass 2^13 in one leaf, 64 elements; non-member (accept)", check(digest(*s), at(*s, set[n]), l));
    }

    // Each forgery shows a member absent. The columns: all checks, and then with the listed checks left out one after
    // another.
    printf("a member shown absent\n");
    auto forge = [&](const char *name, std::initializer_list<int> ks, const Witness &w, const List &l) {
        printf("%-60s %4d", name, check(d, w, l));
        for (int k : ks) {
            off |= bit(k);
            printf(" %4d", check(d, w, l));
        }
        printf("\n");
        off = aim = 0;
    };
    auto leaf_of = [&](Slot first, int z1, int z2,
                       const Slot *skip) { // slot 0 with multiplicity 0, then the elements of a leaf
        List l{{first}, {0}};
        for (size_t i = 0; i < n; i++)
            if (path(set[i], 1) == z1 && path(set[i], 2) == z2 && &set[i] != skip) {
                l.slot.push_back(set[i]);
                l.mult.push_back(1);
            }
        l.slot.resize(128, set[n]);
        l.mult.resize(128, 0);
        return l;
    };
    {
        const Slot &x = set[0];
        int z1 = path(x, 1), z2 = path(x, 2);
        Sums *rest = new Sums(*all);
        element_map(&set[0], D);
        rest->add_lane(D, x, 0, -1);
        List l = leaf_of(x, z1, z2, &x);
        Witness v = at(*rest, x);
        for (int k = 31; k <= 33; k++) {
            aim = bit(k);
            forge("  the witness of the set without it", {k}, v, l);
        }
        Witness w = at(*all, x), one = w; // the leaf loses x, and E makes up the difference V (1, digits of x)
        static V hat[4 * R2 * DEG], u[R2 * DEG];
        for (int e = 0; e < 4 * ROWS; e++) {
            one.L[e] -= lane(D.leaf[e], 0);
            hat[e] = lift(D.leaf[e]);
        }
        for (int c = 0; c < 4 * R1; c++) ring_fwd(hat + c * DEG);
        for (int k = 0; k < DEG; k++) hat[4 * ROWS + k] = BC(1);
        mat_mul(Vm, hat, u);
        for (int c = 0; c < R2; c++) ring_bwd(u + c * DEG);
        for (int e = 0; e < R2 * DEG; e++) one.E[e] -= lane(u[e], 0);
        one.nz--;
        forge("  a long E", {40, 42}, one, l);
        element_map(&set[n], D);
        rest->add_lane(D, set[n], 0, 1); // another set of the same size
        v = at(*rest, x);
        Digest e = digest(*rest);
        for (size_t i = 0; i < v.E3.size(); i++) v.E3[i] += D2 * (e.y[i] - d.y[i]);
        if (path(set[n], 1) == z1 && path(set[n], 2) == z2) return puts("same leaf"), 1;
        forge("  another set's witness, with a long E_3", {40, 41}, v, l);
        forge("  another path", {44}, witness(*all, z1, z2 ^ 1), leaf_of(x, z1, z2 ^ 1, nullptr));
        forge("  listed in another slot", {45}, w, leaf_of(x, z1, z2, nullptr));
    }
    for (size_t i = 0; i < 8 * n; i++)
        if (set[i / 8].word[i % 8] < (1ULL << 32) - Q) {
            Slot x = set[i / 8];
            x.word[i % 8] += Q;
            forge("  the same, with q added to a word of x in slot 0", {45}, at(*all, x),
                  leaf_of(x, path(x, 1), path(x, 2), nullptr));
            break;
        }
    for (size_t i = 0; i < n; i++)
        if (set[i].word[8] < (1ULL << 32) - Q) {
            Slot x = set[i];
            x.word[8] += Q;
            forge("  q added to the word that gives the path", {46}, at(*all, x),
                  leaf_of(x, path(x, 1), path(x, 2), nullptr));
            break;
        }
}
