// Prover and verifier for "B sum_i m_i phi(slot i) = y and y_ij = h_j(x_i)" on 2^lg slots.
// The list is in the clear: where a proof system would open a commitment to the slots' bits, the verifier reads the
// list.
#pragma once
#include "table.h"
#include "sumcheck.h"
struct List {
    vector<Slot> slot;
    vector<i64> mult;
};
struct Times {
    double columns, pass, table, windows, sums, values;
} took;
struct Counts {
    size_t bytes_table, bytes_values;
    u64 products;
    int rounds;
    double pass;
} counted;
// For the tests. Bit k of 'off' leaves out check -k. Bit k of 'aim' makes the prover carry a false claim as far as
// check -k, by solving for the end values of the sumchecks before it. For check -12 it proves the values at the
// elements of 'other_x'. The messages lose their last 'cut' words on the way, or gain words if it is negative.
static u64 off = 0, aim = 0;
static int cut = 0;
static const List *other_x;
static constexpr u64 bit(int k) { return 1ULL << k; }
static bool aims(int lo, int hi) { return aim >> lo & (bit(hi - lo + 1) - 1); }
#define NEED(ok, k)                                  \
    do {                                             \
        if (!(ok) && !(off >> (k) & 1)) return -(k); \
    } while (0)
enum { LOG_COL = 17 };

static Hash statement(const List &l, const Vec &y) {
    Transcript t(network);
    t.absorb("list", 4);
    t.absorb(l.slot.data(), l.slot.size() * sizeof(Slot));
    t.absorb(l.mult.data(), 8 * l.mult.size());
    t.absorb(y.data(), 8 * y.size());
    return t.state;
}
static vector<K> powers(const K &x, int n) {
    vector<K> p(n, K1);
    for (int i = 1; i < n; i++) p[i] = p[i - 1] * x;
    return p;
}
// the pass over the string: T[c] = sum_r gamma^r B_(r,c)(xi)
static void string_pass(const vector<K> &gp, const vector<K> &xp, VK *T) {
    static VK *w = alloc<VK>(ROWS / 8);
    for (int r = 0; r < RING_ROWS; r++)
        for (int i = 0; i < DEG; i++) put(w, r * DEG + i, gp[r] * xp[i]);
    for (size_t c = 0; c < COLUMNS; c++) {
        V lo[4], hi[4];
        for (int j = 0; j < 4; j++) lo[j] = hi[j] = BC(0);
        for (int i = 0; i < ROWS / 8; i++) {
            V b = _mm512_cvtepu32_epi64(_mm256_load_si256((const __m256i *)(B + c * ROWS + 8 * i)));
            for (int j = 0; j < 4; j++) {
                lo[j] = LO(lo[j], b, w[i].c[j]);
                hi[j] = HI(hi[j], b, w[i].c[j]);
            }
        }
        for (int j = 0; j < 4; j++)
            lane(T[c / 8].c[j], c % 8) = (u64)_mm512_reduce_add_epi64(reduce_wide(lo[j], hi[j])) % Q;
    }
}
// the sixteen factors, one per bit of a window, of xi^(low 6 bits) * eq(r, high 10 bits)
static void window_factors(const vector<K> &xp, const Point &r, K *v0, K *v1) {
    for (int k = 0; k < 16; k++) {
        v1[k] = k < 6 ? xp[1 << k] : r[7 + 15 - k];
        v0[k] = k < 6 ? K1 : K1 - v1[k];
    }
}
template <class X>
static void send_ends(Transcript &t, X a, X b, const X &claim, const K &weight, bool solve_a, bool solve_b) {
    if (solve_a) a = claim * inverse(b * weight);
    if (solve_b) b = claim * inverse(a * weight);
    X m[2] = {a, b};
    t.send(m, 2);
}
template <class X> static X last(Transcript &t, int back) {
    X x;
    size_t n = sizeof x / 8;
    for (size_t i = 0; i < n; i++) ((u64 *)&x)[i] = t.data[t.data.size() - back * n + i];
    return x;
}

// ---- the tables
static void prove_tables(Transcript &t, const List &l, const Vec &y) {
    size_t n = l.slot.size(), N0 = WINDOWS * n;
    int lg = __builtin_ctzll(n);
    double a0 = now();
    static Wide acc;
    add_list(l.slot, l.mult, acc);
    double a1 = now();
    vector<K> gp = powers(t.coin(), RING_ROWS), quotient(DEG - 1, K0), ys(DEG, K0);
    for (int r = 0; r < RING_ROWS; r++)
        for (int i = 0; i < DEG; i++) {
            if (i < DEG - 1) quotient[i] = quotient[i] + scale(gp[r], acc.c[r][DEG + i] % Q);
            ys[i] = ys[i] + scale(gp[r], y[r * DEG + i]);
        }
    t.send(quotient.data(), DEG - 1);
    vector<K> xp = powers(t.coin(), DEG + 1);
    K claim = K0;
    for (int i = 0; i < DEG; i++) claim = claim + xp[i] * (i < DEG - 1 ? ys[i] + quotient[i] * (xp[DEG] + K1) : ys[i]);
    static VK *T = alloc<VK>(COLUMNS / 8), *Lam = alloc<VK>(COLUMNS / 8);
    string_pass(gp, xp, T);
    double a2 = now();
    memset(Lam, 0, COLUMNS * sizeof(K));
    for (size_t i = 0; i < n; i++)
        for (int a = 0; a < WINDOWS; a++) {
            int v = window(l.slot[i], a);
            size_t c = a * 1024 + (v >> 6);
            put(Lam, c, get(Lam, c) + (l.mult[i] == 1 ? xp[v & 63] : scale(xp[v & 63], from_int(l.mult[i]))));
        }
    Point r, s;
    prove_rounds<K>(t, T, Lam, nullptr, COLUMNS, 1, claim, r);
    send_ends(t, get(T, 0), get(Lam, 0), claim, K1, aims(2, 2), aims(3, 5));
    claim = last<K>(t, 1);
    double a3 = now();
    // a product of sixteen factors per window, in four layers. The factors depend only on the window's value, so each
    // layer is tabulated on the M values that can occur, and 'where' maps the pair (window a, slot i) to its value.
    size_t M = std::min<size_t>(65536, N0);
    vector<u16> value(M), where(N0);
    for (size_t i = 0; i < n; i++)
        for (int a = 0; a < WINDOWS; a++) where[a * n + i] = window(l.slot[i], a);
    for (size_t v = 0; v < M; v++) value[v] = M == 65536 ? v : where[v];
    if (M < 65536)
        for (size_t v = 0; v < M; v++) where[v] = v;
    static VK *layer[4] = {alloc<VK>(1 << 14), alloc<VK>(1 << 15), alloc<VK>(1 << 16), alloc<VK>(1 << 17)},
              *Ct = alloc<VK>(1 << 16);
    static VK *C = alloc<VK>(WINDOWS * CAP / 8), *GA = alloc<VK>(WINDOWS * CAP / 8), *GB = alloc<VK>(WINDOWS * CAP / 8);
    K v0[16], v1[16];
    window_factors(xp, r, v0, v1);
    for (int k = 0; k < 16; k++) {
        VK x = broadcast(v0[k]), z = broadcast(v1[k]);
        for (size_t i = 0; i < M / 8; i++) {
            __mmask8 m = _mm_test_epi16_mask(_mm_loadu_si128((__m128i *)&value[8 * i]), _mm_set1_epi16(1 << k));
            for (int c = 0; c < 4; c++) layer[3][k * M / 8 + i].c[c] = _mm512_mask_blend_epi64(m, x.c[c], z.c[c]);
        }
    }
    for (int j = 2; j >= 0; j--) {
        size_t m = (M << (j + 1)) / 8;
        for (size_t i = 0; i < m; i++) layer[j][i] = layer[j + 1][i] * layer[j + 1][i + m];
    }
    vector<K> ea = eq_small(r.data(), 7);
    for (int a = 0; a < WINDOWS; a++)
        for (size_t i = 0; i < n; i += 8) {
            V m;
            for (int u = 0; u < 8; u++) lane(m, u) = from_int(l.mult[i + u]);
            C[(a * n + i) / 8] = scale(broadcast(ea[a]), m);
        }
    vector<K> hist(M), pa(M), pb(M);
    for (int j = 0; j < 4; j++) {
        size_t m = M << j;
        VK *A = layer[j], *Bt = layer[j] + m / 8;
        r.clear();
        if (j) {
            eq_table(C, s.data() + j, 7 + lg);
            std::fill(hist.begin(), hist.end(), K0);
            for (size_t i = 0; i < N0; i++) hist[where[i]] = hist[where[i]] + get(C, i);
            for (size_t v = 0; v < M; v++) put(Ct, v, hist[v]);
            vector<K> ek = eq_small(s.data(), j);
            for (int k = (1 << j) - 1; k >= 0; k--) {
                VK e = broadcast(ek[k]);
                for (size_t i = 0; i < M / 8; i++) Ct[k * M / 8 + i] = Ct[i] * e;
            }
            prove_rounds<K>(t, A, Bt, Ct, m, M, claim, r);
            VK e = broadcast(eq(r.data(), s.data(), j));
            for (size_t i = 0; i < N0 / 8; i++) C[i] = C[i] * e;
        }
        for (size_t v = 0; v < M; v++) {
            pa[v] = get(A, v);
            pb[v] = get(Bt, v);
        }
        for (size_t i = 0; i < N0; i++) {
            put(GA, i, pa[where[i]]);
            put(GB, i, pb[where[i]]);
        }
        prove_rounds<K>(t, GA, GB, C, N0, 1, claim, r);
        K weight = get(C, 0);
        if (!j && aims(3, 3)) weight = claim * inverse(get(GA, 0) * get(GB, 0));
        if (!j) t.send(&weight, 1);
        send_ends(t, get(GA, 0), get(GB, 0), claim, weight, false, aims(5, 5));
        K x = t.coin(), f0 = last<K>(t, 2), f1 = last<K>(t, 1);
        claim = f0 + x * (f1 - f0);
        s = r;
        s.insert(s.begin(), x);
    }
    took.columns = a1 - a0;
    took.pass = a2 - a1;
    took.table = a3 - a2;
    took.windows = now() - a3;
}
static int verify_tables(Transcript &t, const List &l, const Vec &y) {
    size_t n = l.slot.size(), N0 = WINDOWS * n;
    int lg = __builtin_ctzll(n);
    vector<K> gp = powers(t.coin(), RING_ROWS), quotient(DEG - 1);
    t.receive(quotient.data(), DEG - 1);
    vector<K> xp = powers(t.coin(), DEG + 1);
    K claim = K0, qv = K0;
    for (int i = 0; i < DEG - 1; i++) qv = qv + xp[i] * quotient[i];
    for (int r = 0; r < RING_ROWS; r++) {
        K v = K0;
        for (int i = 0; i < DEG; i++) v = v + scale(xp[i], y[r * DEG + i]);
        claim = claim + gp[r] * v;
    }
    k_products += ROWS / 4; // a word times an element of K is a quarter of a product in K
    claim = claim + qv * (xp[DEG] + K1);
    Point r, s;
    K f[2], v0[16], v1[16];
    verify_rounds(t, LOG_COL, 2, claim, r);
    t.receive(f, 2);
    NEED(same(claim, f[0] * f[1]), 1);
    {
        u64 keep = k_products;
        double a = now(); // deferred: the claim about B
        static VK *T = alloc<VK>(COLUMNS / 8), *C = alloc<VK>(COLUMNS / 8);
        string_pass(gp, xp, T);
        eq_table(C, r.data(), LOG_COL);
        bool ok = same(dot(T, C, COLUMNS), f[0]);
        k_products = keep;
        counted.pass = now() - a;
        NEED(ok, 2);
    }
    window_factors(xp, r, v0, v1);
    Point ra(r.begin(), r.begin() + 7);
    claim = f[1];
    for (int j = 0; j < 4; j++) {
        K weight;
        r.clear();
        verify_rounds(t, j + 7 + lg, 3, claim, r);
        if (j)
            weight = eq(r.data(), s.data(), j + 7 + lg);
        else {
            t.receive(&weight, 1);
            K ea = eq(ra.data(), r.data(), 7);
            u64 keep = k_products; // a claim about the multiplicities
            vector<K> e = eq_small(r.data() + 7, lg);
            K m = K0;
            for (size_t i = 0; i < n; i++) m = m + scale(e[i], from_int(l.mult[i]));
            k_products = keep;
            NEED(same(weight, ea * m), 3);
        }
        t.receive(f, 2);
        NEED(same(claim, f[0] * f[1] * weight), 4);
        K x = t.coin();
        claim = f[0] + x * (f[1] - f[0]);
        s = r;
        s.insert(s.begin(), x);
    }
    vector<K> ek = eq_small(s.data(), 4);
    K base = K0, step[16];
    for (int k = 0; k < 16; k++) {
        base = base + ek[k] * v0[k];
        step[k] = ek[k] * (v1[k] - v0[k]);
    }
    u64 keep = k_products; // a claim about the slots' bits
    static VK *C = alloc<VK>(WINDOWS * CAP / 8);
    eq_table(C, s.data() + 4, 7 + lg);
    K bit[16] = {};
    for (size_t i = 0; i < N0; i++) {
        K e = get(C, i);
        int v = window(l.slot[i % n], i / n);
        for (int k = 0; k < 16; k++)
            if (v >> k & 1) bit[k] = bit[k] + e;
    }
    for (int k = 0; k < 16; k++) base = base + step[k] * bit[k];
    k_products = keep;
    NEED(same(base, claim), 5);
    return 1;
}

// ---- the polynomial values
static inline void transpose(V *x) {
    for (int s = 1; s < 8; s *= 2) {
        V lo, hi;
        for (int l = 0; l < 8; l++) {
            lane(lo, l) = (l & s) ? 8 + l - s : l;
            lane(hi, l) = (l & s) ? 8 + l : l + s;
        }
        for (int i = 0; i < 8; i++)
            if (!(i & s)) {
                V a = x[i], b = x[i + s];
                x[i] = _mm512_permutex2var_epi64(a, lo, b);
                x[i + s] = _mm512_permutex2var_epi64(a, hi, b);
            }
    }
}
static inline VE load8(const V *p) {
    VE x;
    memcpy(&x, p, sizeof x);
    transpose((V *)&x);
    return x;
}
static inline void store8(V *p, VE x) {
    transpose((V *)&x);
    memcpy(p, &x, sizeof x);
}
// polynomials over E, one element per vector: the first 'out' coefficients of a * b
static void poly_mul(const V *a, size_t na, const V *b, size_t nb, V *c, size_t out) {
    static V *u = alloc<V>(2 * LEN_H), *v = alloc<V>(2 * LEN_H);
    size_t n = 8;
    while (n < na + nb - 1) n *= 2;
    memcpy(u, a, na * 64);
    memset(u + na, 0, (n - na) * 64);
    memcpy(v, b, nb * 64);
    memset(v + nb, 0, (n - nb) * 64);
    fwd(u, n);
    fwd(v, n);
    for (size_t i = 0; i < n; i += 8) store8(u + i, load8(u + i) * load8(v + i));
    bwd(u, n);
    Shoup s = shoup(inverse(n));
    for (size_t i = 0; i < out; i++) c[i] = i < n ? mul(u[i], s) : BC(0);
}
// W_j = sum_i w_i x_i^j for j < 2^14, as the series of sum_i w_i / (1 - x_i T) = N / D
static void power_sums(const vector<E> &x, const vector<K> &w, V *W) {
    size_t n = x.size();
    static V *Nn = alloc<V>(CAP), *Dn = alloc<V>(CAP + 1),
             *b[4] = {alloc<V>(CAP), alloc<V>(CAP), alloc<V>(CAP), alloc<V>(CAP)};
    static V *I = alloc<V>(LEN_H), *e = alloc<V>(LEN_H);
    V one = _mm512_maskz_set1_epi64(1, 1),
      *D = Dn + 1; // D[o .. o + l) holds coefficients 1 to l of a node; coefficient 0 is 1
    for (size_t i = 0; i < n; i++) {
        E a = {w[i], K0}, m = E0 - x[i];
        memcpy(Nn + i, &a, 64);
        memcpy(D + i, &m, 64);
    }
    for (size_t l = 1; l < n; l *= 2) {
        for (size_t o = 0; o < n; o += 2 * l)
            for (int side = 0; side < 2; side++) {
                V *p = b[2 * side] + o, *d = b[2 * side + 1] + o;
                memcpy(p, Nn + o + side * l, l * 64);
                memset(p + l, 0, l * 64);
                d[0] = one;
                memcpy(d + 1, D + o + side * l, l * 64);
                memset(d + l + 1, 0, (l - 1) * 64);
                fwd(p, 2 * l);
                fwd(d, 2 * l);
            }
        for (size_t i = 0; i < n; i += 8) {
            VE n0 = load8(b[0] + i), d0 = load8(b[1] + i), n1 = load8(b[2] + i), d1 = load8(b[3] + i);
            store8(b[0] + i, n0 * d1 + n1 * d0);
            store8(b[1] + i, d0 * d1);
        }
        Shoup s = shoup(inverse(2 * l));
        for (size_t o = 0; o < n; o += 2 * l) {
            bwd(b[0] + o, 2 * l);
            bwd(b[1] + o, 2 * l);
            for (size_t i = 0; i < 2 * l; i++) Nn[o + i] = mul(b[0][o + i], s);
            for (size_t i = 1; i < 2 * l; i++) D[o + i - 1] = mul(b[1][o + i], s);
            D[o + 2 * l - 1] = sub(mul(b[1][o], s), one); // the top coefficient wrapped onto the constant 1
        }
    }
    Dn[0] = I[0] = one;
    for (size_t l = 2; l <= LEN_H; l *= 2) { // Newton's iteration for 1 / D
        poly_mul(Dn, std::min(l, n + 1), I, l / 2, e, l);
        for (size_t i = 0; i < l; i++) e[i] = sub(i ? BC(0) : one + one, e[i]);
        poly_mul(I, l / 2, e, l, I, l);
    }
    poly_mul(Nn, n, I, LEN_H, W, LEN_H);
}
static void combine_h(const K &alpha, VE *hc) {
    static VE *h[POLYS];
    if (!h[0])
        for (int k = 0; k < POLYS; k++) {
            h[k] = alloc<VE>(LEN_H / 8);
            for (int j = 0; j < LEN_H; j++) put(h[k], j, hpoly[k][j]);
        }
    VK a = broadcast(alpha);
    for (int j = 0; j < LEN_H / 8; j++) {
        VE s = h[POLYS - 1][j];
        for (int k = POLYS - 2; k >= 0; k--) s = s * a + h[k][j];
        hc[j] = s;
    }
}
static E combine_y(const List &l, const vector<K> &eu, const K &alpha) {
    E s = E0;
    for (size_t i = 0; i < l.slot.size(); i++) {
        E v = E0;
        for (int k = POLYS; k >= 1; k--) v = v * alpha + slot_value(l.slot[i], k);
        s = s + v * eu[i];
    }
    return s;
}
static void prove_values(Transcript &t, const List &l) {
    size_t n = l.slot.size();
    int lg = __builtin_ctzll(n);
    double a0 = now();
    Point u(lg), rho, r, s;
    for (auto &v : u) v = t.coin();
    K alpha = t.coin();
    vector<K> eu = eq_small(u.data(), lg);
    vector<E> x(n);
    for (size_t i = 0; i < n; i++) x[i] = slot_value((aims(12, 12) ? *other_x : l).slot[i], 0);
    static V *W = alloc<V>(LEN_H);
    static VE *hc = alloc<VE>(LEN_H / 8), *Wt = alloc<VE>(LEN_H / 8);
    power_sums(x, eu, W);
    for (int j = 0; j < LEN_H; j += 8) Wt[j / 8] = load8(W + j);
    combine_h(alpha, hc);
    E claim = combine_y(l, eu, alpha);
    if (aims(6, 6)) {
        claim = E0;
        for (int j = 0; j < LEN_H / 8; j++) claim = claim + total(hc[j] * Wt[j]);
    }
    double a1 = now();
    t.send(&claim, 1);
    prove_rounds<E>(t, hc, Wt, nullptr, LEN_H, 1, claim, rho);
    send_ends(t, get(hc, 0), get(Wt, 0), claim, K1, aims(8, 8), aims(9, 11));
    claim = last<E>(t, 1);
    // W(rho) = sum_i eq(u, i) prod_k (1 - rho_k + rho_k x_i^(2^k)), again in four layers
    static VE *Y = alloc<VE>(LOG_H * CAP / 8),
              *layer[4] = {alloc<VE>(CAP / 4), alloc<VE>(CAP / 2), alloc<VE>(CAP), alloc<VE>(2 * CAP)};
    static VK *C = alloc<VK>(CAP), *Et_ = alloc<VK>(CAP / 8);
    size_t g = n / 8;
    for (size_t i = 0; i < n; i++) put(Y, i, x[i]);
    for (size_t i = g; i < LOG_H * g; i++) Y[i] = Y[i - g] * Y[i - g];
    for (int k = 0; k < 16; k++) {
        K p = k < LOG_H ? rho[LOG_H - 1 - k] : K0;
        VE c = broadcast(E{K1 - p, K0});
        for (size_t i = 0; i < g; i++) layer[3][k * g + i] = k < LOG_H ? Y[k * g + i] * broadcast(p) + c : c;
    }
    for (int j = 2; j >= 0; j--) {
        size_t m = g << (j + 1);
        for (size_t i = 0; i < m; i++) layer[j][i] = layer[j + 1][i] * layer[j + 1][i + m];
    }
    s = u;
    for (int j = 0; j < 4; j++) {
        r.clear();
        eq_table(C, s.data(), j + lg);
        prove_rounds<E>(t, layer[j], layer[j] + (g << j), C, n << j, 1, claim, r);
        send_ends(t, get(layer[j], 0), get(layer[j] + (g << j), 0), claim, get(C, 0), false, aims(10, 11));
        K c = t.coin();
        E f0 = last<E>(t, 2), f1 = last<E>(t, 1);
        claim = f0 + (f1 - f0) * c;
        s = r;
        s.insert(s.begin(), c);
    }
    // the values of x^(2^k) at the last point, and a chain of squarings down to x
    eq_table(Et_, s.data() + 4, lg);
    E yv[LOG_H];
    for (int k = 0; k < LOG_H; k++) yv[k] = dot(Y + k * g, Et_, n);
    if (aims(11, 11)) {
        vector<K> ek = eq_small(s.data(), 4);
        E sum = {ek[14] + ek[15], K0};
        for (int k = 0; k < LOG_H; k++)
            sum = sum + (yv[k] * rho[LOG_H - 1 - k] + E{K1 - rho[LOG_H - 1 - k], K0}) * ek[k];
        yv[LOG_H - 1] = yv[LOG_H - 1] + (claim - sum) * inverse(ek[LOG_H - 1] * rho[0]);
    }
    t.send(yv, LOG_H);
    memcpy(C, Et_, g * sizeof(VK));
    claim = yv[LOG_H - 1];
    for (int k = LOG_H - 2; k >= 0; k--) {
        r.clear();
        prove_rounds<E>(t, Y + k * g, Y + k * g, C, n, 1, claim, r);
        E f = get(Y + k * g, 0);
        t.send(&f, 1);
        K mu = t.coin();
        claim = f + yv[k] * mu;
        eq_table(C, r.data(), lg);
        for (size_t i = 0; i < g; i++) C[i] = C[i] + Et_[i] * broadcast(mu);
    }
    took.sums = a1 - a0;
    took.values = now() - a1;
}
static int verify_values(Transcript &t, const List &l) {
    size_t n = l.slot.size();
    int lg = __builtin_ctzll(n);
    Point u(lg), rho, r, s;
    for (auto &v : u) v = t.coin();
    K alpha = t.coin();
    E claim, f[2], yv[LOG_H];
    t.receive(&claim, 1);
    {
        u64 keep = k_products;
        bool ok = same(claim, combine_y(l, eq_small(u.data(), lg), alpha));
        k_products = keep;
        NEED(ok, 6);
    } // about the slots
    verify_rounds(t, LOG_H, 2, claim, rho);
    t.receive(f, 2);
    NEED(same(claim, f[0] * f[1]), 7);
    {
        static VE *hc = alloc<VE>(LEN_H / 8);
        static VK *C = alloc<VK>(LEN_H / 8); // deferred: the claim about the h_j
        u64 keep = k_products;
        combine_h(alpha, hc);
        eq_table(C, rho.data(), LOG_H);
        k_products = keep;
        NEED(same(dot(hc, C, LEN_H), f[0]), 8);
    }
    claim = f[1];
    s = u;
    for (int j = 0; j < 4; j++) {
        r.clear();
        verify_rounds(t, j + lg, 3, claim, r);
        t.receive(f, 2);
        NEED(same(claim, f[0] * f[1] * eq(r.data(), s.data(), j + lg)), 9);
        K c = t.coin();
        claim = f[0] + (f[1] - f[0]) * c;
        s = r;
        s.insert(s.begin(), c);
    }
    t.receive(yv, LOG_H);
    vector<K> ek = eq_small(s.data(), 4);
    E sum = {ek[14] + ek[15], K0};
    for (int k = 0; k < LOG_H; k++) sum = sum + (yv[k] * rho[LOG_H - 1 - k] + E{K1 - rho[LOG_H - 1 - k], K0}) * ek[k];
    NEED(same(sum, claim), 10);
    const K *point = s.data() + 4;
    Point before(point, point + lg);
    K mu = K0;
    claim = yv[LOG_H - 1];
    for (int k = LOG_H - 2; k >= 0; k--) {
        r.clear();
        verify_rounds(t, lg, 3, claim, r);
        t.receive(f, 1);
        NEED(same(claim, f[0] * f[0] * (eq(r.data(), before.data(), lg) + mu * eq(r.data(), point, lg))), 11);
        mu = t.coin();
        claim = f[0] + yv[k] * mu;
        before = r;
    }
    u64 keep = k_products; // a claim about the x_i
    vector<K> e1 = eq_small(before.data(), lg), e2 = eq_small(point, lg);
    E v = E0;
    for (size_t i = 0; i < n; i++) v = v + slot_value(l.slot[i], 0) * (e1[i] + mu * e2[i]);
    k_products = keep;
    NEED(same(v, claim), 12);
    return 1;
}

// 1 if the list opens (y, size); a negative number names the check that fails
static int open_list(const List &l, const Vec &y, i64 size, bool check_values = true) {
    size_t n = l.slot.size();
    if (n < 8 || n > CAP || (n & (n - 1)) || l.mult.size() != n || y.size() != ROWS) return -19;
    Hash h = statement(l, y);
    Transcript t(h);
    prove_tables(t, l, y);
    counted.bytes_table = t.bytes();
    prove_values(t, l);
    counted.bytes_values = t.bytes() - counted.bytes_table;
    counted.rounds = t.rounds;
    t.data.resize(t.data.size() - cut);
    t.rewind(h);
    k_products = 0;
    i64 sum = 0;
    for (size_t i = 0; i < l.slot.size(); i++) {
        NEED(l.mult[i] >= 0 && l.mult[i] <= (i64)CAP, 20);
        sum += l.mult[i];
    }
    NEED(sum == size && size <= (i64)CAP, 21);
    int ok = verify_tables(t, l, y);
    if (ok == 1 && check_values) ok = verify_values(t, l);
    counted.products = k_products;
    NEED(!t.bad && (ok != 1 || !check_values || t.at == t.data.size()), 22);
    return ok;
}
static Vec table_digest(const List &l) {
    static Wide acc;
    add_list(l.slot, l.mult, acc);
    return wrap(acc);
}
