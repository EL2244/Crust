// The program: (V1) to (V4) as a list of gates. The same code runs on symbols, to produce the
// wiring, and on values, to check a body.
#pragma once
#include "node.h"

// Exponents of tau (the table of claims).
enum Claim {
    E_T = 1,
    E_Y = 2,
    E_V = 3,
    E_TABLE = 4,
    E_SYMBOL = 6,
    E_P = 7,
    E_B2 = 11,
    E_B3 = 17,
    E_PAYLOAD = 20,
    E_G = 21,
    E_SLACK = 27,
    E_VRANGE = 39,
    E_NORM = 49,
    E_X = 55,
    E_BITS = 56,
    E_GATES = 57,
    E_DIGEST = 58,
    E_CANON = 61,
    E_ONE = 62,
    E_CANON_E = 63,
    E_WIRING = 64,
    E_WORD = 2 * EXPONENT_SLOT + 1
};
constexpr bool kClaim62 = kControl != NO_CLAIM_62;
constexpr bool kClaims61And63 = kControl != NO_CLAIMS_61_63;

// Bits of the value that a check returns; 0 means accepted.
enum Failure {
    BAD_V4 = 1,
    BAD_V3 = 2,
    BAD_V1_V2 = 4,
    BAD_DIGEST = 8,
    BAD_RANGE = 16,
    BAD_Z_SIZE = 32,
    BAD_FOLD_T = 64,
    BAD_FOLD_Y = 128,
    BAD_FOLD_V = 256,
    BAD_TABLE = 512,
    BAD_BODY_FORM = 1024,
    BAD_PUBLIC_RANGE = 2048,
    BAD_DIVISOR = 4096,
    BAD_PAGE_NORM = 8192,
    BAD_WORD = 16384
};

// ---- Variables and linear forms

enum VarKind { WIRE_A, WIRE_B, WIRE_C, INPUT, SITE };
struct Var {
    VarKind kind;
    int index;
};
typedef vector<pair<Var, K>> LinearForm;

// ---- Sites

enum SiteKind { GEOMETRIC, FIXED, ROW, COSET324, COSET81, QUADRATIC, BILINEAR, SITE_KINDS };

// Fixed sites: one coefficient, an element of K, a field lane of y_j (8 digits of base 64),
// or the 27 binary digits of claims 27-38.
enum FixedShape { ONE_COEFFICIENT, ONE_ELEMENT, FIELD_LANE, SLACK_BITS };
constexpr int FIXED_TERMS[] = {1, 1, 8, 27}, FIXED_SHIFT[] = {0, 0, 6, 1};

// Geometric sites: geo_{n,stride}(X_base, X_power), times geo_{rows,128}(X_4, X_rows_power).
struct GeoShape {
    int base, power, n, stride, rows, rows_power;
    bool over_K() const { return stride == 3; }
};
enum { XI_8_ROWS, XI_3_ROWS, XI, XI_INV, X_LIST, K_XI, K_XI_INV, K_X0, K_AM = K_X0 + 2, AT_R = K_AM + 2 };
constexpr int GEO_SHAPES = kLate ? AT_R : AT_R + 1, NOT_GEO = -1;
constexpr GeoShape GEO[AT_R + 1] = {{0, 1, 128, 1, 8, 5},   {0, 1, 128, 1, 3, 6},   {0, 1, 128, 1, 1, 0},
                                    {2, 3, 128, 1, 1, 0},   {0, 7, BASES, 3, 1, 0}, {0, 1, 128, 3, 1, 0},
                                    {2, 3, 128, 3, 1, 0},   {17, 18, 128, 3, 1, 0}, {21, 22, 128, 3, 1, 0},
                                    {19, 20, 128, 3, 1, 0}, {23, 24, 128, 3, 1, 0}, {8, 9, M, 1, 1, 0}};

// The weights of a geometric site on its coefficients.
static KV geo_weights(int shape, const K *base) {
    auto &g = GEO[shape];
    KV p = powers(base[g.base], g.n), out;
    if (g.over_K()) {
        for (K &x : p) out.insert(out.end(), {x, times_t(x), times_t2(x)});
        return out;
    }
    out.resize(g.n * g.rows);
    K s(1);
    for (int r = 0; r < g.rows; r++, s *= base[4]) vscale(&out[r * g.n], p.data(), s, g.n);
    return out;
}

struct Site {
    SiteKind kind;
    int page, lane, at, shape; // for ROW, at is the row; for the cosets, the slot
    bool on_coefficients() const { return kind == GEOMETRIC || kind == FIXED; }
    array<int, 5> key() const { return {kind, page, lane, at, shape}; }
};

// ---- Own values, named by a kind and up to three indices

enum OwnKind {
    BASE,
    ONE,
    SYMBOL,
    R_INVERSE,    // r^-n
    TAU,          // tau^e, divided by m if the second index is 1
    LAGRANGE16,   // L_n^(16)(r^81)
    GROUP,        // (page, lane, shape)
    ROWS,         // sum_i weight_i L_i(r), for one of the lists of RowWeights
    COSET_POWER,  // (r / g)^n, for g = omega^(2 slot)
    KERNEL,       // the factor in front of a kernel site
    KAPPA_KERNEL, // tau^e ker(kappa, kappa^m)(r)
    FINGERPRINT,
    THETA,
    PAYLOAD,     // tau^20 (x - 128)(xi)
    FOLD,        // weights of claims 1 (index 0) and 2, 3 (indices 1, 2) on t', y', v'
    HASH_WEIGHT, // C_u
    HASH_CONSTANT
};
typedef array<int, 4> OwnKey;

enum RowWeights {
    ON_B,
    ON_T0_B,
    ON_T1_B,
    ON_B_SLACK,
    ON_MB,
    ON_A,
    ON_B_WIRE,
    ON_C,
    ON_I,
    ON_T_LOW,
    ON_T_HIGH,
    ON_ODD_GATES,
    ROW_LISTS
};

// ---- The closed program

struct Program {
    vector<Site> sites;
    map<array<int, 5>, int> site_index;
    vector<OwnKey> own;
    map<OwnKey, int> own_index;
    map<array<int, 3>, int> groups, groups_found; // (page, lane, shape)
    vector<int> own_order, site_order;            // as the program reads them
    vector<LinearForm> wiring;                    // equation n has exponent 64 + n
    vector<char> defines_wire;                    // before renumbering
    vector<int> quotient_rows;
    vector<int> zero_tests;     // the equations for (V1) to (V4), in the order of the program
    vector<int> hash_weight_at; // position in I of C_u
    int gates = 0, degree = 0;

    int own_value(const OwnKey &key) {
        auto [it, fresh] = own_index.insert({key, own.size()});
        if (fresh) own.push_back(key);
        return it->second;
    }
    int kernel_site(SiteKind kind, int slot) const {
        return site_index.at({kind, kind >= QUADRATIC ? 0 : MB, 0, slot, 0});
    }
} program;

// The degree in r at infinity, whatever the copies are (Lemma 5(b)).
static int own_degree(const OwnKey &k) {
    switch (k[0]) {
    case BASE: return k[1] == 8 ? 1 : k[1] == 9 ? M : k[1] == 12 ? 16 : 0;
    case R_INVERSE: return -k[1];
    case LAGRANGE16: return 15 * 81;
    case COSET_POWER: return k[2];
    case KERNEL: return k[1] == BILINEAR ? 648 : M - (k[1] == COSET81 ? 81 : k[1] == QUADRATIC ? NQ : 324);
    case GROUP:
    case ROWS:
    case FOLD:
    case HASH_WEIGHT:
    case KAPPA_KERNEL: return M - 1;
    default: return 0;
    }
}
static int site_degree(const Site &s) {
    if (s.on_coefficients()) return s.page == M3 ? M - 1 : 0;
    return s.kind == COSET81 ? 80 * 16 : s.kind >= QUADRATIC ? 2 * M - 2 : 0;
}

struct Symbol {
    LinearForm form;
    int degree = -99999;
    bool monic = false; // the leading coefficient is a nonzero constant
    bool uses_quotient = false;
    Symbol &operator+=(const Symbol &o) {
        uses_quotient |= o.uses_quotient;
        if (o.degree > degree)
            degree = o.degree, monic = o.monic;
        else if (o.degree == degree)
            monic = false;
        form.insert(form.end(), o.form.begin(), o.form.end());
        return *this;
    }
    Symbol operator*(K c) const {
        Symbol r = *this;
        for (auto &p : r.form) p.second *= c;
        return r;
    }
    Symbol operator+(const Symbol &o) const { return Symbol(*this) += o; }
    Symbol operator-(const Symbol &o) const { return *this + o * MINUS; }
};

// Runs on symbols and records sites, own values and wiring.
struct Recorder {
    typedef Symbol V;
    static constexpr bool symbolic = true;
    int gates = 0;

    static V variable(VarKind kind, int index, int degree = 0, bool monic = false) {
        return {{{{kind, index}, K(1)}}, degree, monic};
    }
    V own(int kind, int i = 0, int j = 0, int k = 0) {
        int at = pos(program.own_value({kind, i, j, k}));
        program.own_order.push_back(at);
        return variable(INPUT, at, own_degree({kind, i, j, k}), kind == ONE || kind == COSET_POWER);
    }
    V site(SiteKind kind, int page, int lane, int at, int shape) {
        Site s{kind, page, lane, at, shape};
        auto [it, fresh] = program.site_index.insert({s.key(), program.sites.size()});
        if (fresh) program.sites.push_back(s);
        if (s.on_coefficients()) program.groups_found[{page, lane, kind == GEOMETRIC ? shape : NOT_GEO}] = 1;
        program.site_order.push_back(it->second);
        return variable(SITE, it->second, site_degree(s));
    }
    void wire(VarKind kind, int row, const V &x) {
        program.wiring.push_back((variable(kind, row) - x).form);
        program.defines_wire.push_back(1);
    }
    V mul(const V &x, const V &y) {
        int row = gate_row(gates++);
        wire(WIRE_A, row, x), wire(WIRE_B, row, y);
        V out = variable(WIRE_C, row, x.degree + y.degree);
        out.uses_quotient = x.uses_quotient || y.uses_quotient;
        return out;
    }
    V div(const V &n, const V &d) {
        assert(d.monic && !n.uses_quotient && !d.uses_quotient); // Lemma 5(c)
        int row = gate_row(gates++);
        program.quotient_rows.push_back(row);
        wire(WIRE_B, row, d), wire(WIRE_C, row, n);
        V out = variable(WIRE_A, row, n.degree - d.degree);
        out.uses_quotient = true;
        return out;
    }
    void zero(const V &x, int failure) {
        assert(failure == BAD_V4 || !x.uses_quotient);
        program.wiring.push_back(x.form);
        program.defines_wire.push_back(0);
    }
    void note(const V &phi, const V &, const V &) { program.degree = phi.degree; }

    // The rows of H_{n_Q} carry the operands of the quadratic and bilinear sites.
    void wire_bit_rows() {
        program.hash_weight_at.assign(hashing.tests.size(), 0);
        auto y = [&](int j, int l) { return site(FIXED, M3, j / 2, y_at(j) + 3 * l, ONE_ELEMENT); };
        for (int u = 0; u < SLOTS * D; u++) wire(WIRE_A, NQ_STEP * u, y(8 * (u / D) + BITS, u % D));
        for (size_t h = 0; h < hashing.tests.size(); h++) {
            auto &t = hashing.tests[h];
            int row = 2 * (SLOTS * D + h);
            wire(WIRE_A, row, y(16 + t.a / D, t.a % D));
            if (t.b == NO_LANE) continue;
            wire(WIRE_B, row, y(16 + t.b / D, t.b % D));
            V weight;
            if (t.b_weighed_here) {
                weight = own(HASH_WEIGHT, h);
                program.hash_weight_at[h] = program.own_order.back();
            }
            wire(WIRE_C, row, weight);
        }
    }
};

// Runs on values: native values of the sites, and the operands of every gate.
struct Evaluator {
    typedef K V;
    static constexpr bool symbolic = false;
    const KV &I;
    const Body &body;
    u64 *const *coef; // of the four pages
    K base[BASES];
    KV geo[GEO_SHAPES], L324, L81, LQ, row_value, value;
    vector<char> known;
    KV a, b, c;        // by gate
    K constant, v4;    // C_0, and the value of (V4)
    K quadratic_shift; // for a cheating prover
    int bad = 0;
    size_t next_own = 0, next_site = 0;

    Evaluator(const KV &I, const Body &body, u64 *const *coef) : I(I), body(body), coef(coef) {
        for (int n = 0; n <= BASE_U; n++) base[n] = I[pos(n)];
        for (int s = 0; s < SLOTS; s++)
            for (int n = 0; n < 4; n++) base[17 + 4 * s + n] = body.X[s][PASSED_ON[n]];
        for (int g = 0; g < GEO_SHAPES; g++) geo[g] = geo_weights(g, base);
        L324 = lagrange(base[10], 324);
        LQ = kHashed ? lagrange(base[10], NQ) : L324;
        L81 = lagrange(base[12], 81);
        row_value.resize(M);
        for (int s = 0; s < SLOTS; s++) {
            for (int n = 0; n < Copy::ROWS; n++)
                row_value[copy_row(s, n)] = eval_row(body.copy[s].row(n), geo[XI].data());
            for (int n = 0; n < 81; n++) row_value[psi2_row(s, n)] = eval_row(body.copy[s].psi2[n], geo[XI].data());
        }
        value.resize(program.sites.size());
        known.assign(program.sites.size(), 0);
    }

    V own(int, int = 0, int = 0, int = 0) { return I[program.own_order[next_own++]]; }
    V site(SiteKind, int, int, int, int) {
        int i = program.site_order[next_site++];
        if (!known[i]) known[i] = 1, value[i] = native(program.sites[i]);
        return value[i];
    }
    V gate(const K &x, const K &y, const K &z) {
        a.push_back(x), b.push_back(y), c.push_back(z);
        return z;
    }
    V mul(const V &x, const V &y) { return gate(x, y, x * y); }
    V div(const V &n, const V &d) {
        if (d.z()) bad |= BAD_DIVISOR;
        gate(n * kinv(d), d, n);
        return a.back();
    }
    void zero(const V &x, int failure) {
        if (!x.z()) bad |= failure;
    }
    void note(const V &, const V &c0, const V &last) { constant = c0, v4 = last; }

    K native(const Site &s) const {
        const u64 *alpha = s.on_coefficients() ? coef[s.page - MA] + s.lane + 16 * s.at : nullptr;
        const K *y_hash = body.y[16];
        auto &tests = hashing.tests;
        K sum;
        switch (s.kind) {
        case GEOMETRIC: {
            auto &w = geo[s.shape];
            const Z stride = IX(0, 16, 32, 48, 64, 80, 96, 112);
            A8 acc;
            size_t j = 0;
            for (; j + 8 <= w.size(); j += 8) fmac(acc, ld8(&w[j]), _mm512_i64gather_epi64(stride, alpha + 16 * j, 8));
            sum = hsum(acc);
            for (; j < w.size(); j++) sum += w[j].s(alpha[16 * j]);
            return sum;
        }
        case FIXED: {
            if (s.shape == ONE_COEFFICIENT) return K(alpha[0]);
            U acc[3] = {0, 0, 0};
            for (int j = 0; j < FIXED_TERMS[s.shape]; j++)
                for (int e = 0; e < 3; e++) acc[e] += (U)alpha[(3 * j + e) * 16] << (FIXED_SHIFT[s.shape] * j);
            return K(red(acc[0]), red(acc[1]), red(acc[2]));
        }
        case ROW: return row_value[s.at];
        case COSET324: {
            K rows[324];
            for (int u = 0; u < 324; u++) rows[u] = row_value[2 * s.at + 4 * u];
            return vdot(rows, L324.data(), 324);
        }
        case COSET81:
            for (int u = 0; u < 81; u++) sum += L81[u] * row_value[2 * s.at + 16 * u];
            return sum;
        case QUADRATIC: {
            A8 acc;
            for (int u = 0; u < SLOTS * D; u += 8) {
                K8 y = ld8(&body.y[8 * (u / D) + BITS][u % D]);
                kmac(acc, mul8(y, sub8(y, bc8(K(1)))), ld8(&LQ[u]));
            }
            sum = hsum(acc) + quadratic_shift;
            for (size_t h = 0; h < tests.size(); h++) {
                K y = y_hash[tests[h].a], z = y - K(1);
                if (tests[h].b != NO_LANE) z += (base[4] + base[4]) * y_hash[tests[h].b];
                sum += LQ[SLOTS * D + h] * y * z;
            }
            return sum;
        }
        default:
            for (size_t h = 0; h < tests.size(); h++) {
                sum += I[2 * (SLOTS * D + h)] * y_hash[tests[h].a];
                if (tests[h].b_weighed_here) sum += I[program.hash_weight_at[h]] * y_hash[tests[h].b];
            }
            return sum;
        }
    }
};

template <class Machine> struct Check {
    typedef typename Machine::V V;
    Machine &m;
    V one;

    V times(const V &x, int kind, int i = 0, int j = 0, int k = 0) {
        V w = m.own(kind, i, j, k);
        return m.mul(x, w);
    }
    // W_j<b>(r), the field lane a of W_j at r, and the K-lane from a.
    V y_geo(int j, int shape) { return m.site(GEOMETRIC, M3, j / 2, y_at(j), shape); }
    V y_lane(int j, int a) { return m.site(FIXED, M3, j / 2, y_at(j) + 24 * a, FIELD_LANE); }
    V y_K_lane(int j, int a) {
        V x = y_lane(j, a);
        x += y_lane(j, a + 1) * T_POW[1];
        x += y_lane(j, a + 2) * T_POW[2];
        return x;
    }
    V copy(int slot, int n) { return m.site(ROW, MB, 0, copy_row(slot, n), 0); }

    V geo(const V &base, const V &power, int n, int stride) {
        V top = times(power, R_INVERSE, stride * n);
        V bottom = times(base, R_INVERSE, stride);
        return m.div(top - one, bottom - one);
    }
    // 1 + (v Z^n - e Z) / (Z - v) at Z = r / g, given the product e Z.
    V kernel(const V &v, const V &eZ, int coset, int n) {
        V vZn = times(v, COSET_POWER, coset, n);
        V Zv = m.own(COSET_POWER, coset, 1);
        return one + m.div(vZn - eZ, Zv - v);
    }

    // Adds the terms at r and the constants of the claims of slot s.
    void slot(int s, V &phi, V &c0) {
        const int j0 = 8 * s;
        V X[BASES], geo_at[GEO_SHAPES], t, c, u, w;
        for (int n = 0; n < BASES; n++) X[n] = m.site(FIXED, MA, X_LANE + s, X_AT + 3 * n, ONE_ELEMENT);
        for (int n : {0, 14}) { // (V1)
            u = X[n];
            for (int i = 0; i < 7; i++) u = m.mul(u, u);
            m.zero(u - X[n + 1], BAD_V1_V2);
        }
        for (int g = XI; g < GEO_SHAPES; g++) geo_at[g] = geo(X[GEO[g].base], X[GEO[g].power], GEO[g].n, GEO[g].stride);
        for (int g : {XI_8_ROWS, XI_3_ROWS}) {
            u = geo(X[4], X[GEO[g].rows_power], GEO[g].rows, 128);
            geo_at[g] = m.mul(geo_at[XI], u);
        }

        // X_9 r and X_11 r each serve two kernels.
        V x9r = times(X[9], COSET_POWER, 0, 1), x11r = times(X[11], COSET_POWER, 0, 1);
        V ker_r = kernel(X[8], x9r, 0, M);
        u = times(X[14], COSET_POWER, 0, 1);
        V ker_a = kernel(X[13], u, 0, M);
        V ker324[SLOTS], ker81[SLOTS];
        for (int z = 0; z < SLOTS; z++) {
            u = z ? times(X[11], COSET_POWER, z, 1) : x11r;
            ker324[z] = kernel(X[10], u, z, 324);
            u = z ? times(X[9], COSET_POWER, z, 1) : x9r;
            ker81[z] = kernel(X[12], u, z, 81);
        }

        // Claims 2, 4 and 5, left sides.
        V z_xi = y_geo(j0 + Z0, K_XI);
        z_xi += y_geo(j0 + Z1, K_XI) * K(64);
        V t0 = y_geo(P, K_XI), t1 = y_geo(P + 1, K_XI);
        u = times(z_xi, TAU, E_Y, 1);
        u += times(t0, TAU, E_TABLE, 1);
        u += times(t1, TAU, E_TABLE + 1, 1);
        t += m.mul(ker_r, u);

        // Claim 3, left side.
        u = V();
        for (int n = 0; n < 16; n++) u += times(copy(s, n), LAGRANGE16, n);
        w = m.site(COSET81, MB, 0, s, 0);
        u = m.mul(u, w);
        w = times(z_xi, TAU, E_V);
        t += m.mul(u, w);

        // Claim 6.
        u = y_geo(j0 + M2, K_AM + s);
        u += y_geo(j0 + M3, K_AM + s) * T_POW[1];
        u = m.mul(u, X[15]);
        u += y_geo(j0 + Z0, K_AM + s);
        u += y_geo(j0 + Z1, K_AM + s) * K(SYMBOL_RADIX);
        u += y_geo(j0 + MA, K_AM + s) * T_POW[1];
        u += y_geo(j0 + MB, K_AM + s) * T_POW[2];
        u = times(u, TAU, E_SYMBOL, 1);
        t += m.mul(ker_a, u);

        // Everything that is linear in the bit column.
        u = times(t0, ROWS, ON_T0_B);
        u += times(t1, ROWS, ON_T1_B);
        u += m.own(ROWS, ON_B);
        w = y_geo(j0 + BITS, K_XI);
        t += m.mul(u, w);
        w = m.site(FIXED, M3, (j0 + BITS) / 2, 0, SLACK_BITS);
        t += times(w, ROWS, ON_B_SLACK);

        // Lifted row and coset sites.
        u = m.own(ROWS, ON_MB);
        for (int z = 0; z < SLOTS; z++) {
            u += times(ker324[z], KERNEL, COSET324, z);
            u += times(ker81[z], KERNEL, COSET81, z);
        }
        w = y_geo(j0 + MB, K_X0 + s);
        t += m.mul(u, w);

        // Claims 1 to 3: the sums over c'_j.
        for (int j = 0; j < P; j++) {
            u = times(y_lane(j0 + M3, j / 2), FOLD, 1 + j % 2);
            if (j < 16) {
                u += times(y_lane(j0 + MA, j), FOLD, 0);
            } else if (j == P1) {
                u += times(y_lane(j0 + M2, 0), FOLD, 0);
            } else {
                for (int h = 0; h < 2; h++) u += times(y_lane(j0 + MB, 2 * (j - 16) + h), ROWS, ON_T_LOW + h);
            }
            w = copy(s, 16 + j);
            t += m.mul(u, w);
        }

        // Groups.
        for (int shape = NOT_GEO; shape < GEO_SHAPES; shape++) {
            u = V();
            for (auto &[g, unused] : program.groups)
                if (g[2] == shape) u += times(y_lane(j0 + g[0], g[1]), GROUP, g[0], g[1], shape);
            t += shape == NOT_GEO ? u : m.mul(u, geo_at[shape]);
        }

        // The wires, claim 57, and the lifted quadratic and bilinear sites.
        V a = y_K_lane(j0 + WIRES, 0), b = y_K_lane(j0 + WIRES, 3);
        V cw = y_K_lane(j0 + WIRES, 6), I = y_K_lane(j0 + WIRES, 9);
        t += times(a, ROWS, ON_A);
        t += times(b, ROWS, ON_B_WIRE);
        t += times(cw, ROWS, ON_C);
        t += times(I, ROWS, ON_I);
        u = m.mul(a, b);
        if (kHashed) {
            t += times(u - cw, ROWS, ON_ODD_GATES);
            u = m.mul(I, a);
            u += m.mul(cw, b);
            t += times(u, KERNEL, BILINEAR);
            u = m.mul(X[4], b);
            u = m.mul(a, a - one + u * K(2));
            w = m.mul(X[11], x11r);
            w = kernel(X[10], w, 0, 648);
            u = m.mul(u, w);
        } else {
            t += times(u - cw, KAPPA_KERNEL, E_GATES);
            u = m.mul(a, a - one);
            u = m.mul(u, ker324[0]);
        }
        t += times(u, KERNEL, QUADRATIC);

        // Claims 49-54.
        for (int n = 0; n < 6; n++) {
            u = y_geo(j0 + n, K_XI);
            w = y_geo(j0 + n, K_XI_INV);
            u = m.mul(u, w);
            t += times(u, TAU, E_NORM + n);
            int j = 6 * s + n;
            u = m.site(GEOMETRIC, MA, j / 2, g_at(j), XI);
            u += m.site(GEOMETRIC, MA, j / 2, g_at(j), XI_INV);
            u += m.site(FIXED, MA, j / 2, g_at(j), ONE_COEFFICIENT) * MINUS;
            c += times(u, TAU, E_NORM + n);
        }

        // The other constants: claims 1, 7-10, 58-60 (riding: 17-19), 20, 62 and 55.
        u = m.site(GEOMETRIC, MA, j0 + Z0, 0, XI_8_ROWS);
        u += m.site(GEOMETRIC, MA, j0 + Z1, 0, XI_8_ROWS) * K(64);
        c += times(u, TAU, E_T);
        for (int p = 0; p < 4; p++) c += times(m.site(GEOMETRIC, MA, j0 + MA + p, 0, XI_3_ROWS), TAU, E_P + p);
        for (int n = 0; n < 3; n++) c += times(copy(s, 16 + P + n), TAU, (kHashed ? E_DIGEST : E_B3) + n);
        c += m.own(PAYLOAD, s);
        if (kClaim62) c += m.own(TAU, E_ONE);
        c += times(m.site(GEOMETRIC, MA, X_LANE + s, X_AT, X_LIST), TAU, E_X);

        // (V2)
        u = times(m.site(COSET324, MB, 0, s, 0), THETA);
        u += I;
        w = m.own(FINGERPRINT, s);
        m.zero(u - w, BAD_V1_V2);

        if (s) t = times(t, TAU, EXPONENT_SLOT), c = times(c, TAU, EXPONENT_SLOT);
        phi += t, c0 += c;
    }

    void run() {
        one = m.own(ONE);
        V phi, c0;
        for (int s = 0; s < SLOTS; s++) slot(s, phi, c0);
        phi += times(m.site(QUADRATIC, 0, 0, 0, 0), KAPPA_KERNEL, E_BITS);
        if (kHashed) {
            phi += m.site(BILINEAR, 0, 0, 0, 0);
            c0 += m.own(HASH_CONSTANT);
        }
        if (kLate) { // the identity of Proposition 15, times m
            V p = y_K_lane(P1, 0), g0 = y_K_lane(P1, 3), g1 = y_K_lane(P1, 6);
            p = times(p, BASE, 8);
            V f = times(g1 + p, BASE, 9);
            f = times(f + g0 - g1, BASE, 9);
            f = (f - g0 - phi) * K(M) + c0;
            m.zero(f, BAD_V4);
            m.note(phi, c0, f);
        } else {
            V f, sum;
            for (int h = 2; h >= 0; h--) {
                if (h < 2) f = times(f, BASE, 9);
                for (int e = 0; e < 3; e++) {
                    f += m.site(GEOMETRIC, M2, 3 * h + e, 0, AT_R) * T_POW[e];
                    sum += m.site(FIXED, M2, 3 * h + e, 0, ONE_COEFFICIENT) * T_POW[e].s(M);
                }
            }
            m.zero(f - phi, BAD_V4);
            m.zero(sum - c0, BAD_V3);
            m.note(phi, c0, f - phi);
        }
        if constexpr (Machine::symbolic) m.wire_bit_rows();
    }
};

static void run_program(Evaluator &e) { Check<Evaluator>{e}.run(); }

// The equation for cell i of a gets exponent 64 + i, and that for b gets 64 + m + i, so that
// their weights sum to one inner product. Idle cells are set to zero. The cells of a that
// are outputs of quotients have no equation.
static void renumber_wiring() {
    vector<LinearForm> out(2 * M);
    for (size_t n = 0; n < program.wiring.size(); n++) {
        auto &form = program.wiring[n];
        Var first = form[0].first;
        if (program.defines_wire[n] && first.kind != WIRE_C)
            out[first.kind * M + first.index] = form;
        else
            out.push_back(form);
        if (!program.defines_wire[n]) program.zero_tests.push_back(out.size() - 1);
    }
    auto &quotients = program.quotient_rows;
    for (int i = 0; i < 2 * M && kControl != FREE_IDLE_ROWS; i++)
        if (out[i].empty() && !count(quotients.begin(), quotients.end(), i))
            out[i].push_back({{i < M ? WIRE_A : WIRE_B, i % M}, K(1)});
    program.wiring = out;
}

// Lemma 7: iterate on the set of groups until it is closed.
static void close_program() {
    for (;;) {
        auto groups = program.groups;
        program = Program();
        program.groups = groups;
        for (int n = 0; n <= BASE_U; n++) program.own_value({BASE, n});
        program.own_value({ONE}), program.own_value({SYMBOL});
        // The groups that claims 1 to 63 read.
        for (int a = 0; a < 8; a++) program.groups_found[{MA, a, NOT_GEO}] = 1;
        for (int a = 0; a < (P + 3) / 2; a++)
            if (a < 8 || a >= P / 2) program.groups_found[{M3, a, NOT_GEO}] = 1;
        for (int a = 12; a < 15; a++) program.groups_found[{WIRES, a, NOT_GEO}] = 1;
        Recorder recorder;
        Check<Recorder>{recorder}.run();
        program.gates = recorder.gates;
        if (program.groups == program.groups_found) break;
        program.groups = program.groups_found;
    }
    renumber_wiring();
    assert(program.gates <= M - NQ && program.own.size() <= 648);
    assert(E_WIRING + program.wiring.size() < EXPONENT_SLOT && program.degree < 3 * M);
    assert(ROWS_USED <= M);
}
