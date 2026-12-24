// A node's body and record: pages, digests, range bits and challenges.
#pragma once
#include "hash_lanes.h"

// The rows of cp, in the order in which the compiled validator reads them.
struct Copy {
    i16 c[P][D], psi1[16][D], psi2[81][D], digest[3][D];
    static constexpr int ROWS = 16 + P + 3; // the rows placed by copy_row
    const i16 *row(int n) const { return n < 16 ? psi1[n] : n < 16 + P ? c[n - 16] : digest[n - 16 - P]; }
};

struct Messages { // everything here is read modulo q
    u64 t[P][KA][D], g[GATED][D], v[P][D], nonce[3];
    K X[SLOTS][BASES], y[P + 2][D]; // y[P], y[P + 1] are the values of the tables
    K f[kLate ? 1 : 3 * M];
};

struct Body : Messages {
    Copy copy[SLOTS];
    vector<int> z = vector<int>(CELLS);
};

struct Record {
    K tau, xi, sigma, nu, kappa, r, theta, a, am; // am = a^m
    K fp[SLOTS];
    K s, u; // set by a link query
    Ch c[P];
    Copy cp;
    u8 x[SLOTS][D], e[3][D], d[3][32], chain[3][32], tag[TAG];
};

Column table[2]; // T_0 and T_1
u8 matrix_seed[32], identifier[32];

// Hooks for the cheating provers. An honest run leaves them alone, and the decider asserts so.
struct Forgery {
    int one = 1;   // the value written in the cell I_one
    int alias = 0; // add the modulus to small values of o (1), e (2), x (4) or p (8), or change
                   // the p of page n (16 << n)
} forgery;

// ---- The sampler for psi: a table of 31 bits on |x| < 32, rounded down, with the remainder
// given to |x| = 1.

u64 psi_table[32];                            // cumulative, out of 2^31
alignas(64) unsigned short psi_table_top[32]; // its top 15 bits
double psi_excess;                            // the largest ratio of a probability to the exact one, minus 1

static void make_psi_table() {
    auto rho = [](int x) { return expl(-M_PIl * x * x / PSI_WIDTH / PSI_WIDTH); };
    long double total = 0;
    for (int x = -80; x <= 80; x++) total += rho(x);
    u64 count[32], sum = 0;
    for (int x = 0; x < 32; x++) sum += count[x] = (x ? 2 : 1) * rho(x) / total * 0x1p31L;
    count[1] += (1ULL << 31) - sum;
    psi_excess = count[1] / (2 * rho(1) / total * 0x1p31L) - 1;
    sum = 0;
    for (int x = 0; x < 32; x++) {
        psi_table[x] = sum += count[x];
        psi_table_top[x] = min<u64>(sum >> 16, 32767);
    }
}

// Each coefficient takes a sign bit and 15 bits, and 16 more bits when those do not decide.
static void sample_psi(const Oracle &query, i16 *out) {
    constexpr int VECTORS = 97 * D / 32, BLOCKS = VECTORS / Streams8::WORDS + 1;
    Z words[BLOCKS * Streams8::WORDS], more[Streams8::WORDS];
    Streams8 streams(query, 1);
    for (int b = 0; b < BLOCKS; b++) streams.next(words + b * Streams8::WORDS);
    auto *extra = (const unsigned short *)(words + VECTORS);
    auto *extra_end = (const unsigned short *)(words + BLOCKS * Streams8::WORDS);
    const Z top = _mm512_load_si512(psi_table_top);
    for (int i = 0; i < VECTORS; i++) {
        Z high = _mm512_srli_epi16(words[i], 1), size = ZI;
#pragma GCC unroll 5
        for (int step = 16; step; step >>= 1) { // binary search in the table
            Z probe = _mm512_add_epi16(size, _mm512_set1_epi16(step - 1));
            auto below = _mm512_cmplt_epu16_mask(_mm512_permutexvar_epi16(probe, top), high);
            size = _mm512_mask_add_epi16(size, below, size, _mm512_set1_epi16(step));
        }
        auto negative = _mm512_test_epi16_mask(words[i], _mm512_set1_epi16(1));
        _mm512_storeu_si512(out + 32 * i, _mm512_mask_sub_epi16(size, negative, ZI, size));
        unsigned ties = _mm512_cmpeq_epi16_mask(_mm512_permutexvar_epi16(size, top), high);
        for (; ties; ties &= ties - 1) {
            if (extra == extra_end) {
                streams.next(more);
                extra = (const unsigned short *)more;
                extra_end = (const unsigned short *)(more + Streams8::WORDS);
            }
            int l = __builtin_ctz(ties), x = 0;
            unsigned short w = ((const unsigned short *)(words + i))[l];
            u64 u = (u64)(w >> 1) << 16 | *extra++;
            while (psi_table[x] <= u) x++;
            out[32 * i + l] = w & 1 ? -x : x;
        }
    }
}

// Block j of c comes from stream j + 1 alone. A byte gives a position and a sign, and
// positions that repeat are skipped.
static void sample_c(const Oracle &query, Record &rec) {
    memset(rec.cp.c, 0, sizeof rec.cp.c);
    for (int j0 = 0; j0 < P; j0 += 8) {
        Streams8 streams(query, 1 + j0);
        Z first[Streams8::WORDS];
        streams.next(first);
        for (int j = j0; j < min(j0 + 8, P); j++) {
            Streams8 rest = streams;
            Z more[Streams8::WORDS], *words = first;
            u64 used[2] = {0, 0};
            for (int e = 0, k = 0; e < WT; k++) {
                if (k == RATE) rest.next(words = more), k = 0;
                u8 b = ((const u8 *)&words[k / 8])[8 * (j - j0) + k % 8];
                int p = b >> 1, fresh = !(used[p >> 6] >> (p & 63) & 1);
                used[p >> 6] |= 1ULL << (p & 63);
                rec.c[j].pos[e] = p, rec.c[j].sg[e] = (b & 1) * 2 - 1;
                e += fresh;
            }
            for (int e = 0; e < WT; e++) rec.cp.c[j][rec.c[j].pos[e]] = rec.c[j].sg[e];
        }
    }
}

// ---- The queries

static void query1(Record &rec, const u8 tags[SLOTS][TAG]) {
    Oracle g(QUERY1);
    g.absorb(identifier, 32).absorb(rec.x, sizeof rec.x).absorb(tags, SLOTS * TAG);
    g.absorb(rec.d[0], DIGEST);
    static_assert(offsetof(Copy, psi2) == offsetof(Copy, psi1) + sizeof(Copy::psi1));
    sample_psi(g, rec.cp.psi1[0]);
    g.byte(0).squeeze(rec.chain[0], 32);
    for (K *k : {&rec.tau, &rec.xi, &rec.sigma, &rec.nu, &rec.kappa}) *k = g.element();
}

static void query2(Record &rec) {
    Oracle g(QUERY2);
    g.absorb(rec.chain[0], 32).absorb(rec.d[1], DIGEST).squeeze(rec.chain[1], 32);
    rec.r = g.element();
    rec.theta = g.element();
}

static void fill_digest_rows(Record &rec) {
    for (int n = 0; n < 3; n++)
        for (int l = 0; l < D; l++)
            rec.cp.digest[n][l] = !kHashed ? rec.e[n][l] - 128 : l < DIGEST ? rec.d[n][l] - 128 : 0;
}

static void query3(Record &rec) {
    Oracle g(QUERY3);
    g.absorb(rec.chain[1], 32).absorb(rec.fp, sizeof rec.fp).absorb(rec.d[2], DIGEST);
    sample_c(g, rec);
    g.byte(0).squeeze(rec.chain[2], 32);
    rec.a = g.element();
    rec.am = square_n(pow81(rec.a), 4);
    fill_digest_rows(rec);
}

// Returns u and writes the tag.
static K link_query(const Record &child, const K &s, u8 *tag) {
    Oracle g(LINK);
    g.absorb(child.chain[2], 32);
    if (kControl != SYMBOL_OUTSIDE_LINK) g.absorb(&s, sizeof s);
    if (!kHashed) g.absorb(child.e, sizeof child.e);
    g.squeeze(tag, TAG);
    return g.element();
}

static void expand_matrices() {
    Oracle g(MATRICES);
    for (i64 w : {(i64)q, (i64)M, (i64)D, (i64)KA}) g.word(w);
    g.squeeze(matrix_seed, 32);
    FV A((size_t)KA * CELLS);
    for (auto &x : A) x = g.field();
    setkey(A.data());
    auto centered251 = [&] {
        for (;;) {
            u8 b;
            g.squeeze(&b, 1);
            if (b < 251) return (i16)(b - 125);
        }
    };
    for (int n = 0; n < 2; n++) {
        table[n].assign(CELLS, 0);
        for (int i = 0; i < (n ? ROW_O : ROW_O + 16) * D; i++) table[n][i] = centered251();
    }
    for (int i = (ROW_O + 16) * D; i < ROW_Q * D; i++) table[0][i] = table[0][i - 16 * D];
}

// ---- Pages. Coefficient k of field lane a is at coef[16 k + a], and likewise for values.

constexpr int y_at(int j) { return j % 2 * 512; }       // y_j, in lane j / 2 of M_3
constexpr int v_at(int j) { return j % 2 * 512 + 384; } // v_j
constexpr int g_at(int j) { return 1024 + j % 2 * D; }  // g_j, in lane j / 2 of M_a
constexpr int X_LANE = 6, X_AT = 1024;                  // X of slot l, in lane 6 + l of M_a

// Positions that hold nothing are never written, so the buffers start at zero.
static void page_coefficients(const Body &b, int page, u64 *coef) {
    auto set = [&](int lane, int k, u64 v) { coef[16 * k + lane] = v; };
    const u64 *t = b.t[0][0];
    if (page == MA) {
        for (int k = 0; k < 1024; k += 8)
            for (int h = 0; h < 16; h += 8) {
                Z x[8];
                for (int i = 0; i < 8; i++) x[i] = _mm512_loadu_si512(t + (h + i) * 1024 + k);
                t88(x);
                for (int i = 0; i < 8; i++) _mm512_storeu_si512(coef + (k + i) * 16 + h, x[i]);
            }
        for (int j = 0; j < GATED; j++)
            for (int l = 0; l < D; l++) set(j / 2, g_at(j) + l, b.g[j][l]);
        for (int s = 0; s < SLOTS; s++)
            for (int n = 0; n < 3 * BASES; n++) set(X_LANE + s, X_AT + n, b.X[s][n / 3].a[n % 3]);
        set(8, 1024, b.nonce[0]);
    } else if (page == MB) {
        for (int j = 16; j < P1; j++)
            for (int k = 0; k < 1024; k++) set(2 * (j - 16) + k / 512, k % 512, t[j * 1024 + k]);
    } else if (page == M2 && kLate) {
        for (int k = 0; k < 1024; k++) set(0, k, t[P1 * 1024 + k]);
        set(0, 1024, b.nonce[1]);
    } else if (page == M2) {
        for (int k = 0; k < M; k++)
            for (int a = 0; a < 9; a++) set(a, k, b.f[a / 3 * M + k].a[a % 3]);
        set(9, 0, b.nonce[1]);
    } else {
        for (int l = 0; l < D; l++)
            for (int j = 0; j < P + 2; j++) {
                for (int c = 0; c < 3; c++) set(j / 2, y_at(j) + 3 * l + c, b.y[j][l].a[c]);
                if (j < P) set(j / 2, v_at(j) + l, b.v[j][l]);
            }
        set(15, 0, b.nonce[2]);
    }
}

// Values on H of sum_j alpha_j Y^(j+1), for the given number of lanes (Lemma 4(a)).
static void values_from_coefficients(const u64 *coef, u64 *value, int lanes) {
    memcpy(value + lanes, coef, 8 * lanes * (M - 1));
    memcpy(value, coef + lanes * (M - 1), 8 * lanes);
    ntt(value, M, lanes, 1);
}

// Fills the coefficients, the cells and the values of the field lanes of one page.
static void build_page(const Body &b, int page, u64 *coef, u64 *value, i16 *cells) {
    page_coefficients(b, page, coef);
    if (page == M2 && kLate) { // one lane in use
        static u64 h[M * 8];
        memset(h, 0, sizeof h);
        for (int k = 0; k < 1025; k++) h[(k + 1) * 8] = coef[k * 16];
        ntt(h, M, 8, 1);
        memset(cells, 0, 2 * CELLS);
        digits(h, M, 8, 8, cells, 0, 1, 0);
        for (int i = 0; i < M; i++) value[i * 16] = h[i * 8];
        return;
    }
    if (page != MB) {
        values_from_coefficients(coef, value, 16);
        digits(value, M, 16, 16, cells, 0, 1, 0);
        return;
    }
    memset(cells, 0, 2 * CELLS);
    static u64 h[648 * 8];
    if (kHashed) { // t_16 to t_19, on the odd rows
        memset(h, 0, sizeof h);
        for (int k = 0; k < 512; k++)
            _mm512_storeu_si512(h + (k + 1) * 8, fm8(_mm512_loadu_si512(coef + k * 16), BC(om[k + 1])));
        ntt(h, 648, 8, 1);
        digits(h, 648, 8, 8, cells, 1, 2, 0);
    }
    for (int s = 0; s < SLOTS; s++) {
        for (int n = 0; n < Copy::ROWS; n++) memcpy(cells + copy_row(s, n) * D, b.copy[s].row(n), 2 * D);
        for (int n = 0; n < 81; n++) memcpy(cells + psi2_row(s, n) * D, b.copy[s].psi2[n], 2 * D);
    }
    cells[2 * D - 1] = b.nonce[0] & 31; // lets a retry change A' M_b
    if (!kHashed) return;
    for (int i = 0; i < M; i++) {
        if (i & 1) {
            memcpy(value + i * 16, h + i / 2 * 8, 64);
        } else if (i % 16 < 4 || i <= copy_row(1, Copy::ROWS - 1)) {
            for (int a = 0; a < 8; a++) {
                i64 v = 0;
                for (int k = 7; k >= 0; k--) v = v * 64 + cells[i * D + 8 * a + k];
                value[i * 16 + a] = fq(v);
            }
        }
    }
}

// ---- Bits

// Writes the bits of v + offset on rows row, row + 1, ... and says whether they fit.
static bool write_bits(i16 *B, int row, int bits, const i64 *v, i64 offset, int lane = 0, int lanes = D) {
    offset *= forgery.one;
    Z all = ZI;
    for (int l = 0; l < lanes; l += 32) {
        Z x[4];
        for (int t = 0; t < 4; t++) all |= x[t] = AD(_mm512_loadu_si512(v + l + 8 * t), BC(offset));
        for (int b = 0; b < bits; b++) {
            unsigned mask = 0;
            for (int t = 0; t < 4; t++) mask |= (unsigned)_mm512_test_epi64_mask(x[t], BC(1LL << b)) << 8 * t;
            _mm512_storeu_si512(B + (row + b) * D + lane + l, _mm512_maskz_set1_epi16(mask, 1));
        }
    }
    return !_mm512_test_epi64_mask(all, BC(-(1LL << bits)));
}

// Splits the negacyclic reduction of an unreduced product into residue and quotient mod 251.
static void split251(const i64 *product, i64 *residue, i64 *quotient, bool alias) {
    for (int l = 0; l < D; l++) {
        int v = product[l] - product[l + D] + 251 * 65536;
        residue[l] = v % 251, quotient[l] = v / 251 - 65536;
        if (alias && residue[l] < 5) residue[l] += 251, quotient[l]--;
    }
}

static void write_complement(i16 *B, int row, const i64 *residue) {
    i64 rest[D];
    for (int l = 0; l < D; l++) rest[l] = -residue[l];
    write_bits(B, row, 8, rest, 250);
}

// out = B_3 applied to 16 rows of bits: e_{n+1} for n < 3, the statement for n = 3.
// quot receives the quotients by X^128 + 1, as coefficients of lanes 12 to 14 (stride 8).
static bool apply_B3(i16 *B, int n, u8 *out, u64 *quot) {
    i64 product[256], residue[D], quotient[D];
    tabfull(table[0].data(), B, ROW_O + 16 * n, ROW_O + 16 * n + 16, product);
    split251(product, residue, quotient, forgery.alias & (n < 3 ? 2 : 4));
    for (int l = 0; l < D; l++) out[l] = residue[l];
    if (quot)
        for (int l = 0; l < D; l++) quot[(n * D + l) * 8 + 2] = fq(product[l + D]);
    if (kHashed && n < 3) write_complement(B, ROW_EC + 8 * n, residue);
    return write_bits(B, ROW_QE + 8 * n, 8, quotient, 128);
}

typedef i64 Running[2][256]; // B_2 applied to the bits of the earlier rounds, unreduced

// The preimage e of round n + 1, from the commitments to its pages. False if a word has no
// zero among its top bits or a quotient is out of range.
static bool round_preimage(int n, const u64 *t, i16 *B, Running sum, u8 *e, u64 *quot) {
    int first = n ? n + 1 : 0, last = n + 2;
    bool ok = true;
    for (int p = first; p < last; p++)
        for (int r = 0; r < 3; r++) {
            i64 word[D], ones[D];
            for (int l = 0; l < D; l++) {
                word[l] = t[((p - first) * KA + r) * D + l];
                if ((forgery.alias & 8) && word[l] < 3663) word[l] += q;
                if ((forgery.alias & 16 << p) && !l) word[l] ^= 1;
                ones[l] = -__builtin_popcountll(word[l] >> (48 - (1 << TOP_BITS)));
            }
            write_bits(B, row_p(p, r), 48, word, 0);
            int row = ROW_TOP + (p * 3 + r) * TOP_BITS;
            ok &= write_bits(B, row, TOP_BITS, ones, (1 << TOP_BITS) - 1) || forgery.alias;
        }
    i64 product[2][256];
    tabfull(table[0].data(), B, first * 144, last * 144, product[0], table[1].data(), product[1]);
    for (int r = 0; r < 2; r++) {
        i64 residue[D], quotient[D];
        for (int l = 0; l < 256; l++) sum[r][l] += product[r][l];
        split251(sum[r], residue, quotient, forgery.alias & 1);
        if (quot)
            for (int l = 0; l < D; l++) quot[(QUOT_O + (2 * n + r) * D + l) * 8 + 1] = fq(sum[r][l + D]);
        write_bits(B, ROW_O + 16 * n + 8 * r, 8, residue, 0);
        write_complement(B, ROW_OC + 16 * n + 8 * r, residue);
        ok &= write_bits(B, ROW_Q + (2 * n + r) * 10, 10, quotient, 512);
    }
    return apply_B3(B, n, e, quot) && ok;
}

// (K3), with the bits that show it.
static bool range_bits(const Body &b, i16 *B) {
    bool ok = true;
    for (int j = 0; j < GATED; j++) {
        i64 g[64];
        for (int k = 0; k < 64; k++) g[k] = ce(k ? sb(b.g[j][k], b.g[j][D - k]) : b.g[j][0]);
        ok &= write_bits(B, ROW_G + j / 2 * G_BITS, G_BITS, g, 1LL << (G_BITS - 1), j % 2 * 64, 64);
        i64 slack = norm_bound(j % 6) * forgery.one - g[0];
        ok &= slack >= 0 && slack < (1 << 27);
        for (int l = 0; l < 27; l++) B[(ROW_S + j) * D + l] = slack >> l & 1;
    }
    for (int s = 0; s < SLOTS; s++)
        for (int n = 0; n < 5; n++) {
            i64 v[D];
            for (int l = 0; l < D; l++)
                v[l] = ce(n ? b.v[8 * s + 1 + n][l] : ad(b.v[8 * s][l], mu(64, b.v[8 * s + 1][l])));
            ok &= write_bits(B, row_v(s, n), v_bits(n), v, 1LL << (v_bits(n) - 1));
        }
    return ok;
}

static void split_planes(const vector<int> &z, i16 *z0, i16 *z1) {
    for (int i = 0; i < CELLS; i++) {
        int low = ((z[i] + 32) & 63) - 32;
        z0[i] = low, z1[i] = (z[i] - low) >> 6;
    }
}

// out = sum_j c_j a_j as a polynomial of degree below 256, modulo q, with a_j[l] = a(j, l)
// and ternary c_j.
template <class Fn> static void combine(const Copy &cp, Fn a, u64 *out) {
    alignas(64) static i64 padded[P][3 * D];
    static short shift[P][D];
    int plus[P], minus[P];
    for (int j = 0; j < P; j++) {
        for (int l = 0; l < D; l++) padded[j][D + l] = a(j, l);
        int x = 0, y = D;
        for (int g = 0; g < 4; g++) {
            Z c = _mm512_loadu_si512(cp.c[j] + 32 * g);
            for (unsigned m = _mm512_cmpgt_epi16_mask(c, ZI); m; m &= m - 1)
                shift[j][x++] = D - 32 * g - __builtin_ctz(m);
            for (unsigned m = _mm512_cmplt_epi16_mask(c, ZI); m; m &= m - 1)
                shift[j][--y] = D - 32 * g - __builtin_ctz(m);
        }
        plus[j] = x, minus[j] = y;
    }
    for (int h = 0; h < 256; h += 64) {
        Z sum[8];
        for (auto &x : sum) x = ZI;
        for (int j = 0; j < P; j++) {
            for (int e = 0; e < plus[j]; e++) {
                int k = shift[j][e] + h;
                if (k <= 64 || k >= 256) continue;
                for (int u = 0; u < 8; u++) sum[u] = AD(sum[u], _mm512_loadu_si512(padded[j] + k + 8 * u));
            }
            for (int e = minus[j]; e < D; e++) {
                int k = shift[j][e] + h;
                if (k <= 64 || k >= 256) continue;
                for (int u = 0; u < 8; u++) sum[u] = SB(sum[u], _mm512_loadu_si512(padded[j] + k + 8 * u));
            }
        }
        for (int u = 0; u < 8; u++) _mm512_storeu_si512(out + h + 8 * u, csq(nr1(sum[u])));
    }
}
