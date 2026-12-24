// Objects, Verify and the decider.
#pragma once
#include "validator.h"

// What stays on chain for a node, and the record that Verify derives from it.
struct Node {
    u8 x[SLOTS][D];
    u8 kept[3][D];                 // the digests d_n in the first 21 bytes (riding: the preimages e_n)
    shared_ptr<Node> child[SLOTS]; // null if the slot is cut
    K s[SLOTS];                    // for active slots
    u8 tag[SLOTS][TAG];            // for cut slots
    K fp[SLOTS];                   // for cut slots
    int height = 0;

    bool derived = false, in_range = false;
    int visit = 0;
    Record rec;
    KV I; // with u = s = 0
};

struct Object {
    shared_ptr<Node> node; // null for the dummy
    shared_ptr<Body> body;
    Record rec;
    KV I;
};

static bool below_q(const void *p, size_t bytes) {
    bool ok = true;
    for (size_t i = 0; i < bytes / 8; i++) ok &= ((const u64 *)p)[i] < q;
    return ok;
}
static bool at_most_250(const void *p, size_t bytes) {
    u8 top = 0;
    for (size_t i = 0; i < bytes; i++) top = max(top, ((const u8 *)p)[i]);
    return top <= 250;
}

int nodes_derived = 0;

// Derives the records from the bottom up. False if a public field is out of range.
static bool derive(Node &n) {
    if (n.derived) return n.in_range;
    bool ok = at_most_250(n.x, sizeof n.x) && (kHashed || at_most_250(n.kept, sizeof n.kept)) &&
              below_q(n.fp, sizeof n.fp) && below_q(n.s, sizeof n.s);
    ok |= kControl == NO_PUBLIC_RANGES;
    for (auto &child : n.child)
        if (child) ok &= derive(*child);
    Record &rec = n.rec;
    rec.s = rec.u = K();
    memcpy(rec.x, n.x, sizeof rec.x);
    for (int k = 0; k < 3; k++) {
        if (kHashed)
            memcpy(rec.d[k], n.kept[k], DIGEST);
        else
            memcpy(rec.e[k], n.kept[k], D), blake3_128(rec.e[k], rec.d[k]);
    }
    u8 tag[SLOTS][TAG];
    K u[SLOTS];
    for (int s = 0; s < SLOTS; s++) {
        if (n.child[s])
            u[s] = link_query(n.child[s]->rec, n.s[s], tag[s]);
        else
            memcpy(tag[s], n.tag[s], TAG);
    }
    query1(rec, tag);
    query2(rec);
    validator.prepare(rec);
    for (int s = 0; s < SLOTS; s++) {
        rec.fp[s] = n.fp[s];
        if (!n.child[s]) continue;
        rec.fp[s] = validator.fingerprint(rec, n.child[s]->I, n.child[s]->rec.cp) + u[s] * validator.L[pos(BASE_U)] +
                    n.s[s] * validator.L[pos(CELL_S)];
    }
    query3(rec);
    validator.entry(rec, n.I);
    nodes_derived++;
    n.derived = true;
    return n.in_range = ok;
}

// Replaces the child in slot s of a derived node by its tag and fingerprint.
static void cut(Node &n, int s) {
    link_query(n.child[s]->rec, n.s[s], n.tag[s]);
    n.fp[s] = n.rec.fp[s], n.s[s] = K(), n.child[s] = nullptr;
}

static void forget_records(Node &top) {
    static int visit = 0;
    visit++;
    auto walk = [](auto &self, Node &n) -> void {
        if (n.visit == visit) return;
        n.visit = visit, n.derived = false;
        for (auto &c : n.child)
            if (c) self(self, *c);
    };
    walk(walk, top);
}

// ---- The decider

struct PageBuffers {
    alignas(64) u64 coef[4][16 * M], value[5][16 * M]; // value[4] is the wire column
    u64 *coef_of[4] = {coef[0], coef[1], coef[2], coef[3]};
};
static PageBuffers own_pages;
static Column own_cells[6], scratch_bits;

static void allocate_columns() {
    for (auto &c : own_cells) c.assign(CELLS, 0);
    scratch_bits.assign(CELLS, 0);
}

enum PageTest { PAGES_OK, RETRY, TOO_LONG }; // RETRY: a 48-bit word or a quotient fails its test

// Builds the pages of round n + 1, computes e and adds the round to the sum.
static PageTest own_preimage(const Body &b, int n, Running sum, u8 *e) {
    int first = n ? MB + n : MA, pages = n ? 1 : 2;
    Hat cells;
    for (int p = first; p < first + pages; p++) {
        build_page(b, p, own_pages.coef[p - MA], own_pages.value[0], own_cells[p].data());
        cells.w.push_back(own_cells[p].data());
    }
    static u64 t[2 * KA * D];
    names(cells, t, 3);
    bool bits_ok = round_preimage(n, t, scratch_bits.data(), sum, e, nullptr);
    for (auto w : cells.w)
        if (squared_norm(w) > S0) return TOO_LONG;
    return bits_ok ? PAGES_OK : RETRY;
}

static bool preimage_matches(const u8 *e, const Record &rec, int n) {
    if (!kHashed) return !memcmp(e, rec.e[n], D);
    u8 d[32];
    blake3_128(e, d);
    return !memcmp(d, rec.d[n], DIGEST);
}

static i64 largest_cell(const vector<int> &z) {
    int low = 0, high = 0;
    for (int x : z) low = min(low, x), high = max(high, x);
    return max<i64>(high, -(i64)low);
}

// Splits z into own_cells[Z0], own_cells[Z1] and tests the decider's bounds.
static bool z_is_small(const vector<int> &z) {
    if (largest_cell(z) >= Z_CAP) return false;
    split_planes(z, own_cells[Z0].data(), own_cells[Z1].data());
    if (kControl == NO_PLANE_CAP) { // only (K1): the norm of z is at most beta
        double norm = 0;
        for (int x : z) norm += (double)x * x;
        return sqrt(norm) <= sqrt(S0) + 64 * sqrt(S1);
    }
    return squared_norm(own_cells[Z0].data()) <= S0 && squared_norm(own_cells[Z1].data()) <= S1;
}

static bool body_form_ok(const Body &b) {
    int top = 0;
    for (size_t i = 0; i < sizeof b.copy / 2; i++) top = max(top, abs(((const i16 *)b.copy)[i]));
    return top <= COPY_CAP && below_q((const Messages *)&b, sizeof(Messages));
}

// The left sides Az, z(r) and psi z of (K4), from the planes in own_cells.
struct Folded {
    u64 t[KA][D], v[D];
    K y[D];
    Folded(const Record &rec, const K *L) {
        Hat planes;
        planes.w = {own_cells[Z0].data(), own_cells[Z1].data()};
        static u64 t2[2][KA][D];
        names(planes, t2[0][0]);
        i64 v2[2][D];
        pins(planes, rec.cp.psi1[0], rec.cp.psi2[0], v2[0]);
        K y2[2][D];
        for (int i = 0; i < 2; i++) yeval(planes.w[i], L, y2[i]);
        for (int l = 0; l < D; l++) {
            for (int r = 0; r < KA; r++) t[r][l] = ad(t2[0][r][l], mu(64, t2[1][r][l]));
            v[l] = fq(v2[0][l] + 64 * v2[1][l]);
            y[l] = y2[0][l] + y2[1][l].s(64);
        }
    }
};

static int decide(const Record &rec, const KV &I, const Body &b) {
    assert(forgery.one == 1 && !forgery.alias);
    if (!body_form_ok(b)) return BAD_BODY_FORM;
    int bad = 0;
    Running sum = {};
    u8 e[D];
    for (int n = 0; n < 3; n++) {
        PageTest pages = own_preimage(b, n, sum, e);
        if (pages == TOO_LONG) bad |= BAD_PAGE_NORM;
        if (pages == RETRY) bad |= BAD_WORD;
        if (!preimage_matches(e, rec, n)) bad |= BAD_DIGEST;
    }
    Evaluator check(I, b, own_pages.coef_of);
    run_program(check);
    bad |= check.bad;
    if (!range_bits(b, scratch_bits.data())) bad |= BAD_RANGE;
    if (!z_is_small(b.z)) return bad | BAD_Z_SIZE;

    KV L = lagrange(rec.r, M);
    Folded left(rec, L.data());
    u64 right[256];
    auto compare = [&](auto term, auto expected, int failure) {
        combine(rec.cp, term, right);
        for (int l = 0; l < D; l++)
            if (sb(right[l], right[l + D]) != expected(l)) bad |= failure;
    };
    for (int r = 0; r < KA; r++)
        compare([&](int j, int l) { return b.t[j][r][l]; }, [&](int l) { return left.t[r][l]; }, BAD_FOLD_T);
    for (int c = 0; c < 3; c++)
        compare([&](int j, int l) { return b.y[j][l].a[c]; }, [&](int l) { return left.y[l].a[c]; }, BAD_FOLD_Y);
    compare([&](int j, int l) { return b.v[j][l]; }, [&](int l) { return left.v[l]; }, BAD_FOLD_V);
    for (int n = 0; n < 2; n++) {
        K y[D];
        yeval(table[n].data(), L.data(), y);
        if (memcmp(y, b.y[P + n], sizeof y)) bad |= BAD_TABLE;
    }
    return bad;
}

static int verify(const Object &o) {
    if (!derive(*o.node)) return BAD_PUBLIC_RANGE;
    return decide(o.node->rec, o.node->I, *o.body);
}

// P_o(a), straight from the definition.
static K plain_symbol(const Record &rec, const Body &b) {
    split_planes(b.z, own_cells[Z0].data(), own_cells[Z1].data());
    for (int p = MA; p <= M3; p++) build_page(b, p, own_pages.coef[p - MA], own_pages.value[0], own_cells[p].data());
    KV L = lagrange(rec.a, M), am = powers(kpw(rec.a, M), 2 * D);
    K lane[6][D], s;
    for (int n = 0; n < 6; n++) yeval(own_cells[n].data(), L.data(), lane[n]);
    for (int l = 0; l < D; l++) {
        K z = lane[Z0][l] + lane[Z1][l].s(SYMBOL_RADIX);
        s += am[l] * (z + T_POW[1] * lane[MA][l] + T_POW[2] * lane[MB][l]);
        s += am[D + l] * (lane[M2][l] + T_POW[1] * lane[M3][l]);
    }
    return s;
}

// The fixed body of an empty slot. Its record has tau = 0, c = 0 and psi = 0.
Object dummy;
K dummy_symbol;

static void make_dummy() {
    dummy.body = make_shared<Body>();
    Record &rec = dummy.rec = Record();
    Oracle g(DUMMY);
    for (K *k : {&rec.xi, &rec.sigma, &rec.nu, &rec.kappa, &rec.r, &rec.a}) *k = g.element();
    rec.am = kpw(rec.a, M);
    KV L = lagrange(rec.r, M);
    for (int n = 0; n < 2; n++) yeval(table[n].data(), L.data(), dummy.body->y[P + n]);
    Running sum = {};
    for (int n = 0; n < 3; n++) {
        PageTest t = own_preimage(*dummy.body, n, sum, rec.e[n]);
        assert(t == PAGES_OK);
        blake3_128(rec.e[n], rec.d[n]);
    }
    fill_digest_rows(rec);
    dummy.I = plain_entry(rec);
    dummy_symbol = plain_symbol(rec, *dummy.body);
}

static void setup() {
    mallopt(M_MMAP_THRESHOLD, 1 << 30); // keep large buffers mapped between merges
    mallopt(M_TRIM_THRESHOLD, 1 << 30);
    init0();
    test_oracle();
    if (kHashed) {
        u32 zero[16] = {0}, out[8];
        trace_call(nullptr, 0, B3_IV, zero, B3_START, out);
    }
    expand_matrices();
    make_psi_table();
    close_program();
    compute_identifier();
    validator.compile();
    allocate_columns();
    make_dummy();
}
