// Merge: fills the columns and runs the three rounds.
#pragma once
#include "verify.h"

// Ways to cheat. With any of them but WRONG_SUM the prover moves f so that its sum is the right
// one. A cheat changes the value before the digest that covers it, so that the digest fits.
enum Cheat {
    HONEST,
    FALSE_STATEMENT,
    NON_BIT_WITNESS,
    HASH_BIT,
    HASH_CARRY,
    WRONG_SYMBOL,
    LOW_NORM,
    WRONG_SUM,      // a false statement, with f = Phi
    SOLVED_Y,       // a false statement, and one entry of y_j chosen so that (V4) is zero
    CHANGED_T,      // t_j is not the commitment to column j
    CHANGED_V,      // v_j is not psi W_j
    LARGE_V,        // the same, out of range
    LARGE_G,        // an autocorrelation is out of range
    FLIPPED_BIT,    // one bit of a column B is flipped
    HASH_XOR,       // an output bit that only its XOR triple reads is flipped
    CARRY_OF_TWO,   // the carry cells (0, 1) are written as (2, 0)
    FALSE_POWER,    // X_15 is not X_14^128 in slot 1, and s follows it
    FALSE_X,        // X_16 differs from its cell of I
    FORGED_ENTRY,   // an own value in the copy repairs the (V4) of the child in slot 0
    FORGED_PSI,     // one cell of psi in the copy is changed
    FALSE_GATE,     // the output of a gate repairs the (V4) of the child in slot 0
    LONG_COPY,      // slot 1 holds the dummy, with large cells in place of psi = 0
    LARGE_CELL,     // one cell of a wire column is above the cap on z
    KEEP_BAD_WORD,  // round 2 keeps a nonce at which a 48-bit word fails its test
    OTHER_PREIMAGE, // one d_n is the hash of another string than e_n
    HASH_RECORDED,  // the parent of such a node proves the hash of that string
    BAD_CHILD,      // the columns are honest, and an input is not valid
    ZERO_CHILD,     // slot 1 has I_one = 0 and an all-zero child
    ADOPT,          // slot 1 holds the dummy and is presented as an active child
    OTHER_SPLIT,    // z is split into planes in another way (legitimate)
    IDLE_ROW,       // an idle row repairs the (V4) of the child in slot 0
    HEAVY_DIGITS,   // the wire columns have large digits (legitimate, if z passes)
    LATE_TOP,       // the top coefficient of p shifts the sum
    LATE_RECOMMIT,  // the late column is changed and committed again after r
    LATE_ALTER,     // the late column is changed after r
};

struct MergeOptions {
    Cheat cheat = HONEST;
    int alias_slot[SLOTS] = {0, 0}, alias_own = 0; // see Forgery
    shared_ptr<Node> adopted;                      // for ADOPT
    int heavy_cells = 0;                           // for HEAVY_DIGITS
    int at = 0, size = 0;     // the column, row or round that a cheat changes; for LONG_COPY, cells
    bool cross_check = false; // compare the validator with the plain definitions
};

constexpr int MAX_TRIES = 64; // per round

enum Phase {
    PAGES,
    SYMBOLS,
    CHILD_PROGRAM,
    COMMIT,
    BITS_WIRES,
    AUTOCORRELATION,
    OWN_PAGES,
    PSI,
    WEIGHTS,
    FACTORS,
    PRODUCTS,
    BIT_TEST,
    LATE_COLUMN,
    EVALUATE,
    FOLD_Z,
    OWN_CHECK,
    PHASES
};
const char *PHASE_NAME[PHASES] = {
    "pages",   "symbol",  "child program", "commit",   "bits, wires", "g",     "own pages", "psi, v",
    "weights", "factors", "products",      "claim 56", "late column", "y, fp", "z",         "own check"};

// For a cheating prover. With n = q^2 + q + 1, the square of x^((n+1)/2) is x times its norm.
static bool square_root(const K &x, K &root) {
    K y = kpw(kpw(x, q), (q + 1) / 2) * x;
    u64 norm = (y * y * kinv(x)).a[0], guess = pw(norm, ((q - 1) / 16 + 1) / 2);
    for (int i = 0; i < 16; i++, guess = mu(guess, om[M / 16]))
        if (mu(guess, guess) == norm) return root = y.s(inv(guess)), true;
    return false;
}

class Prover {
  public:
    double time[PHASES];
    int bad; // failed tests of the inputs (low bits) and of the merge itself (from bit 16)

    Prover() {
        for (auto &c : W) c.assign(CELLS, 0);
        for (auto &c : W) all.push_back(c.data());
    }

    Object merge(const Object &left, const Object &right, const MergeOptions &options) {
        opt = options, bad = 0, clock = now_ms();
        memset(time, 0, sizeof time);
        out = Object{make_shared<Node>(), make_shared<Body>()};
        slot[0].child = &left, slot[1].child = &right;
        K symbol[SLOTS];
        for (int s = 0; s < SLOTS && opt.cross_check; s++)
            symbol[s] = plain_symbol(slot[s].child->rec, *slot[s].child->body);
        for (int s = 0; s < SLOTS; s++) read_child(s);
        for (int s = 0; s < SLOTS && opt.cross_check; s++) assert(symbol[s] == slot[s].rec.s);
        commit(gated_columns());
        for (int s = 0; s < SLOTS; s++) fill_bits_and_wires(s);
        commit(other_columns());
        if (cheats(CHANGED_T) && opt.at < P1) body().t[opt.at][7][5] ^= 1;
        round1();
        compute_phi();
        round2();
        round3();
        finish();
        return out;
    }

  private:
    struct Slot {
        const Object *child;
        Record rec;                // the child's, with s and u
        KV true_I;                 // for a cheat that forges the copy and keeps the true fingerprint
        KV I, packed, La, wire[4]; // packed: the lanes of P_o collapsed at a^m; wire: a, b, c, I
        unique_ptr<Evaluator> run;
        PageBuffers pages;
        u64 quot[8 * M];
    } slot[SLOTS];
    MergeOptions opt;
    Object out;
    Column W[P];
    vector<const i16 *> all;
    u8 tags[SLOTS][TAG];
    Running sum;
    unique_ptr<Weights> weights;
    K phi[3 * M];
    K late_shift;
    mt19937_64 random{1};
    double clock;

    void tick(Phase p) {
        double t = now_ms();
        time[p] += t - clock, clock = t;
    }
    bool cheats(Cheat c) const { return opt.cheat == c; }
    Body &body() { return *out.body; }
    static vector<int> gated_columns() {
        vector<int> j;
        for (int n = 0; n < GATED; n++) j.push_back(n / 6 * 8 + n % 6);
        return j;
    }
    static vector<int> other_columns() {
        vector<int> j = {BITS, WIRES, 8 + BITS, 8 + WIRES};
        for (int n = 16; n < P1; n++) j.push_back(n);
        return j;
    }
    Hat columns(const vector<int> &js) const {
        Hat h;
        for (int j : js) h.w.push_back(all[j]);
        return h;
    }
    void commit(const vector<int> &js) {
        static u64 t[P][KA][D];
        names(columns(js), t[0][0]);
        for (size_t n = 0; n < js.size(); n++) memcpy(body().t[js[n]], t[n], sizeof t[0]);
        tick(COMMIT);
    }
    void psi_values(const vector<int> &js) {
        static i64 v[P][D];
        pins(columns(js), out.rec.cp.psi1[0], out.rec.cp.psi2[0], v[0]);
        for (size_t n = 0; n < js.size(); n++)
            for (int l = 0; l < D; l++) body().v[js[n]][l] = fq(v[n][l]);
    }

    // The first six columns, the symbol, the link query and the child's program.
    void read_child(int s) {
        Slot &k = slot[s];
        const Body &child = *k.child->body;
        Column *Q = W + 8 * s;
        if (!body_form_ok(child)) bad |= BAD_BODY_FORM;
        if (largest_cell(child.z) >= Z_CAP) bad |= BAD_Z_SIZE;
        split_planes(child.z, Q[Z0].data(), Q[Z1].data());
        if (cheats(OTHER_SPLIT)) Q[Z0][77] += 64, Q[Z1][77]--;
        for (int p = MA; p <= M3; p++) build_page(child, p, k.pages.coef[p - MA], k.pages.value[p - MA], Q[p].data());
        tick(PAGES);

        k.rec = k.child->rec, k.I = k.child->I;
        KV am = powers(k.rec.am, D + 1), scaled(D), part(M);
        if (cheats(FALSE_POWER) && s) k.I[pos(15)] = am[D] += K(1);
        K factor[6] = {K(1), K(SYMBOL_RADIX), T_POW[1], T_POW[2], am[D], am[D] * T_POW[1]};
        k.packed.assign(M, K());
        for (int n = 0; n < 6; n++) {
            vscale(scaled.data(), am.data(), factor[n], D);
            contract(Q[n].data(), scaled.data(), part.data());
            vadd(k.packed.data(), part.data(), M);
        }
        k.La = lagrange(k.rec.a, M);
        k.rec.s = vdot(k.La.data(), k.packed.data(), M);
        if (cheats(WRONG_SYMBOL)) k.rec.s += K(1);
        k.rec.u = link_query(k.rec, k.rec.s, tags[s]);
        if (cheats(ADOPT) && s) link_query(opt.adopted->rec, K(), tags[s]);
        k.I[pos(BASE_U)] = k.rec.u, k.I[pos(CELL_S)] = k.rec.s;
        Node &node = *out.node;
        node.s[s] = k.rec.s, node.child[s] = k.child->node;
        memcpy(node.tag[s], tags[s], TAG);
        if (node.child[s]) node.height = max(node.height, node.child[s]->height + 1);
        tick(SYMBOLS);

        if (cheats(FORGED_PSI)) k.rec.cp.psi2[3][5]++;
        if (cheats(LONG_COPY) && s) fill_n(k.rec.cp.psi2[0], opt.at, opt.size);
        auto run = [&](K quadratic_shift) {
            k.run.reset(new Evaluator(k.I, child, k.pages.coef_of));
            k.run->quadratic_shift = quadratic_shift;
            run_program(*k.run);
        };
        run(K());
        // The term of claim 56 is one gate, the quadratic site times this own value.
        K &weight = k.I[pos(program.own_index.at({KAPPA_KERNEL, E_BITS, 0, 0}))];
        if ((cheats(IDLE_ROW) || cheats(FALSE_GATE)) && !s) { // shift the site until (V4) is zero
            K shift = k.run->v4 * kinv(weight);
            run(kLate ? shift.s(inv(M)) : shift);
            for (int g = 0; g < program.gates && cheats(FALSE_GATE); g++)
                if (k.run->b[g] == weight) k.run->a[g] -= k.run->quadratic_shift;
        }
        if (cheats(FORGED_ENTRY)) k.true_I = k.I;
        if (cheats(FORGED_ENTRY) && !s) { // (V4) is affine in the own value
            K before = k.run->v4;
            weight += K(1), run(K());
            weight -= K(1) + before * kinv(k.run->v4 - before), run(K());
        }
        bad |= k.run->bad;
        memcpy(body().X[s], k.run->base, sizeof body().X[s]);
        if (cheats(FALSE_X)) body().X[s][BASE_U] += K(1);
        body().copy[s] = k.rec.cp;
        tick(CHILD_PROGRAM);
    }

    void fill_bits_and_wires(int s) {
        Slot &k = slot[s];
        const Body &child = *k.child->body;
        Column *Q = W + 8 * s;
        i16 *B = Q[BITS].data();
        bool zero_child = cheats(ZERO_CHILD) && s;
        forgery = {!zero_child, opt.alias_slot[s]};

        Running running = {};
        for (int n = 0; n < 3; n++) {
            u8 e[D];
            const u64 *t = body().t[8 * s + (n ? MB + n : MA)][0];
            if (!round_preimage(n, t, B, running, e, k.quot) || !preimage_matches(e, k.rec, n)) bad |= BAD_DIGEST;
            if (!kHashed) continue;
            i16 *H[4] = {W[16].data(), W[17].data(), W[18].data(), W[19].data()};
            u32 block[32], first[8], second[8];
            memcpy(block, cheats(HASH_RECORDED) && !s ? k.rec.e[n] : e, D);
            trace_call(H, 6 * s + 2 * n, B3_IV, block, B3_START, first);
            trace_call(H, 6 * s + 2 * n + 1, first, block + 16, B3_END_ROOT, second);
            if (cheats(HASH_BIT) && s + n == 0) H[1][40 * D + 9] ^= 1;
            if (cheats(HASH_CARRY) && s + n == 0) H[0][40 * D + 3] ^= 1;
            int last = hashing.output_lane + 7;
            if (cheats(HASH_XOR) && s + n == 0) H[last / D][40 * D + last % D] ^= 1;
            if (cheats(CARRY_OF_TWO) && s + n == 0)
                for (auto &eq : hashing.equations) {
                    auto carry = [&](int j) -> i16 & { return H[0][j % 32 * D + j / 32]; };
                    if (eq.carries < 2 || !carry(eq.first_carry + 1)) continue;
                    carry(eq.first_carry) = 2, carry(eq.first_carry + 1) = 0;
                    break;
                }
        }

        // The payload: a random witness and its statement.
        u8 *x = out.rec.x[s];
        do {
            for (int i = 0; i < 16 * D; i += 32) {
                u32 bits = zero_child ? 0 : random();
                _mm512_storeu_si512(B + ROW_W * D + i, _mm512_maskz_set1_epi16(bits, 1));
            }
        } while (!apply_B3(B, 3, x, k.quot));
        bool false_statement = cheats(FALSE_STATEMENT) || cheats(WRONG_SUM) || cheats(SOLVED_Y);
        if (false_statement || (opt.cheat >= LATE_TOP && !s)) x[7] = (x[7] + 1) % 251;
        if (cheats(NON_BIT_WITNESS)) B[ROW_W * D + 9] = 2, apply_B3(B, 3, x, k.quot);
        if (zero_child) memset(x, 128, D);
        if (!range_bits(child, B)) bad |= BAD_RANGE;
        forgery = {};
        if (cheats(FLIPPED_BIT) && s == opt.at % 2) B[opt.at * D + opt.at % 27] ^= 1;

        // Quotients by X^128 + 1 for claims 1 to 3.
        u64 product[256];
        for (int r = 0; r < KA; r++) {
            combine(k.rec.cp, [&](int j, int l) { return child.t[j][r][l]; }, product);
            for (int l = 0; l < D; l++) k.quot[(QUOT_T + r * D + l) * 8] = product[l + D];
        }
        for (int e = 0; e < 3; e++) {
            combine(k.rec.cp, [&](int j, int l) { return child.y[j][l].a[e]; }, product);
            for (int l = 0; l < D; l++) k.quot[(QUOT_Y + 3 * l + e) * 8 + 1] = product[l + D];
        }
        i64 psi_z[3 * D];
        for (int i = 0; i < CELLS; i++) scratch_bits[i] = child.z[i];
        pinfull(scratch_bits.data(), k.rec.cp.psi1[0], k.rec.cp.psi2[0], psi_z);
        combine(k.rec.cp, [&](int j, int l) { return child.v[j][l]; }, product);
        for (int l = 0; l < D; l++) {
            k.quot[(QUOT_V + l) * 8] = sb(fq(psi_z[l + D] - psi_z[l + 2 * D]), product[l + D]);
            k.quot[(QUOT_V + D + l) * 8] = fq(psi_z[l + 2 * D]);
        }

        for (int n = 0; n < 3; n++) k.wire[n].assign(M, K());
        auto &a = k.wire[0], &b = k.wire[1], &c = k.wire[2];
        for (int g = 0; g < program.gates; g++) {
            int row = gate_row(g);
            a[row] = k.run->a[g], b[row] = k.run->b[g], c[row] = k.run->c[g];
        }
        for (int u = 0; u < SLOTS * D; u++) a[NQ_STEP * u] = child.y[8 * (u / D) + BITS][u % D];
        for (size_t h = 0; h < hashing.tests.size(); h++) {
            auto &t = hashing.tests[h];
            int row = 2 * (SLOTS * D + h);
            a[row] = child.y[16][t.a];
            if (t.b != NO_LANE) b[row] = child.y[16][t.b];
            if (t.b_weighed_here) c[row] = k.I[program.hash_weight_at[h]];
        }
        if (cheats(IDLE_ROW) && !s) { // solve a (a - 1) L_u = shift on some idle row u
            for (int u = NQ - 1;; u--) {
                K root, discriminant = K(1) + (k.run->quadratic_shift * kinv(k.run->LQ[u])).s(4);
                if (!square_root(discriminant, root)) continue;
                a[NQ_STEP * u] = (K(1) + root).s(q / 2 + 1);
                break;
            }
        }
        k.wire[3] = k.I;
        static u64 quot_values[8 * M];
        values_from_coefficients(k.quot, quot_values, 8);
        u64 *value = k.pages.value[4];
        for (int i = 0; i < M; i++) {
            for (int n = 0; n < 4; n++) memcpy(value + i * 16 + 3 * n, k.wire[n][i].a, 24);
            memcpy(value + i * 16 + 12, quot_values + i * 8, 32);
        }
        digits(value, M, 16, 16, Q[WIRES].data(), 0, 1, 0);
        for (int i = 0; i < opt.heavy_cells; i++) { // the same values, with other digits
            i16 *cell = &Q[WIRES][i % M * D + i / M * 8];
            int sign = random() & 1 ? 1 : -1;
            cell[0] += sign * 640, cell[1] -= sign * 10;
        }
        if (cheats(LARGE_CELL) && !s) Q[WIRES][0] += 64 * 140, Q[WIRES][1] -= 140;
        tick(BITS_WIRES);

        for (int n = 0; n < 6; n++) {
            i64 g[D];
            acorr(Q[n].data(), g);
            for (int l = 0; l < D; l++) body().g[6 * s + n][l] = fq(g[l]);
        }
        if (cheats(LOW_NORM)) body().g[6 * s + opt.at][0] -= 1000;
        if (cheats(LARGE_G)) body().g[6 * s + M2][3] = ad(body().g[6 * s + M2][3], 1 << 27);
        tick(AUTOCORRELATION);
    }

    // Tries nonces until the pages of round n + 1 pass and then(), run at the new digest, agrees.
    template <class Fn> void with_retries(int n, Fn then) {
        forgery.alias = opt.alias_own;
        for (u64 &nonce = body().nonce[n] = 0;; nonce++) {
            Running next;
            memcpy(next, sum, sizeof sum);
            PageTest pages = own_preimage(body(), n, next, out.rec.e[n]);
            bool last = nonce + 1 == MAX_TRIES || pages == TOO_LONG;
            if (cheats(KEEP_BAD_WORD) && n == 1) {
                if (pages != RETRY) continue;
                last = true;
            }
            if (pages == RETRY && !last) continue;
            if (cheats(OTHER_PREIMAGE) && n == opt.at) out.rec.e[n][3] = (out.rec.e[n][3] + 1) % 251;
            blake3_128(out.rec.e[n], out.rec.d[n]);
            tick(OWN_PAGES);
            bool ok = then() && pages == PAGES_OK;
            if (!ok && !last && !bad && cheats(HONEST)) continue;
            if (!ok) bad |= BAD_RANGE << 16;
            memcpy(sum, next, sizeof sum);
            break;
        }
        forgery = {};
    }

    void round1() {
        memset(sum, 0, sizeof sum);
        with_retries(0, [&] {
            query1(out.rec, tags);
            psi_values(gated_columns()), psi_values(other_columns());
            tick(PSI);
            return range_bits(body(), scratch_bits.data());
        });
    }

    // ---- Phi, as a sum of products of two or three polynomials

    vector<Term> terms;
    vector<KV> pool = vector<KV>(120, KV(M));
    int pool_used, pool_kept;
    enum Form { VALUES = 0, COEFFICIENTS = 1 };

    K *buffer() { return pool.at(pool_used++).data(); }
    K *zeros() { return (K *)memset((void *)buffer(), 0, sizeof(K) * M); }
    K *collapse(const i16 *column, const KV &powers_, K scale) { // scale W<b>
        K w[D], *p = buffer();
        vscale(w, powers_.data(), scale, D);
        contract(column, w, p);
        return p;
    }
    void term(const K *a, const K *b, Form form = VALUES) { terms.push_back({{a, form}, {b, 0}, {0, 0}}); }
    void term(const K *a, const K *b, const K *c) { terms.push_back({{a, 0}, {b, 0}, {c, 0}}); }
    void flush() { // adds the pending terms and frees their buffers
        tick(FACTORS);
        polysum(terms, nullptr);
        terms.clear(), pool_used = pool_kept;
        tick(PRODUCTS);
    }

    // Sums over both slots that share one weight.
    struct Shared {
        K *T0, *T1, *B, *B_slack, *wire[4], *t_high[2], *even_rows, *late_t;
        KV xi_inverse, binary, Lkappa;
    } sh;

    void compute_phi() {
        const Record &c = out.rec;
        weights.reset(new Weights(c));
        auto &w = *weights;
        tick(WEIGHTS);
        pool_used = 0;
        sh.xi_inverse = powers(kinv(c.xi), D);
        sh.binary.assign(D, K());
        for (int l = 0; l < 27; l++) sh.binary[l] = K(1 << l);
        sh.Lkappa = kHashed ? w.Lkappa : lagrange(c.kappa, M);
        sh.T0 = collapse(table[0].data(), w.xi, 1), sh.T1 = collapse(table[1].data(), w.xi, 1);
        for (K **p : {&sh.B, &sh.B_slack, &sh.t_high[0], &sh.t_high[1], &sh.even_rows, &sh.late_t}) *p = zeros();
        for (K *&p : sh.wire) p = zeros();
        if (kHashed)
            for (int i = 0; i < M; i += 2) sh.even_rows[i] = w.kernel_site(BILINEAR, 0);
        pool_kept = pool_used;

        for (int s = 0; s < SLOTS; s++) slot_terms(s);
        if (kHashed) hash_terms();
        K *on_c = buffer();
        memcpy(on_c, w.row[ON_C].data(), sizeof(K) * M);
        if (kHashed)
            vaxpy(on_c, w.row[ON_ODD_GATES].data(), MINUS, M);
        else
            vaxpy(on_c, sh.Lkappa.data(), K() - w.tau[E_GATES], M);
        term(w.row[ON_T0_B].data(), sh.T0, sh.B);
        term(w.row[ON_T1_B].data(), sh.T1, sh.B);
        term(w.row[ON_B].data(), sh.B);
        term(w.row[ON_B_SLACK].data(), sh.B_slack);
        term(w.row[ON_A].data(), sh.wire[0]);
        term(w.row[ON_B_WIRE].data(), sh.wire[1]);
        term(on_c, sh.wire[2]);
        term(w.row[ON_I].data(), sh.wire[3]);
        for (int h = 0; h < 2 && kHashed; h++) term(w.row[ON_T_LOW + h].data(), sh.t_high[h]);
        if (kLate) {
            K *p = zeros();
            vaxpyr(p + M - 1, w.fold_t.data(), K(inv(M)), 1024);
            term(p, sh.late_t, COEFFICIENTS);
        }
        tick(FACTORS);
        polysum(terms, phi);
        terms.clear();
        tick(PRODUCTS);
        add_claim56();
        tick(BIT_TEST);
    }

    void slot_terms(int s) {
        auto &w = *weights;
        auto &tau = w.tau;
        Slot &k = slot[s];
        Evaluator &run = *k.run;
        Column *Q = W + 8 * s;
        K ts = s ? w.tau_slot : K(1), c_xi[P];
        for (int j = 0; j < P; j++) c_xi[j] = eval_row(k.rec.cp.c[j], w.xi.data()) * ts;

        // Claims 49-54.
        K *at_xi[6];
        for (int n = 5; n >= 0; n--) {
            at_xi[n] = collapse(Q[n].data(), w.xi, ts);
            term(at_xi[n], collapse(Q[n].data(), sh.xi_inverse, tau[E_NORM + n]));
            if (n == 2) flush();
        }

        // Claims 2 to 6, left sides.
        K *z = buffer(), *u = buffer(), *psi1 = buffer(), *psi2 = buffer();
        for (int i = 0; i < 16; i++) psi1[i] = eval_row(k.rec.cp.psi1[i], w.xi.data()) * tau[E_V];
        for (int i = 0; i < 81; i++) psi2[i] = eval_row(k.rec.cp.psi2[i], w.xi.data());
        for (int i = 16; i < M; i++) psi1[i] = psi1[i - 16];
        for (int i = 81; i < M; i++) psi2[i] = psi2[i - 81];
        K8 wy = bc8(tau[E_Y]), w0 = bc8(ts * tau[E_TABLE]), w1 = bc8(ts * tau[E_TABLE + 1]);
        for (int i = 0; i < M; i += 8) {
            K8 low = ld8(at_xi[Z0] + i), high = ld8(at_xi[Z1] + i);
            for (int e = 0; e < 3; e++) low.a[e] = csq(fo(AD(low.a[e], _mm512_slli_epi64(high.a[e], 6))));
            st8(z + i, low);
            A8 t;
            kmac(t, low, wy), kmac(t, ld8(sh.T0 + i), w0), kmac(t, ld8(sh.T1 + i), w1);
            st8(u + i, fin8(t));
        }
        vscale(k.packed.data(), k.packed.data(), ts * tau[E_SYMBOL], M);
        KV Lr = lagrange(run.base[8], M);
        if (cheats(ZERO_CHILD) && s) Lr.assign(M, K()); // ker(0, 1) = 0
        term(Lr.data(), u);
        term(psi1, psi2, z);
        term(k.La.data(), k.packed.data());
        flush();

        // The bit column, the wires, and the lifted row, coset, quadratic and bilinear sites.
        vadd(sh.B, collapse(Q[BITS].data(), w.xi, ts), M);
        vadd(sh.B_slack, collapse(Q[BITS].data(), sh.binary, ts), M);
        K *scaled[4];
        for (int n = 0; n < 4; n++) {
            scaled[n] = buffer();
            vscale(scaled[n], k.wire[n].data(), ts, M);
            vadd(sh.wire[n], scaled[n], M);
        }
        K *on_mb = buffer(), *quadratic = zeros(), *second = buffer(), *x = buffer();
        memcpy(on_mb, w.row[ON_MB].data(), sizeof(K) * M);
        for (int g = 0; g < SLOTS; g++) {
            vscale(x, run.L324.data(), w.kernel_site(COSET324, g), 324);
            for (int i = 0; i < 324; i++) on_mb[2 * g + 4 * i] += x[i];
            vscale(x, run.L81.data(), w.kernel_site(COSET81, g), 81);
            for (int i = 0; i < 81; i++) on_mb[2 * g + 16 * i] += x[i];
        }
        term(on_mb, collapse(Q[MB].data(), run.geo[XI], ts));
        vscale(x, run.LQ.data(), w.kernel_site(QUADRATIC, 0) * ts, NQ);
        for (int i = 0; i < NQ; i++) quadratic[NQ_STEP * i] = x[i];
        const K *a = k.wire[0].data(), *b = k.wire[1].data();
        for (int i = 0; i < M; i++) second[i] = a[i] - K(1);
        if (kHashed) {
            vaxpy(second, b, run.base[4] + run.base[4], M);
            term(sh.even_rows, k.wire[3].data(), scaled[0]);
            term(sh.even_rows, k.wire[2].data(), scaled[1]);
            term(w.row[ON_ODD_GATES].data(), a, scaled[1]);
        } else {
            vscale(scaled[1], scaled[1], tau[E_GATES], M);
            term(sh.Lkappa.data(), a, scaled[1]);
        }
        term(quadratic, a, second);
        for (int i = 0; i < M && kHashed; i += 8) { // sum of c'_j times the lanes of t'_16, ...
            Z lane[8];
            for (int t = 0; t < 8; t++) lane[t] = _mm512_load_si512(k.pages.value[1] + (i + t) * 16);
            t88(lane);
            for (int h = 0; h < 2; h++) {
                A8 t;
                K8 old = ld8(sh.t_high[h] + i);
                for (int e = 0; e < 3; e++) t.s[2 * e] = old.a[e];
                for (int j = 16; j < P1; j++) fmac(t, bc8(c_xi[j]), lane[2 * (j - 16) + h]);
                st8(sh.t_high[h] + i, fin8(t));
            }
        }
        flush();
        if (kLate)
            for (int i = 0; i < M; i++) sh.late_t[i] += c_xi[P - 1].s(k.pages.value[2][i * 16]);

        // Weights on the coefficients of field lanes, eight lanes at a time.
        K over_m = ts.s(inv(M));
        for (int page : {WIRES, MA, M2, M3})
            for (int first = 0; first < 16; first += 8) coefficient_terms(s, page, first, over_m, c_xi);
    }

    void coefficient_terms(int s, int page, int first, K over_m, const K *c_xi) {
        auto &w = *weights;
        Slot &k = slot[s];
        K *weight[8] = {0}, *lane[8];
        // Coefficient j has the factor Y^(m-1-j), so the lists are written backwards.
        auto add = [&](int a, int at, const K *list, K scale, int n) {
            K *&p = weight[a - first];
            if (!p) p = zeros();
            vaxpyr(p + M - 1 - at, list, scale, n);
        };
        int from = page == MA ? 1024 : 0, to = page == M2 ? 1 : page == M3 ? 1024 : M;
        for (int a = first; a < first + 8; a++) {
            auto &fixed = w.coefficient[page_index(page)][a];
            if (!fixed.empty()) add(a, from, fixed.data() + from, over_m, to - from);
        }
        for (size_t i = 0; i < program.sites.size(); i++) {
            auto &site = program.sites[i];
            if (site.kind != GEOMETRIC || site.page != page || site.lane / 8 != first / 8) continue;
            auto &geo = k.run->geo[site.shape];
            add(site.lane, site.at, geo.data(), w.site[i] * over_m, geo.size());
        }
        const u64 m_inv = inv(M);
        for (int j = 0; j < P; j++) {
            if (page == M3 && j / 16 == first / 8) add(j / 2, y_at(j), w.fold_yv.data(), c_xi[j].s(m_inv), 512);
            if (page == MA && j / 8 == first / 8) add(j, 0, w.fold_t.data(), c_xi[j].s(m_inv), 1024);
        }
        for (int a = 0; a < 8; a++)
            if (weight[a]) term(weight[a], lane[a] = buffer(), COEFFICIENTS);
        if (terms.empty()) return;
        const u64 *value = k.pages.value[page_index(page)] + first;
        for (int i = 0; i < M; i += 8) {
            Z x[8];
            for (int t = 0; t < 8; t++) x[t] = _mm512_load_si512(value + (i + t) * 16);
            t88(x);
            for (int t = 0; t < 8; t++)
                if (weight[t]) st8(lane[t] + i, {{x[t], ZI, ZI}});
        }
        flush();
    }

    // The terms that are linear in hash lanes. Lanes with the same offset share a weight.
    void hash_terms() {
        auto &w = *weights;
        static vector<KV> word(32, KV(M)), at_offset(32, KV(M)), single(19, KV(M));
        static KV message(M);
        for (int u = 0; u < CALLS; u++) {
            K x = w.call[u];
            for (int i = 0; i < 32; i++, x += x)
                for (int o = 0; o < 32; o++) word[o][32 * u + (i + o) % 32] = x;
        }
        for (int i = 0; i < 32 * CALLS; i++) {
            K4 sum[32] = {}, bytes = {};
            for (int g = 0; g < 16; g++) {
                Z cells = _mm512_loadu_si512(&W[16 + g / 4][i * D + g % 4 * 32]);
                unsigned set = _mm512_test_epi16_mask(cells, cells);
                if (!g) {
                    set &= ~0u << CARRY_LANES;
                    for (unsigned y = set >> MESSAGE_LANE & 0xffff; y; y &= y - 1)
                        bytes += load4(&w.xi[4 * __builtin_ctz(y)]);
                }
                for (; set; set &= set - 1) {
                    int n = 32 * g + __builtin_ctz(set);
                    sum[hashing.offset[n]] += load4(&w.word[n]);
                }
            }
            for (int o = 0; o < 32; o++) at_offset[o][i] = reduce4(sum[o]);
            message[i] = reduce4(bytes);
            for (int j = 0; j < 19; j++) {
                int n = j < CARRY_LANES ? j : hashing.output_lane + j - CARRY_LANES;
                single[j][i] = K(W[16 + n / D][i * D + n % D]);
            }
        }
        for (int o = 0; o < 32; o++) {
            term(word[o].data(), at_offset[o].data());
            if (o % 4 == 3) flush();
        }
        term(w.message_rows.data(), message.data());
        for (int j = 0; j < 19; j++) {
            auto &rows = j < CARRY_LANES ? w.carry_rows[j] : w.output_rows[j - CARRY_LANES];
            term(rows.data(), single[j].data());
            if (j % 8 == 6 || j == 18) flush();
        }
    }

    // The bracket of claim 56 vanishes on H. Its quotient by Y^m - 1 comes from one coset.
    void add_claim56() {
        auto &w = *weights;
        const Record &c = out.rec;
        KV LQ = kHashed ? w.LQ : lagrange(c.nu, NQ), quotient(M);
        for (int s = 0; s < SLOTS; s++) bitq(all[8 * s + BITS], &LQ[s * D], quotient.data());
        if (kHashed) {
            static vector<int> a, b, x;
            if (a.empty())
                for (auto &t : hashing.tests) a.push_back(t.a), b.push_back(t.b), x.push_back(t.out);
            KV with_sigma(a.size());
            vscale(with_sigma.data(), &LQ[SLOTS * D], c.sigma, a.size());
            quadq({all.begin() + 16, all.begin() + P1}, a, b, x, &LQ[SLOTS * D], with_sigma.data(), quotient.data());
        }
        static u64 lanes[8 * M];
        static FV unshift;
        if (unshift.empty())
            for (u64 g = 1, step = inv(GS); unshift.size() < M; g = mu(g, step)) unshift.push_back(g);
        for (int i = 0; i < M; i++) memcpy(lanes + 8 * i, quotient[i].a, 24);
        ntt(lanes, M, 8, -1);
        K8 scale = bc8(w.tau[E_BITS].s(inv(sb(pw(GS, M), 1))));
        for (int i = 0; i < M; i += 8) {
            Z x[8];
            for (int t = 0; t < 8; t++) x[t] = _mm512_loadu_si512(lanes + 8 * (i + t));
            t88(x);
            A8 t;
            fmac(t, {{x[0], x[1], x[2]}}, _mm512_loadu_si512(&unshift[i]));
            st8(&quotient[i], mul8(fin8(t), scale));
        }
        static K product[3 * M];
        polysum({{{quotient.data(), COEFFICIENTS}, {sh.Lkappa.data(), 0}, {0, 0}}}, product);
        vadd(phi + M, product, 2 * M);
        vaxpy(phi, product, MINUS, 2 * M);
    }

    // ---- Rounds 2 and 3

    // Proposition 15: Phi = C_0 / m + Y^(2m+1) p + (Y^m - 1)(g0 + Y^m g1).
    void fill_late_column(K error, bool commit_again) {
        alignas(64) static u64 lanes[16 * M];
        K constant = phi[0] + phi[M] + phi[2 * M];
        for (int i = 0; i < M; i++) {
            K p = i < M - 1 ? phi[i + 1] + phi[M + i + 1] + phi[2 * M + i + 1] : K() - late_shift;
            K g0 = K() - phi[i], g1 = g0 - phi[M + i];
            if (!i) g0 += constant + late_shift + error, g1 += constant + late_shift;
            u64 *x = lanes + 16 * i;
            memcpy(x, p.a, 24), memcpy(x + 3, g0.a, 24), memcpy(x + 6, g1.a, 24), memset(x + 9, 0, 56);
        }
        ntt(lanes, M, 16, 1);
        digits(lanes, M, 16, 16, W[P - 1].data(), 0, 1, 0);
        if (commit_again) names(columns({P - 1}), body().t[P - 1][0]);
        psi_values({P - 1});
    }

    void round2() {
        Record &c = out.rec;
        late_shift = K();
        if (!cheats(HONEST) && !cheats(WRONG_SUM)) { // C_0 does not depend on r
            c.r = K(3, 1);
            KV I = plain_entry(c);
            Evaluator own(I, body(), own_pages.coef_of);
            run_program(own);
            K shift = own.constant.s(inv(M)) - phi[0] - phi[M] - phi[2 * M];
            (cheats(LATE_TOP) ? late_shift : phi[0]) += shift;
        }
        if (kLate)
            fill_late_column(K(), true), tick(LATE_COLUMN);
        else
            memcpy((void *)body().f, phi, sizeof body().f);
        if (cheats(CHANGED_T) && opt.at == P1) body().t[opt.at][7][5] ^= 1;
        with_retries(1, [] { return true; });
        query2(c);
        validator.prepare(c);
        for (int j = 0; j < P + 2; j++) yeval(j < P ? all[j] : table[j - P].data(), validator.L, body().y[j]);
        for (int s = 0; s < SLOTS; s++) {
            const KV &I = cheats(FORGED_ENTRY) ? slot[s].true_I : slot[s].I;
            const Copy &cp = cheats(FORGED_PSI) ? slot[s].child->rec.cp : slot[s].rec.cp;
            out.node->fp[s] = c.fp[s] = validator.fingerprint(c, I, cp);
        }
        auto own_v4 = [&] {
            KV I;
            validator.entry(c, I);
            page_coefficients(body(), M3, own_pages.coef[3]);
            Evaluator own(I, body(), own_pages.coef_of);
            run_program(own);
            return own.v4;
        };
        if (cheats(SOLVED_Y)) { // (V4) is affine in this entry
            K &y = body().y[opt.at][96], before = own_v4();
            y += K(1);
            y -= K(1) + before * kinv(own_v4() - before);
        }
        if (cheats(CHANGED_V)) body().v[opt.at][1] ^= 1;
        if (cheats(LARGE_V)) body().v[opt.at][1] = ad(body().v[opt.at][1], 1 << 30);
        if (cheats(LATE_RECOMMIT) || cheats(LATE_ALTER)) {
            K error = K() - own_v4() * kinv((validator.r[M] - K(1)).s(M));
            fill_late_column(error, cheats(LATE_RECOMMIT));
            yeval(all[P - 1], validator.L, body().y[P - 1]);
        }
        if (cheats(ADOPT)) { // choose s so that the adopted node has the dummy's fingerprint
            u8 tag[TAG];
            Node &n = *opt.adopted;
            K u = link_query(n.rec, K(), tag);
            K fp = validator.fingerprint(c, n.I, n.rec.cp) + u * validator.L[pos(BASE_U)];
            out.node->s[1] = (c.fp[1] - fp) * kinv(validator.L[pos(CELL_S)]);
            out.node->child[1] = opt.adopted;
        }
        tick(EVALUATE);
    }

    void round3() {
        with_retries(2, [&] {
            query3(out.rec);
            fold(all, out.rec.c, body().z.data());
            tick(FOLD_Z);
            return z_is_small(body().z);
        });
    }

    void finish() {
        Record &c = out.rec;
        validator.entry(c, out.I);
        if (opt.cross_check) {
            assert(out.I == plain_entry(c));
            for (int s = 0; s < SLOTS; s++) assert(c.fp[s] == plain_fingerprint(c, slot[s].I, slot[s].rec.cp));
        }
        Evaluator own(out.I, body(), own_pages.coef_of); // Corollary 8
        run_program(own);
        bad |= own.bad << 16;
        Node &node = *out.node;
        memcpy(node.x, c.x, sizeof c.x);
        memset(node.kept, 0, sizeof node.kept);
        for (int n = 0; n < 3; n++) memcpy(node.kept[n], kHashed ? c.d[n] : c.e[n], kHashed ? DIGEST : D);
        tick(OWN_CHECK);
    }
};
