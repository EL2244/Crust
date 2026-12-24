// The record relation of the three schemes, and the batch argument for it.
#pragma once
#include <memory>
#include "argument.h"

enum Scheme { FINISH_SIGN, SIGN_FINISH, CLUE };
const Shape FLOW_SHAPE(64, SPLIT2), CLUE_SHAPE(1024, SPLIT3);
constexpr u32 STEP = (Q - 1) / 1024, TOPS = (Q - 1) / 8192;    // G', and the number of values of a rounded word

struct Params {
    Scheme scheme; int n, colors; const Shape &S; int logn, levels, records, elements, forms;
    Params(Scheme s, int n, int colors = 1)
        : scheme(s), n(n), colors(colors), S(s == CLUE ? CLUE_SHAPE : FLOW_SHAPE), logn(log2i(n)), levels(log2i(colors)),
          records(n / S.N), elements(1 + S.l + 4 * levels), forms(s == FINISH_SIGN ? 20 : s == SIGN_FINISH ? 5 : 6) {}
    bool flow() const { return scheme != CLUE; }
    bool allowed() const { return n == 1 << logn && n >= 256 && n <= 1 << 15 && n >= S.N * colors && colors == 1 << levels && levels <= (flow() ? 0 : 2); }
};
struct ColorKeys {                                   // the public vectors D_1 and D_2
    Poly d[2][4], hat[2][4];
    ColorKeys() { Stream g = Oracle(DOMAIN("color vectors")).stream(); for (int l = 0; l < 2; l++) for (int t = 0; t < 4; t++) { g.uniform(d[l][t].data(), D); hat[l][t] = multiplier(d[l][t].data()); } }
};
const ColorKeys COLOR;

// Uniform linear forms on a ticket and 32 further words. The clue's one form over E is six forms over F_q.
struct Forms {
    int count = 0, elements = 0; size_t len = 0; Buf<u32> m;    // Montgomery form
    Forms() {}
    Forms(Stream g, int count, int elements, int ticket_only) : count(count), elements(elements), len(elements * D + 32), m(count * len) {
        g.uniform(m.p, m.n);
        for (int j = 0; j < ticket_only; j++) memset(m.p + j * len + elements * D, 0, 128);
    }
    void apply(const u32 *const *ticket, const u32 *extra, u32 *out, int upto = 99) const {
        for (int j = 0; j < count && j < upto; j++) {
            V e = _mm512_setzero_si512(), o = e;
            for (int t = 0; t <= elements; t++) {
                const u32 *x = t < elements ? ticket[t] : extra, *y = m.p + j * len + t * D;
                if (x) for (int i = 0; i < (t < elements ? D : 32); i += 32) {
                    V p0 = ld(x + i), p1 = ld(x + i + 16), r0 = ld(y + i), r1 = ld(y + i + 16);
                    e = trim(a64(e, a64(m32(p0, r0), m32(p1, r1))));
                    o = trim(a64(o, a64(m32(odd(p0), odd(r0)), m32(odd(p1), odd(r1)))));
                }
            }
            out[j] = hsum(vredc(e, o));
        }
    }
};

// What an oracle on the salt gives. Each value has its own stream.
struct Salted {
    const Params &p; Digest salt; Poly c, chat, xi[3], smear; Buf<u32> eta, eta_hat; Forms forms; bool stop = false;
    Stream stream(u64 name, u64 index = 0) const { return Oracle(DOMAIN("salt stream")).put(salt).put(name).put(index).stream(); }
    Salted(const Params &p, const Digest &salt, bool transform = true) : p(p), salt(salt), eta((size_t)p.S.N * D) {
        int N = p.S.N;
        if (p.scheme == SIGN_FINISH) {               // the weight is made of the digits of alpha
            const u32 radix[5] = {64, 64, 64, 80, 96};
            u32 alpha[12 * 32]; Poly term, shifted;
            stream(0).uniform(alpha, 12 * 32);
            c.fill(0); c[0] = 1;
            for (int j = 0; j < 12; j++) for (int l = 0; l < 5; l++) {
                term.fill(0);
                for (int b = 0; b < 32; b++) {
                    u32 &a = alpha[32 * j + b];
                    if (!l && a == Q - 1) stop = true;
                    term[N * b] = lift((int)(a % radix[l]) - (int)radix[l] / 2); a /= radix[l];
                }
                rotate(shifted.data(), term.data(), -(1 + 5 * j + l)); padd(c.data(), c.data(), shifted.data());
            }
        } else {
            stream(0).shorts(c.data(), D);
            if (p.scheme == FINISH_SIGN) for (int b = 0; b < 32; b++) c[N * b] = !b;
        }
        chat = multiplier(c.data());
        stream(1).uniform(eta.p, eta.n);
        if (transform) { eta_hat.resize(eta.n); p.S.forward(eta.p, eta_hat.p); pscale(eta_hat.p, eta_hat.p, toM(inverse(N)), eta.n); }
        forms = Forms(stream(2), p.forms, p.elements, p.scheme == FINISH_SIGN ? 2 : p.scheme == CLUE ? 6 : 0);
        if (p.colors > 1) {
            Stream g = stream(3);
            for (Poly &x : xi) g.uniform(x.data(), D);
            g.read(smear.data(), 4 * D);
            for (u32 &x : smear) x &= 8191;
        }
    }
    Poly zeta(int record) const { Poly r; stream(4, record).uniform(r.data(), D); return r; }      // C words for each slot
    Poly dither(int record) const { Poly r; stream(5, record).uniform(r.data(), D); return r; }    // G(salt, i)
};
inline void rounded(const u32 *top, u32 *U) { for (int m = 0; m < D; m++) U[m] = (8192ull * top[m] + 4096) % Q; }

// The tree of colors over the elements B_0 of m records: the digits at each node, and the shared element.
struct Joined {
    std::vector<Poly> x[2], top; bool stop = false;  // x[l][4 node + t]; top holds the high bits of the rounded root
    Joined(const Params &p, const Salted &s, const u32 *B0) {
        std::vector<Poly> level(p.records);
        for (int r = 0; r < p.records; r++) memcpy(level[r].data(), B0 + (size_t)r * D, 4 * D);
        for (int l = 0; l < p.levels; l++) {
            std::vector<Poly> up(level.size() / 2);
            x[l].resize(2 * level.size());
            for (size_t v = 0; v < level.size(); v++) {
                Poly rest, t;
                if (l || v & 1) padd(level[v].data(), level[v].data(), s.xi[l + (l ? v & 1 : 0)].data());
                u32 *out[3] = {rest.data(), x[l][2 * v].data(), x[l][2 * v + 1].data()};
                stop |= !SPLIT2.apply(level[v].data(), out);
            }
            for (size_t v = 0; v < up.size(); v++) {
                up[v].fill(0);
                for (int t = 0; t < 4; t++) pmuladd(up[v].data(), hat(x[l][4 * v + t].data()).data(), COLOR.hat[l][t].data());
                intt(up[v].data());
            }
            level = up;
        }
        top = level;
        for (Poly &v : top) for (int m = 0; m < D; m++) v[m] = (v[m] + (p.colors > 1 ? s.smear[m] : 0)) >> 13;
    }
};
inline void shared_element(const Params &p, const Salted &s, const u32 *top, u32 *U) {
    rounded(top, U);
    if (p.colors > 1) psub(U, U, s.smear.data());
}

// The public data of a batch. Everything here but the argument is read by the schemes.
struct Batch {
    Bytes fields;                                    // what the scheme adds to the salt's input, with the counter
    Digest S0, salt;
    std::vector<u32> top;                            // the elements U, 18 bits for each word
    std::vector<u32> f;                              // fingerprints (the late forms, in sign-then-finish)
    std::vector<u32> B0, P;                          // the clue only
    Bytes listed; std::vector<Digest> ld; Digest early_hash; std::vector<u32> early;    // sign-then-finish only
    Bytes argument;
};

struct ERing {                                       // helpers for elements of R with coefficients in E
    template <class F> static Table map(const Table &a, F f) { Table r(D); for (int k = 0; k < 6; k++) f(r.c(k), a.c(k)); return r; }
    static Table adjoint_mul(const Table &a, const u32 *c) {     // c* a
        Poly t; adjoint(t.data(), c); Poly m = multiplier(t.data());
        return map(a, [&](u32 *r, const u32 *x) { ring_mul(r, x, m); });
    }
    static Table scale(const Table &a, const E &s) { Table r(D); EM m = prepare(bc(s)); for (int i = 0; i < D; i += 16) r.store(i, a.load(i) * m); return r; }
    static void accumulate(Table &r, const Table &a) { for (int i = 0; i < D; i += 16) r.store(i, r.load(i) + a.load(i)); }
    // out[a] = sum_b weight[b] <phi, X^(ma[a] mb[b]) e>.
    static Table correlate(const Table &phi, const Table &e, const Table &weight, const std::vector<int> &ma, const std::vector<int> &mb) {
        Table x = map(phi, [](u32 *r, const u32 *a) { memcpy(r, a, 4 * D); ntt(r); });
        Table y = map(e, [](u32 *r, const u32 *a) { adjoint(r, a); ntt(r); }), psi(2 * D), out(ma.size());
        for (int i = 0; i < D; i += 16) x.store(i, x.load(i) * y.load(i));
        for (int k = 0; k < 6; k++) { intt(x.c(k)); memcpy(psi.c(k), x.c(k), 4 * D); negate(psi.c(k) + D, x.c(k), D); }
        for (size_t a = 0; a < ma.size(); a++) {
            EV s = vzero();
            for (size_t b = 0; b < mb.size(); b += 16) {
                V at = _mm512_and_si512(_mm512_mullo_epi32(bc(ma[a]), ld((const u32 *)&mb[b])), bc(2 * D - 1));
                EV v;
                for (int k = 0; k < 6; k++) v.c[k] = _mm512_i32gather_epi32(at, psi.c(k), 4);
                s = s + v * weight.load(b);
            }
            out.set(a, hsum(s));
        }
        return out;
    }
};

// Both parties run the same steps. The prover is given the tickets, as one table of n elements for each part.
struct Argument {
    const Params &p; const Shape &S; Channel ch; int R; size_t words;
    std::unique_ptr<Commitment> first, second;
    Point pin; std::vector<E> pins;
    std::vector<Buf<u32>> ticket, table, z;          // table: the committed words; z: the z_i, regrouped
    std::vector<u32> product, high, bar;             // P_i, its high half, and hi(P_i + zeta_i)
    std::unique_ptr<Salted> salted; std::unique_ptr<Joined> joined; Forms late;
    // For tests: tamper is called before the digits are committed, and probe at three later or earlier points.
    enum Stage { PINNING, SUMMING, MERGING };
    std::function<void(Argument &, Batch &)> tamper; std::function<void(Stage)> probe; int spoil = -1; bool press_on = false;

    Argument(const Params &p, std::vector<Buf<u32>> tickets) : p(p), S(p.S), R(p.n / 256), words((size_t)p.n * D), ticket(std::move(tickets)) {}
    Argument(const Params &p, const Bytes &proof) : p(p), S(p.S), ch(proof), R(p.n / 256), words((size_t)p.n * D) {}
    int tables() const { return p.elements + S.l + 1 + p.flow(); }
    int small_rows() const { return std::max(1, p.n / 8192); }     // the low bits of the B_0, in the two flows
    int rows(int t) const { return t == p.elements + S.l + 1 ? small_rows() : R; }
    std::unique_ptr<Commitment> commit(int from, int to) {
        std::vector<const u32 *> row; int count = 0;
        for (int t = from; t < to; t++) for (int r = 0; r < rows(t); r++, count++) if (ch.proving) row.push_back(table[t].p + ((size_t)r << COLS));
        auto c = std::make_unique<Commitment>(ch, 0, count);
        if (ch.proving) c->commit(row);
        ch.send(c->root);
        return c;
    }
    // Steps 1 and 2: commit to the tickets and pin them.
    void commit_tickets(Batch &b) {
        ch.absorb(&p.scheme, 4); ch.absorb(&p.n, 4); ch.absorb(&p.colors, 4);
        ch.round();
        if (ch.proving) {
            table.resize(tables());
            for (int t = 0; t < p.elements; t++) { table[t].resize(words); pscale(table[t].p, ticket[t].p, R2, words); }
        }
        first = commit(0, p.elements);
        pin = ch.round().point(COLS);
        pins.assign(p.elements * R, ZERO);
        if (ch.proving) { Table e = eq_table(pin.data(), COLS); for (int i = 0; i < p.elements * R; i++) pins[i] = dot(e, 0, table[i / R].p + ((size_t)(i % R) << COLS), e.n); }
        if (probe) probe(PINNING);
        for (E &v : pins) ch.send(v);
        ch.round();
        b.S0 = ch.state;
    }
    static Digest salt_of(const Digest &S0, const Bytes &fields) {
        Channel c; c.state = S0; c.absorb(fields.data(), fields.size()); c.round();
        return c.state;
    }
    // The salt, and the prover's packing. False on a stop word: the caller steps the counter in b.fields.
    bool pack(Batch &b) {
        b.salt = salt_of(b.S0, b.fields);
        salted = std::make_unique<Salted>(p, b.salt);
        if (salted->stop && !press_on) return false;
        if (!ch.proving) {
            if (!p.flow()) { joined = std::make_unique<Joined>(p, *salted, b.B0.data()); return !joined->stop; }
            return true;
        }
        int N = S.N, C = S.C, dg = p.elements, l = S.l;
        size_t rec = (size_t)N * D;
        z.resize(l);
        for (int t = 0; t <= l; t++) { table[dg + t].resize(words); if (t) z[t - 1].resize(words); }
        if (p.flow()) { table[dg + l + 1].resize((size_t)small_rows() << COLS); table[dg + l + 1].zero(); }
        std::vector<u32> B0((size_t)p.records * D);
        product.assign(p.n * C, 0); high.assign(p.n * C, 0); bar.assign(p.n * 32, 0);
        Buf<u32> zi(rec);
        for (int r = 0; r < p.records; r++) {
            u32 *x[4];
            for (int t = 0; t <= l; t++) x[t] = table[dg + t].p + r * rec;
            if (!S.pack(ticket[0].p + r * rec, salted->chat, salted->eta_hat.p, x, &B0[(size_t)r * D])) return false;
            for (int t = 0; t < l; t++) {
                S.backward(x[t + 1], zi.p, 1);
                for (int i = 0; i < N; i++) {
                    size_t at = r * rec + (size_t)i * D;
                    S.regroup(zi.p + (size_t)i * D, z[t].p + at);
                    S.bracket(ticket[1 + t].p + at, z[t].p + at, &product[(r * N + i) * C], &high[(r * N + i) * C]);
                }
            }
            if (!p.flow()) { for (int t = 0; t <= l; t++) for (int m = 0; m < D; m++) x[t][m] = lift((int)(m % S.split.beta[t]) - (int)S.split.beta[t] / 2); continue; }
            Poly zeta = salted->zeta(r);             // row 0 of a record's digits holds the split of P_i + zeta_i
            for (int m = 0; m < D; m++) {
                u32 v = add(product[r * D + m], zeta[m]), w = B0[r * D + m];
                if (v == Q - 1 || w == Q - 1) return false;
                bar[r * D + m] = v / STEP;
                x[0][m] = lift((int)(v / STEP) - 512); x[1][m] = lift((int)(v % 1536) - 768); x[2][m] = lift((int)(v % STEP / 1536) - 640);
                table[dg + l + 1][(size_t)r * D + m] = w & 127; table[dg + l + 1][((size_t)p.records + r) * D + m] = w >> 7 & 63;
            }
        }
        if (p.flow()) { b.top = B0; for (u32 &w : b.top) w >>= 13; return true; }
        joined = std::make_unique<Joined>(p, *salted, B0.data());
        if (joined->stop) return false;
        b.B0 = B0; b.top.clear();
        for (Poly &v : joined->top) b.top.insert(b.top.end(), v.begin(), v.end());
        for (int i = 0; i < p.n; i++) for (int t = 0; t < 4 * p.levels; t++) {
            Poly y = color_factor(i, t);
            S.bracket(ticket[1 + l + t].p + (size_t)i * D, y.data(), &product[i * C], &high[i * C]);
        }
        b.P = product;
        return true;
    }
    Poly color_factor(int slot, int t) const {       // +- X^-i x, regrouped, for part t of the ticket's color keys
        Poly y, r; int l = t / 4;
        rotate(y.data(), joined->x[l][4 * (slot / S.N >> (l + 1)) + t % 4].data(), -(slot % S.N) + l * D);
        S.regroup(y.data(), r.data());
        return r;
    }
    void fingerprints(const Forms &forms, std::vector<u32> &out, const Bytes &listed) const {
        out.assign(p.n * forms.count, 0);
        for (int i = 0; i < p.n; i++) if (listed.empty() || listed[i]) {
            const u32 *t[12];
            for (int e = 0; e < p.elements; e++) t[e] = ticket[e].p + (size_t)i * D;
            forms.apply(t, &bar[i * 32], &out[i * forms.count]);
        }
    }
    // A term whose weights are the same table of N elements for every record, up to a factor.
    void record_term(Merge &m, int tb, const Table &factor, const Table *T, std::function<Table(const Table &)> inner) {
        int parts = S.N / 256 ? S.N / 256 : 1, low = std::min(COLS, S.logN + LOGD), K = 1 << (COLS - low);
        auto cache = std::make_shared<Table>();
        for (int q = 0; q < parts; q++) {
            Table A(R * K); std::vector<u32> off;
            for (int k = 0; k < K; k++) off.push_back(k << low);
            for (int i = 0; i < R * K; i++) A.set(i, i % parts == q ? factor.get(i / parts) : ZERO);
            m.term(tb, low, off, std::move(A), T, (size_t)q << COLS, [=](const E *r) {
                if (!cache->n) *cache = inner(eq_table(r + low - LOGD, LOGD));
                Table e = eq_table(r, low - LOGD); E s = ZERO;
                for (size_t a = 0; a < e.n; a++) s += e.get(a) * cache->get(q * e.n + a);
                return s;
            });
        }
    }
    Table spread(const Table &phi, const Table &weight, bool forward) const {    // the prover's table for such a term
        size_t rec = (size_t)S.N * D;
        Table in(rec + D), out(rec + D);
        for (int i = 0; i < S.N; i++) { EM m = prepare(bc(weight.get(i))); for (int j = 0; j < D; j += 16) in.store((size_t)i * D + j, phi.load(j) * m); }
        for (int k = 0; k < 6; k++) {
            if (forward) { S.forward(in.c(k), out.c(k) + D); memset(out.c(k), 0, 4 * D); } else S.backward(in.c(k), out.c(k), 0);
        }
        return out;
    }
    static Table copy(const Table &a) { Table r(a.n); for (int k = 0; k < 6; k++) memcpy(r.c(k), a.c(k), 4 * a.n); return r; }

    void commit_digits(Batch &b) {
        if (ch.proving) {
            if (p.scheme != SIGN_FINISH) fingerprints(salted->forms, b.f, {});
            if (tamper) tamper(*this, b);
            for (int t = p.elements; t < tables(); t++) pscale(table[t].p, table[t].p, R2, (size_t)rows(t) << COLS);
        }
        ch.absorb(b.fields.data(), b.fields.size()); ch.round();
        second = commit(p.elements, tables());
    }
    // Steps 3 to 7. with_early: the verifier reads the values of the early forms.
    void finish(Batch &b, bool with_early = false) {
        int N = S.N, C = S.C, l = S.l, dg = p.elements, n = p.n, F = p.forms, recbits = p.logn - S.logN;
        ch.absorb(b.top.data(), 4 * b.top.size());
        if (p.scheme == CLUE) { ch.absorb(b.B0.data(), 4 * b.B0.size()); ch.absorb(b.P.data(), 4 * b.P.size()); }
        if (p.scheme == SIGN_FINISH) {
            ch.absorb(b.listed.data(), n); ch.absorb(b.ld.data(), 32 * b.ld.size()); ch.absorb(b.early_hash.data(), 32);
            late = Forms(ch.round(), F, p.elements, 0);
            if (ch.proving && b.f.empty()) fingerprints(late, b.f, b.listed);
        }
        ch.absorb(b.f.data(), 4 * b.f.size());
        if (probe) probe(SUMMING);
        std::vector<Range> ranges;
        for (int t = 0; t <= l; t++) ranges.push_back({ch.proving ? table[dg + t].p : nullptr, p.logn + LOGD, -(int)S.split.beta[t] / 2, S.split.beta[t]});
        if (p.flow()) for (int h = 0; h < 2; h++) ranges.push_back({ch.proving ? table[dg + l + 1].p + h * 32 * n : nullptr, p.logn + 5, 0, 128u >> h});
        for (Range &r : ranges) r.send_histogram(ch);

        Stream g = ch.round();
        E upsilon = g.element(), batch = g.element(), theta = g.element(), lambda = g.element();
        Point xi = g.point(p.logn), sigma = g.point(LOGD);
        Table exi = eq_table(xi.data(), p.logn), mask = copy(exi);
        if (p.scheme == SIGN_FINISH) for (int i = 0; i < n; i++) if (!b.listed[i]) mask.set(i, ZERO);
        std::vector<E> thetas(F, ONE);
        for (int j = 1; j < F; j++) thetas[j] = thetas[j - 1] * theta;
        if (p.scheme == CLUE) for (int j = 0; j < 6; j++) { thetas[j] = ZERO; thetas[j].c[j] = MONT1; }
        auto weigh = [&](const Table &w, const std::vector<u32> &v, int stride, const std::vector<E> &s) {   // sum_i w_i sum_j s_j v_ij
            E total = ZERO; Buf<u32> col(n);
            for (size_t j = 0; j < s.size(); j++) { for (int i = 0; i < n; i++) col[i] = v[i * stride + j]; total += s[j] * dot(w, 0, col.p, n); }
            return total * R2;
        };
        std::vector<E> H(C - 1, ZERO);
        for (int c = 0; c < C - 1; c++) {
            if (ch.proving) { Buf<u32> col(n); for (int i = 0; i < n; i++) col[i] = high[i * C + c]; H[c] = dot(exi, 0, col.p, n) * R2; }
            ch.send(H[c]);
        }
        E early = ZERO;
        if (p.scheme == SIGN_FINISH) {
            E sum = ch.proving || with_early ? weigh(mask, b.early, F, thetas) : ZERO;
            early = sum; ch.send(early);
            require(!with_early || early == sum, "early forms");
        }
        E r = ch.round().element(), top = ZERO;
        std::vector<E> rp(C + 1, ONE);
        for (int c = 1; c <= C; c++) rp[c] = rp[c - 1] * r;
        for (int c = 0; c < C - 1; c++) top += H[c] * rp[c];
        E lead = rp[C]; rp.pop_back();
        E products = ch.proving ? weigh(exi, product, C, rp) : p.flow() ? ZERO : weigh(exi, b.P, C, rp);
        if (p.flow()) ch.send(products);

        // Step 4: a sumcheck over slots and components for the sum of the products.
        int pairs = p.elements - 1;
        E c = products + (ONE + lead) * top;
        Point rho; std::vector<E> left(pairs, ZERO), right(pairs, ZERO);
        {
            std::vector<Table> A(pairs), Z(pairs); Pairs both;
            if (ch.proving) for (int t = 0; t < pairs; t++) {
                A[t] = Table((size_t)n * N); Z[t] = Table((size_t)n * N);
                std::vector<E> wa(C), wz(C); std::vector<const u32 *> ra(C), rz(C);
                for (int j = 0; j < C; j++) wz[j] = rp[j] * R2;
                for (int i = 0; i < n; i++) {
                    Poly y; E e = exi.get(i);
                    if (t >= l) y = color_factor(i, t - l);
                    for (int j = 0; j < C; j++) { wa[j] = e * rp[j]; ra[j] = table[1 + t].p + (size_t)i * D + N * j; rz[j] = (t < l ? z[t].p + (size_t)i * D : y.data()) + N * j; }
                    combine(A[t], (size_t)i * N, wa, ra, N, false); combine(Z[t], (size_t)i * N, wz, rz, N, false);
                }
                both.push_back({&A[t], &Z[t]});
            }
            z.clear();
            sumcheck(ch, both, p.logn + S.logN, c, rho);
            for (int t = 0; t < pairs; t++) { if (ch.proving) { left[t] = A[t].get(0); right[t] = Z[t].get(0); } ch.send(left[t]); if (t < l) ch.send(right[t]); }
        }
        Table ea = eq_table(rho.data() + p.logn, S.logN), ei = eq_table(rho.data() + recbits, S.logN), erec = eq_table(rho.data(), recbits);
        Table key(D), digit(D);                      // the weights on a key's words and on the words of z_i
        for (int j = 0; j < C; j++) for (int a = 0; a < N; a++) {
            E w = ea.get(a) * rp[j];
            key.set(a + N * j, w);
            if (N * j >= a) digit.set(N * j - a, w); else digit.set(D - a, ZERO - w);
        }
        if (!ch.proving) {
            Table shifted = copy(digit);             // sum_i eq(i) X^i applied to the weights
            for (int j = 0; j < S.logN && p.levels; j++) {
                Table u = ERing::map(shifted, [&](u32 *o, const u32 *x) { rotate(o, x, N >> (j + 1)); psub(o, o, x); });
                ERing::accumulate(shifted, ERing::scale(u, rho[recbits + j]));
            }
            E sum = ZERO;
            for (int t = l; t < pairs; t++) for (int rec = 0; rec < p.records; rec++) {
                int lv = (t - l) / 4;
                E v = erec.get(rec) * dot(shifted, 0, joined->x[lv][4 * (rec >> (lv + 1)) + (t - l) % 4].data(), D) * R2;
                right[t] = lv ? right[t] - v : right[t] + v;
            }
            for (int t = 0; t < pairs; t++) sum += left[t] * right[t];
            require(sum == c, "products");
        }
        // Step 5.
        grand_products(ch, ranges, upsilon, batch);

        // Step 6: every remaining claim is linear in the committed words.
        if (probe) probe(MERGING);
        Merge m{log2i(R), log2i(2 * tables() - 1), ch.round().element()};
        m.spoil = spoil;
        for (int t = 0; t < tables(); t++) {
            m.stored.push_back(rows(t));
            if (ch.proving) { m.rows.emplace_back(); for (int i = 0; i < rows(t); i++) m.rows.back().push_back(table[t].p + ((size_t)i << COLS)); }
        }
        std::vector<u32> whole, head;                // offsets of the slots' elements, and of their 32 words in row 0
        for (u32 k = 0; k < 256; k++) { whole.push_back(k << LOGD); head.push_back((k >> 6) << 17 | (k & 63) << 5); }
        std::vector<std::unique_ptr<Table>> keep;
        auto hold = [&](Table t) { keep.push_back(std::make_unique<Table>(std::move(t))); return keep.back().get(); };
        auto times = [&](const Table &a, const E &s) { Table o(a.n); for (size_t i = 0; i < a.n; i++) o.set(i, a.get(i) * s); return o; };
        auto placed = [&](const Table &a, int at) { Table o(n); o.zero(); for (size_t i = 0; i < a.n; i++) o.set(at + i, a.get(i)); return o; };

        Table *pin_low = hold(eq_table(pin.data() + 8, LOGD)), pin_high = eq_table(pin.data(), 8);
        for (int t = 0; t < p.elements; t++) {       // the pin
            Table A(n);
            for (int i = 0; i < R; i++) { m.claim(pins[t * R + i]); for (int k = 0; k < 256; k++) A.set(256 * i + k, m.weight * pin_high.get(k)); }
            m.term(t, LOGD, whole, std::move(A), pin_low, 0, nullptr, false);
        }
        for (size_t t = 0; t < ranges.size(); t++) { // the leaves of the product trees
            Range &x = ranges[t]; int hi = x.depth - LOGD; bool small = (int)t > l;
            m.claim(x.value);
            m.term(dg + std::min<int>(t, l + 1), LOGD, whole, placed(eq_table(x.point.data(), hi), small ? (t - l - 1) * p.records : 0), hold(eq_table(x.point.data() + hi, LOGD)));
        }
        {                                            // the equations of Pack
            Table *phi = hold(eq_table(sigma.data(), LOGD)), lam(N), rec = eq_table(xi.data(), recbits), A(n);
            E v = ZERO, w = ONE;
            for (int j = 0; j < N; j++, w *= lambda) { lam.set(j, w); v += w * dot(*phi, 0, salted->eta_hat.p + (size_t)j * D, D); }
            for (int k = 0; k < p.records; k++)
                v -= rec.get(k) * (p.flow() ? dot(*phi, 0, &b.top[(size_t)k * D], D) * toM(8192) : dot(*phi, 0, &b.B0[(size_t)k * D], D));
            m.claim(v * R2);
            for (int i = 0; i < n; i++) A.set(i, i % N ? rec.get(i / N) * lam.get(i % N - 1) : ZERO);
            Table turned = ERing::map(*phi, [&](u32 *o, const u32 *x) { automorphism(o, x, S.gamma); });
            for (int t = 0; t <= l; t++) {
                Table beta = ERing::scale(turned, lambda * toM(S.split.g[t]));
                if (t) ERing::accumulate(beta, ERing::adjoint_mul(*phi, S.w[t - 1].data()));
                m.term(dg + t, LOGD, whole, copy(A), hold(std::move(beta)));
            }
            if (p.flow()) {
                Table two = placed(rec, 0);
                for (int k = 0; k < p.records; k++) two.set(p.records + k, rec.get(k) * toM(128));
                m.term(dg + l + 1, LOGD, whole, std::move(two), phi);
            }
            Table *phic = hold(ERing::adjoint_mul(*phi, salted->c.data())), *lw = hold(times(lam, ZERO - embed(toM(inverse(N)))));
            std::vector<int> index(N);
            for (int i = 0; i < N; i++) index[i] = i;
            record_term(m, 0, rec, ch.proving ? hold(spread(*phic, *lw, false)) : nullptr,
                        [=](const Table &e) { return ERing::correlate(*phic, e, *lw, index, S.k); });
        }
        {                                            // the two factors of the products
            Table A = eq_table(rho.data(), p.logn), *T = ch.proving ? hold(spread(digit, ei, true)) : nullptr;
            for (int i = 0; i < n; i++) A.set(i, A.get(i) * exi.get(i));
            for (int t = 0; t < pairs; t++) { m.claim(left[t]); m.term(1 + t, LOGD, whole, copy(A), &key); }
            std::vector<int> index(N), back(N, 0);
            for (int i = 0; i < N; i++) { index[i] = i; if (i) back[i] = 2 * D - S.k[i - 1]; }
            auto shared = std::make_shared<Table>();
            for (int t = 0; t < l; t++) {
                m.claim(right[t]);
                record_term(m, dg + 1 + t, erec, T, [=, &digit, &ei](const Table &e) {
                    if (!shared->n) { *shared = ERing::correlate(digit, e, ei, back, index); shared->set(0, ZERO); }
                    return copy(*shared);
                });
            }
        }
        if (p.flow()) {                              // the split of P_i + zeta_i
            Table *powers = hold(Table(32)); E sum = ZERO;
            for (int j = 0; j < 32; j++) { powers->set(j, rp[j]); sum += rp[j]; }
            std::vector<u32> zeta;
            for (int k = 0; k < p.records; k++) { Poly x = salted->zeta(k); zeta.insert(zeta.end(), x.begin(), x.end()); }
            m.claim(products + weigh(exi, zeta, 32, rp) - sum * toM(512 * STEP + 640 * 1536 + 768));
            const u32 place[3] = {STEP, 1, 1536};
            for (int t = 0; t < 3; t++) m.term(dg + t, 5, head, times(exi, embed(toM(place[t]))), powers);
        }
        {                                            // the forms; both sets of sign-then-finish share their terms
            std::vector<E> s; std::vector<const u32 *> row; E listed = ZERO;
            for (int i = 0; i < n; i++) listed += mask.get(i);
            for (int set = 0; set < 1 + (p.scheme == SIGN_FINISH); set++) {
                const Forms &f = p.scheme == SIGN_FINISH && !set ? late : salted->forms;
                E extra = ZERO;
                for (int j = 0; j < F; j++) for (int k = 0; k < 32; k++) extra += thetas[j] * f.m[j * f.len + p.elements * D + k];
                m.claim((set ? early : weigh(mask, b.f, F, thetas)) - extra * listed * toM(512));
                for (int j = 0; j < F; j++) { s.push_back(m.weight * thetas[j]); row.push_back(f.m.p + j * f.len); }
            }
            for (int t = 0; t < p.elements + p.flow(); t++) {
                bool ends = t == p.elements;
                Table *beta = hold(Table(ends ? 32 : D));
                combine(*beta, 0, s, row, beta->n, false);
                for (auto &x : row) x += D;
                m.term(ends ? dg : t, ends ? 5 : LOGD, ends ? head : whole, copy(mask), beta, 0, nullptr, false);
            }
        }
        // Step 7.
        open(ch, m, {first.get(), second.get()});
        ch.finish();
        if (ch.proving) b.argument = ch.buf;
    }
};

// Ver without the scheme's test of distinctness. On success, late holds the late forms of sign-then-finish.
inline const char *verify_argument(const Params &p, const Batch &given, bool with_early = false, Forms *late = nullptr) {
    try {
        Batch &b = const_cast<Batch &>(given); Batch seen;
        require(p.allowed(), "batch size");
        size_t trees = p.records / p.colors;
        require(b.top.size() == trees * D && b.f.size() == (size_t)p.n * p.forms && canonical(b.f.data(), b.f.size()), "public words");
        if (p.flow()) for (u32 w : b.top) require(w < TOPS, "public words");
        else require(b.B0.size() == (size_t)p.records * D && b.P.size() == 2u * p.n && canonical(b.B0.data(), b.B0.size()) && canonical(b.P.data(), b.P.size()), "public words");
        if (p.scheme == SIGN_FINISH) require(b.listed.size() == (size_t)p.n && b.ld.size() == (size_t)p.n, "public words");
        if (with_early) require(b.early.size() == b.f.size() && canonical(b.early.data(), b.early.size()) && Oracle(DOMAIN("early values")).put(b.early).digest() == b.early_hash, "early values");
        Argument a(p, b.argument);
        a.commit_tickets(seen);
        seen.fields = b.fields; seen.B0 = b.B0;
        require(a.pack(seen), "stop word");
        require(seen.S0 == b.S0 && seen.salt == b.salt, "salt");
        if (!p.flow()) for (size_t k = 0; k < trees; k++) require(!memcmp(a.joined->top[k].data(), &b.top[k * D], 4 * D), "shared element");
        a.commit_digits(b);
        a.finish(b, with_early);
        if (late) *late = std::move(a.late);
        return nullptr;
    } catch (Reject r) { return r.why; }
}
