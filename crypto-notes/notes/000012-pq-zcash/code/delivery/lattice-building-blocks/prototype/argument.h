// The parts of the batch argument that do not depend on the scheme: the transcript, Reed-Solomon commitments,
// sumchecks, grand products, and the opening of one linear claim in four levels.
#pragma once
#include <functional>
#include "ring.h"

struct Reject { const char *why; };
inline void require(bool ok, const char *why) { if (!ok) throw Reject{why}; }

constexpr int COLS = 19, GRIND = 20;
constexpr int RATE[4] = {2, 3, 5, 7}, QUERIES[4] = {130, 83, 49, 33}, WIDTH[4] = {19, 15, 11, 7};    // log2 of 1/rate, of the dimension

// One class serves both parties: the prover writes what the verifier reads. A round hashes the state, the
// messages since the last round and a nonce. Its digest is the next state, and is expanded into the challenges.
struct Channel {
    bool proving, lazy = false, bend = false; Bytes buf; size_t pos = 0; u64 acc = 0; int have = 0;
    Digest state; Oracle msg{DOMAIN("message")};
    Channel() : proving(true), state(DOMAIN("start")) {}
    explicit Channel(const Bytes &proof) : proving(false), buf(proof), state(DOMAIN("start")) {}
    u32 raw(u32 x, int n) {                          // n <= 32 bits of the proof, not hashed
        if (proving) {
            acc |= (u64)x << have;
            for (have += n; have >= 8; have -= 8, acc >>= 8) buf.push_back(acc);
            return x;
        }
        for (; have < n; have += 8) { require(pos < buf.size(), "proof too short"); acc |= (u64)buf[pos++] << have; }
        x = acc & ((1ull << n) - 1); acc >>= n; have -= n;
        return x;
    }
    u32 raw_word(u32 x) { x = raw(x, 31); require(x < Q, "word not canonical"); return x; }
    void raw_digest(Digest &d) { for (u8 &b : d) b = raw(b, 8); }
    u32 bits(u32 x, int n) { x = raw(x, n); msg.put(x); return x; }
    void send(E &e) { for (u32 &x : e.c) x = raw_word(x); msg.put(e.c, 24); }
    void send(Digest &d) { raw_digest(d); msg.put(d); }
    void absorb(const void *p, size_t n) { msg.put(p, n); }    // public data that travels outside the argument
    void finish() { if (proving) { if (have) raw(0, 8 - have); } else require(pos == buf.size() && !acc, "proof too long"); }
    Stream round(int grind = 0) {
        alignas(64) u8 in[64][64] = {}; Digest out[64], m = msg.digest();
        msg = Oracle(DOMAIN("message"));
        auto fill = [&](int j, u32 nonce) { memcpy(in[j], m.data(), 32); memcpy(in[j] + 32, &nonce, 4); };
        auto good = [&](const Digest &d) { u32 x; memcpy(&x, d.data(), 4); return !(x & ((1u << grind) - 1)); };
        u32 nonce = 0;
        for (bool found = !grind || !proving || lazy; !found; nonce += found ? 0 : 64) {
            for (int j = 0; j < 64; j++) fill(j, nonce + j);
            hash_many(state, in[0], 64, 64, out[0].data());
            for (int j = 0; j < 64 && !found; j++) if (good(out[j])) { found = true; nonce += j; }
        }
        if (grind) nonce = raw(nonce, 32);
        fill(0, nonce);
        hash_many(state, in[0], 64, 1, out[0].data());
        require(good(out[0]) || lazy, "grinding");   // lazy: for tests, a prover that does not grind
        state = out[0];
        return Oracle(DOMAIN("challenges")).put(state).stream();
    }
};

// ---- Interleaved Reed-Solomon commitments. A row lists the coefficients of a polynomial over F_q. ----
inline const u32 *cyclic_twiddles() {                // entry h + j is w^j, for w of order 2h
    static Buf<u32> t;
    if (!t.p) {
        t.resize((size_t)1 << COLS);
        for (int b = 0; b < COLS; b++) { u32 w = toM(root_of_unity(b + 1)), x = MONT1; for (u32 j = 0; j < 1u << b; j++, x = mm(x, w)) t[(1u << b) + j] = x; }
    }
    return t.p;
}
inline void transform_columns(u32 *a, size_t n, int w, const u32 *tw) {    // natural order in, reversed order out
    if (n == 1) return;
    if (n == 2) { for (int v = 0; v < w; v += 16) { V x = ld(a + v), y = ld(a + w + v); st(a + v, vadd(x, y)); st(a + w + v, vsub(x, y)); } return; }
    size_t h = n / 4;
    for (size_t j = 0; j < h; j++) {                 // two levels at once
        V t0 = bc(tw[2 * h + j]), t1 = bc(tw[3 * h + j]), t2 = bc(tw[h + j]);
        u32 *p0 = a + j * w, *p1 = p0 + h * w, *p2 = p1 + h * w, *p3 = p2 + h * w;
        for (int v = 0; v < w; v += 16) {
            V x0 = ld(p0 + v), x1 = ld(p1 + v), x2 = ld(p2 + v), x3 = ld(p3 + v);
            V y0 = vadd(x0, x2), y1 = vadd(x1, x3), y2 = vmc(vsub(x0, x2), t0), y3 = vmc(vsub(x1, x3), t1);
            st(p0 + v, vadd(y0, y1)); st(p1 + v, vmc(vsub(y0, y1), t2)); st(p2 + v, vadd(y2, y3)); st(p3 + v, vmc(vsub(y2, y3), t2));
        }
    }
    for (int i = 0; i < 4; i++) transform_columns(a + i * h * w, h, w, tw);
}
inline u32 domain_point(u32 position, int level) {   // in Montgomery form
    int k = WIDTH[level], r = RATE[level];
    u32 e = (position >> k) + (reverse_bits(position & ((1u << k) - 1), k) << r);
    return toM(power(root_of_unity(k + r), e));
}
struct Commitment {
    int level = 0, rows = 0, w = 0; TreeKeys keys; Digest root; Buf<u32> word; Merkle tree;
    Commitment(const Channel &ch, int level, int rows) : level(level), rows(rows), w((rows + 15) / 16 * 16), keys(ch.state) {}
    size_t length() const { return (size_t)1 << (WIDTH[level] + RATE[level]); }
    void commit(const std::vector<const u32 *> &row) {
        size_t k = (size_t)1 << WIDTH[level];
        word.resize(length() * w);
        for (size_t i = 0; i < k; i += 16) for (int v = 0; v < w; v += 16) {
            V r[16];
            for (int j = 0; j < 16; j++) r[j] = v + j < rows ? ld(row[v + j] + i) : _mm512_setzero_si512();
            transpose16(r);
            for (int j = 0; j < 16; j++) st(word.p + (i + j) * w + v, r[j]);
        }
        for (int s = (1 << RATE[level]) - 1; s >= 0; s--) {
            u32 *c = word.p + s * k * w, g = toM(power(root_of_unity(WIDTH[level] + RATE[level]), s)), x = MONT1;
            if (s) for (size_t i = 0; i < k; i++, x = mm(x, g)) { V f = bc(x); for (int v = 0; v < w; v += 16) st(c + i * w + v, vmc(ld(word.p + i * w + v), f)); }
            transform_columns(c, k, w, cyclic_twiddles());
        }
        tree.build(keys, (const u8 *)word.p, 4 * w, length());
        root = tree.root();
    }
    // The leaves at sorted, distinct positions, checked against the root.
    std::vector<u32> open(Channel &ch, const std::vector<u32> &at) {
        std::vector<u32> leaves(at.size() * w, 0);
        for (size_t i = 0; i < at.size(); i++) for (int j = 0; j < rows; j++)
            leaves[i * w + j] = ch.raw_word(ch.proving ? word[(size_t)at[i] * w + j] : 0);
        std::vector<Digest> d(at.size());
        hash_many(keys.leaf, (const u8 *)leaves.data(), 4 * w, at.size(), d[0].data());
        Digest top = climb(keys, length(), at, d, [&](u32 node, Digest &out) {
            if (ch.proving) memcpy(out.data(), tree.t.p + 32 * (size_t)node, 32);
            ch.raw_digest(out);
        });
        require(top == root || ch.proving, "Merkle path");
        return leaves;
    }
};

// ---- Sumchecks. Each round binds the top bit of the index. ----
inline E quadratic(const E &at0, const E &at1, const E &lead, const E &r) { return at0 + r * (at1 - at0 - lead + r * lead); }
typedef std::vector<std::pair<Table *, Table *>> Pairs;
// Rounds for the claim that the inner products of the pairs sum to c. The prover folds its tables.
inline void sumcheck(Channel &ch, const Pairs &pairs, int rounds, E &c, Point &out) {
    for (int j = 0; j < rounds; j++) {
        E s0 = ZERO, lead = ZERO;
        if (ch.proving) for (auto [a, b] : pairs) {
            size_t h = a->n / 2;
            if (h < 16) { for (size_t i = 0; i < h; i++) { E x = a->get(i), y = b->get(i); s0 += x * y; lead += (a->get(i + h) - x) * (b->get(i + h) - y); } continue; }
            EV u = vzero(), v = vzero();
            for (size_t i = 0; i < h; i += 16) { EV x = a->load(i), y = b->load(i); u = u + x * y; v = v + (a->load(i + h) - x) * (b->load(i + h) - y); }
            s0 += hsum(u); lead += hsum(v);
        }
        ch.send(s0); ch.send(lead);
        E r = ch.round().element();
        c = quadratic(s0, c - s0, lead, r);
        out.push_back(r);
        if (ch.proving) for (auto [a, b] : pairs) { fold(*a, r); fold(*b, r); }
    }
}

// ---- Ranges: the product of (upsilon - word) over a table, against a histogram. ----
struct Range {
    const u32 *words; int depth; int low; u32 count;   // 2^depth words in Montgomery form, claimed to lie in [low, low + count)
    std::vector<u32> histogram; std::vector<Table> layer;
    Point point; E value;                            // the result: the table's multilinear value at the point
    void send_histogram(Channel &ch) {
        histogram.assign(count, 0);
        u32 least = 0, width = 0;
        if (ch.proving) {
            u32 shift = toM(lift(-low)), t[16];
            for (size_t i = 0; i < (size_t)1 << depth; i += 16) {
                st(t, vmc(vadd(ld(words + i), bc(shift)), bc(1)));
                for (u32 x : t) histogram[x < count ? x : 0]++;
            }
            least = *std::min_element(histogram.begin(), histogram.end());
            for (u32 x : histogram) while ((x - least) >> width) width++;
        }
        least = ch.bits(least, 27); width = ch.bits(width, 5);
        require(width <= 27, "histogram");
        u64 total = 0;
        for (u32 &x : histogram) { x = least + ch.raw(x - least, width); total += x; }
        ch.absorb(histogram.data(), 4 * count);
        require(total == (u64)1 << depth, "histogram");
    }
    E root(const E &u) const {
        E r = ONE;
        u32 least = *std::min_element(histogram.begin(), histogram.end());
        E all = ONE, bit[28];
        for (E &b : bit) b = ONE;
        for (u32 v = 0; v < count; v++) {
            E f = u - scalar(low + (int)v);
            all *= f;
            for (u32 x = histogram[v] - least; x; x &= x - 1) bit[__builtin_ctz(x)] *= f;
        }
        for (int b = 27; b >= 0; b--) r = r * r * bit[b];
        return r * power(all, least);
    }
    void build(const E &u) {                         // layer[l] has 2^l products
        layer.resize(depth);
        size_t h = (size_t)1 << (depth - 1);
        layer[depth - 1] = Table(h);
        EV uu = bc(u * u), u1 = bc(u);
        for (size_t i = 0; i < h; i += 16) {
            V a = ld(words + i), b = ld(words + h + i);
            EV p = uu - u1 * vadd(a, b);
            p.c[0] = vadd(p.c[0], vmm(a, b));
            layer[depth - 1].store(i, p);
        }
        for (int l = depth - 2; l >= 1; l--) {
            h /= 2; layer[l] = Table(h);
            const Table &c = layer[l + 1];
            if (h < 16) for (size_t i = 0; i < h; i++) layer[l].set(i, c.get(i) * c.get(i + h));
            else for (size_t i = 0; i < h; i += 16) layer[l].store(i, c.load(i) * c.load(i + h));
        }
    }
};
// One pass down all the product trees together. Trees end at their own depths, all at least 6.
inline void grand_products(Channel &ch, std::vector<Range> &trees, const E &u, E gamma) {
    int deepest = 0;
    for (Range &t : trees) { t.value = t.root(u); deepest = std::max(deepest, t.depth); if (ch.proving) t.build(u); }
    Point rho;
    for (int l = 0; l < deepest; l++) {
        std::vector<Range *> live; std::vector<E> weight;
        E c = ZERO, g = ONE;
        for (Range &t : trees) if (t.depth > l) { live.push_back(&t); weight.push_back(g); c += g * t.value; g *= gamma; }
        // The halves of layer l + 1 are the left and right factors. at[s] is where the right one starts.
        std::vector<size_t> at(live.size(), (size_t)1 << l);
        Table eq;
        if (ch.proving && l) eq = eq_table(rho.data() + 1, l - 1);
        Point r;
        for (int j = 0; j < l; j++) {
            size_t h = (size_t)1 << (l - 1 - j);
            E t0 = ZERO, lead = ZERO;
            if (ch.proving && !j) for (size_t s = 0; s < live.size(); s++) {
                E a = ZERO, b = ZERO;
                if (live[s]->depth == l + 1) {       // the factors are upsilon less a word of F_q
                    const u32 *p = live[s]->words;
                    EV x = vzero(), y = x, z = x;
                    for (size_t i = 0; i < h; i += 16) {
                        V l0 = ld(p + i), l1 = ld(p + h + i), r0 = ld(p + 2 * h + i), r1 = ld(p + 3 * h + i);
                        EV e = eq.load(i);
                        x = x + e * vmm(l0, r0); y = y + e * vadd(l0, r0); z = z + e * vmm(vsub(l1, l0), vsub(r1, r0));
                    }
                    a = u * u - u * hsum(y) + hsum(x); b = hsum(z);
                } else {
                    const Table &p = live[s]->layer[l + 1];
                    if (h < 16) for (size_t i = 0; i < h; i++) {
                        E l0 = p.get(i), r0 = p.get(2 * h + i), e = eq.get(i);
                        a += l0 * r0 * e; b += (p.get(h + i) - l0) * (p.get(3 * h + i) - r0) * e;
                    } else {
                        EV x = vzero(), y = x;
                        for (size_t i = 0; i < h; i += 16) {
                            EV l0 = p.load(i), r0 = p.load(2 * h + i);
                            EM e = prepare(eq.load(i));
                            x = x + l0 * r0 * e; y = y + (p.load(h + i) - l0) * (p.load(3 * h + i) - r0) * e;
                        }
                        a = hsum(x); b = hsum(y);
                    }
                }
                t0 += weight[s] * a; lead += weight[s] * b;
            } else if (ch.proving) {                 // the left factors now carry the weights
                auto tab = [&](size_t s) -> Table & { return live[s]->layer[std::min(l + 1, live[s]->depth - 1)]; };
                if (h < 16) for (size_t i = 0; i < h; i++) for (size_t s = 0; s < live.size(); s++) {
                    const Table &p = tab(s);
                    E l0 = p.get(i), r0 = p.get(at[s] + i), e = eq.get(i);
                    t0 += l0 * r0 * e; lead += (p.get(h + i) - l0) * (p.get(at[s] + h + i) - r0) * e;
                } else {
                    EV x = vzero(), y = x;
                    for (size_t i = 0; i < h; i += 16) {
                        EV a = vzero(), b = a;
                        for (size_t s = 0; s < live.size(); s++) {
                            const Table &p = tab(s);
                            EV l0 = p.load(i), r0 = p.load(at[s] + i);
                            a = a + l0 * r0; b = b + (p.load(h + i) - l0) * (p.load(at[s] + h + i) - r0);
                        }
                        EM e = prepare(eq.load(i));
                        x = x + a * e; y = y + b * e;
                    }
                    t0 = hsum(x); lead = hsum(y);
                }
            }
            ch.send(t0); ch.send(lead);
            require(!rho[j].zero(), "zero challenge");
            E t1 = (c - (ONE - rho[j]) * t0) * inverse(rho[j]), x = ch.round().element();
            c = quadratic(t0, t1, lead, x);
            r.push_back(x);
            if (!ch.proving) continue;
            for (size_t s = 0; s < live.size(); s++) {
                bool leaves = live[s]->depth == l + 1;
                Table &p = live[s]->layer[leaves ? l : l + 1];
                E w = j ? ONE : weight[s];
                if (leaves && !j) {                  // layer l is spent, and takes the folded leaves
                    const u32 *q = live[s]->words;
                    EV wu = bc(w * u), wv = bc(w), wx = bc(w * x), uv = bc(u), xv = bc(x);
                    for (size_t i = 0; i < h; i += 16) {
                        V l0 = ld(q + i), r0 = ld(q + 2 * h + i);
                        p.store(i, wu - wv * l0 - wx * vsub(ld(q + h + i), l0));
                        EV b = uv - xv * vsub(ld(q + 3 * h + i), r0);
                        b.c[0] = vsub(b.c[0], r0);
                        p.store(h + i, b);
                    }
                    at[s] = h;
                } else if (h < 16) for (size_t i = 0; i < h; i++) {
                    E a = p.get(i), b = p.get(at[s] + i);
                    p.set(i, w * (a + (p.get(h + i) - a) * x)); p.set(at[s] + i, b + (p.get(at[s] + h + i) - b) * x);
                } else {
                    EM m = prepare(bc(x)), wm = prepare(bc(w));
                    for (size_t i = 0; i < h; i += 16) {
                        EV a = p.load(i), b = p.load(at[s] + i);
                        a = a + (p.load(h + i) - a) * m;
                        p.store(i, j || !s ? a : a * wm); p.store(at[s] + i, b + (p.load(at[s] + h + i) - b) * m);
                    }
                }
            }
            h /= 2;
            if (h >= 16) for (size_t i = 0; i < h; i += 16) eq.store(i, eq.load(i) + eq.load(h + i));
            else for (size_t i = 0; i < h; i++) eq.set(i, eq.get(i) + eq.get(h + i));
        }
        std::vector<E> left(live.size()), right(live.size());
        E sum = ZERO;
        for (size_t s = 0; s < live.size(); s++) {
            if (ch.proving) {
                const Table &p = live[s]->layer[std::min(l + 1, live[s]->depth - 1)];
                left[s] = l ? p.get(0) * inverse(weight[s]) : p.get(0); right[s] = p.get(at[s]);
                if (ch.bend && !l) left[s] = live[s]->value * inverse(right[s]);    // for tests: a prover that fits the root
            }
            ch.send(left[s]); ch.send(right[s]);
            sum += weight[s] * left[s] * right[s];
        }
        require(sum == c || ch.proving, "grand product");
        Stream g2 = ch.round();
        E mu = g2.element();
        gamma = g2.element();
        rho.assign(1, mu); rho.insert(rho.end(), r.begin(), r.end());
        for (size_t s = 0; s < live.size(); s++) {
            live[s]->value = left[s] + mu * (right[s] - left[s]);
            if (live[s]->depth == l + 1) { live[s]->point = rho; live[s]->value = u - live[s]->value; live[s]->layer.clear(); }
        }
    }
}

// ---- The merged linear claim. The committed words form tables of R rows of 2^19 words. ----
// A term weighs word off[k] + x of row r by A[r K + k] * beta[at + x], for x < 2^low.
struct Term {
    int table, low; std::vector<u32> off; Table A;
    const Table *beta; size_t at;                    // the verifier may have only eval, the multilinear value of beta
    std::function<E(const E *)> eval;
};
struct Merge {
    int logR, log_tables; E gamma, weight = ONE, total = ZERO;
    std::vector<Term> terms;
    std::vector<std::vector<const u32 *>> rows;      // the prover's tables; missing rows are zero
    std::vector<int> stored;                         // how many rows each table has
    int spoil = -1;                                  // for tests: the level after which a false row is committed
    void claim(const E &v) { weight *= gamma; total += weight * v; }
    // A is scaled by the weight of the last claim.
    void term(int table, int low, std::vector<u32> off, Table A, const Table *beta, size_t at = 0, std::function<E(const E *)> eval = nullptr, bool scale = true) {
        if (scale) for (size_t i = 0; i < A.n; i++) { E a = A.get(i); if (!a.zero()) A.set(i, a * weight); }
        terms.push_back(Term{table, low, std::move(off), std::move(A), beta, at, eval});
    }
};
inline std::vector<u32> positions(Stream &g, int level) {
    std::vector<u32> p(QUERIES[level]);
    for (u32 &x : p) x = g.word32() >> (32 - WIDTH[level] - RATE[level]);
    std::sort(p.begin(), p.end());
    p.erase(std::unique(p.begin(), p.end()), p.end());
    return p;
}
// W[i] += sum_k s[k] x[k]^i.
inline void add_powers(Table &W, const std::vector<E> &s, const std::vector<u32> &x) {
    size_t low = std::min<size_t>(W.n, 1024), m = x.size();
    Buf<u32> p(m * low);
    std::vector<const u32 *> rows(m); std::vector<u32> step(m); std::vector<E> w = s;
    for (size_t k = 0; k < m; k++) { u32 y = MONT1; for (size_t i = 0; i < low; i++, y = mm(y, x[k])) p[k * low + i] = y; step[k] = y; rows[k] = p.p + k * low; }
    for (size_t i = 0; i < W.n; i += low) { combine(W, i, w, rows, low, true); for (size_t k = 0; k < m; k++) w[k] = w[k] * step[k]; }
}
inline E powers_value(u32 x, const E *r, int k) {    // the multilinear extension of i -> x^i
    E v = ONE;
    for (int j = k - 1; j >= 0; j--, x = mm(x, x)) v *= ONE + r[j] * sub(x, MONT1);
    return v;
}
// first holds the commitments of level 0, whose leaves list the rows of the tables in order.
inline void open(Channel &ch, Merge &m, const std::vector<Commitment *> &first) {
    size_t cols = (size_t)1 << COLS;
    E c = m.total;
    Point rr, rt, rc;
    Table W, F;
    {
        std::vector<Table> Y, A2; Pairs pairs;
        if (ch.proving) {
            for (Term &t : m.terms) { Y.emplace_back(t.A.n); Y.back().zero(); }
            for (size_t tb = 0; tb < m.rows.size(); tb++) for (size_t r = 0; r < m.rows[tb].size(); r++) for (size_t k = 0; k < 256; k++)
                for (size_t s = 0; s < m.terms.size(); s++) {
                    Term &t = m.terms[s];
                    if (t.table == (int)tb && k < t.off.size())
                        Y[s].set(r * t.off.size() + k, dot(*t.beta, t.at, m.rows[tb][r] + t.off[k], (size_t)1 << t.low));
                }
            for (size_t s = 0; s < Y.size(); s++) pairs.push_back({&m.terms[s].A, &Y[s]});
        }
        sumcheck(ch, pairs, m.logR, c, rr);
    }
    Table eqr = eq_table(rr.data(), m.logR);
    if (ch.proving) {
        W = Table(cols << m.log_tables); F = Table(cols << m.log_tables);
        W.zero();
        for (size_t tb = 0; tb < (size_t)1 << m.log_tables; tb++) {
            std::vector<E> s;
            if (tb >= m.rows.size()) { for (int k = 0; k < 6; k++) memset(F.c(k) + tb * cols, 0, 4 * cols); continue; }
            for (size_t r = 0; r < m.rows[tb].size(); r++) s.push_back(eqr.get(r));
            combine(F, tb * cols, s, m.rows[tb], cols, false);
        }
        for (Term &t : m.terms) for (size_t k = 0; k < t.off.size(); k++) {
            EM a = prepare(bc(t.A.get(k)));
            size_t at = t.table * cols + t.off[k];
            for (size_t i = 0; i < (size_t)1 << t.low; i += 16) W.store(at + i, W.load(at + i) + t.beta->load(t.at + i) * a);
        }
    }
    sumcheck(ch, {{&W, &F}}, m.log_tables, c, rt);
    Table eqt = eq_table(rt.data(), m.log_tables), mix;
    std::vector<E> row_weight;
    for (size_t tb = 0; tb < m.stored.size(); tb++) for (int r = 0; r < m.stored[tb]; r++) row_weight.push_back(eqt.get(tb) * eqr.get(r));

    struct Query { E weight; u32 x; int from; };
    std::vector<Query> asked;
    std::vector<Commitment> next; next.reserve(3);
    for (int level = 0; level < 4; level++) {
        if (level < 3) {                             // the folded row, committed again as sixteen rows over E
            next.emplace_back(ch, level + 1, 96);
            if (ch.proving) {
                std::vector<const u32 *> rows;
                for (int r = 0; r < 16; r++) for (int k = 0; k < 6; k++) rows.push_back(F.c(k) + ((size_t)r << WIDTH[level + 1]));
                u32 kept = F.c(0)[1];
                if (level == m.spoil) F.c(0)[1] = add(kept, 1);
                next.back().commit(rows);
                F.c(0)[1] = kept;
            }
            ch.send(next.back().root);
        } else {
            if (!ch.proving) F = Table(128);
            for (int i = 0; i < 128; i++) { E e = F.get(i); ch.send(e); F.set(i, e); }
        }
        Stream g = ch.round(GRIND);
        E gamma = g.element(), w = ONE;
        std::vector<u32> at = positions(g, level), x;
        std::vector<E> y(at.size(), ZERO), s;
        if (level == 0) {
            size_t base = 0;
            for (Commitment *k : first) {
                std::vector<u32> leaves = k->open(ch, at);
                for (size_t i = 0; i < at.size(); i++) for (int j = 0; j < k->rows; j++) y[i] += row_weight[base + j] * leaves[i * k->w + j];
                base += k->rows;
            }
        } else {
            std::vector<u32> leaves = next[level - 1].open(ch, at);
            for (size_t i = 0; i < at.size(); i++) for (int r = 0; r < 16; r++) { E e; memcpy(e.c, &leaves[i * 96 + 6 * r], 24); y[i] += mix.get(r) * e; }
        }
        for (u32 p : at) x.push_back(domain_point(p, level));
        if (level == 3) {
            for (size_t i = 0; i < at.size(); i++) {
                E v = ZERO;
                for (int j = 127; j >= 0; j--) v = v * x[i] + F.get(j);
                require(v == y[i] || ch.proving, "last level");
            }
            break;
        }
        for (size_t i = 0; i < at.size(); i++) { w *= gamma; s.push_back(w); c += w * y[i]; asked.push_back({w, x[i], 4 * level}); }
        if (ch.proving) add_powers(W, s, x);
        sumcheck(ch, {{&W, &F}}, 4, c, rc);
        mix = eq_table(rc.data() + 4 * level, 4);
    }
    Table last(128);
    for (int i = 0; i < 128; i++) last.set(i, F.get(i));
    sumcheck(ch, {{&W, &F}}, 7, c, rc);
    if (ch.proving) return;
    E weight = ZERO;
    for (Query &q : asked) weight += q.weight * powers_value(q.x, rc.data() + q.from, COLS - q.from);
    Table high[COLS + 1], low[COLS + 1];
    for (Term &t : m.terms) {
        if (!high[t.low].n) high[t.low] = eq_table(rc.data(), COLS - t.low);
        if (!t.eval && !low[t.low].n) low[t.low] = eq_table(rc.data() + COLS - t.low, t.low);
        for (size_t j = 0; j < rr.size(); j++) fold(t.A, rr[j]);
        E a = ZERO;
        for (size_t k = 0; k < t.off.size(); k++) a += t.A.get(k) * high[t.low].get(t.off[k] >> t.low);
        weight += eqt.get(t.table) * a * (t.eval ? t.eval(rc.data() + COLS - t.low) : dot(low[t.low], *t.beta));
    }
    require(weight * dot(last, eq_table(rc.data() + 12, 7)) == c, "merged claim");
}
