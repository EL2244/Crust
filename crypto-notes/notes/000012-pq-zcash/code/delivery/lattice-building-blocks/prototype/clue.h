// The core of the clue: entries with colors, tickets, tags, the test Near and the key-free check.
#pragma once
#include "flows.h"

namespace clue {
constexpr int N = 1024;
constexpr u32 NEAR = 4500000;
typedef std::array<u32, 2> Pair;
struct Base { Digest string; std::array<u32, D> quotient; Digest zero = {}; Poly K[3]; };      // b travels as 28-bit quotients
static_assert(sizeof(Base) == 64 + 16 * D, "the leaf hashes the whole structure, which must have no padding");
struct Keys { Poly w[4]; };
// The entry is a tree of seven leaves: the base, two keys of level 1 and four of level 2.
struct Entry { Base base; Keys one[2], two[4]; };
inline Digest leaf(const Base &b) { return Oracle(DOMAIN("entry leaf")).put(0).put(0).put(&b, sizeof b).digest(); }
inline Digest leaf(int level, int color, const Keys &k) { return Oracle(DOMAIN("entry leaf")).put(level).put(color).put(&k, sizeof k).digest(); }
inline Poly dither(const Digest &string) { Poly o; Oracle(DOMAIN("b dither")).put(string).stream().read(o.data(), 4 * D); for (u32 &x : o) x &= 7; return o; }
inline Poly expand(const Base &b) { Poly o = dither(b.string); for (int m = 0; m < D; m++) o[m] = (8 * b.quotient[m] + 4 - o[m]) % Q; return o; }
struct Address {
    Digest pk, root, fp;
    Digest ah() const { return Oracle(DOMAIN("ah")).put(root).put(pk).digest(); }
    Digest fingerprint() const { return Oracle(DOMAIN("clue fp")).put(pk).put(root).digest(); }
};
struct Opened { Base base; Keys one, two; std::array<Digest, 7> leaves; };   // the parts for one color
inline Digest root_of(const std::array<Digest, 7> &l) { return Oracle(DOMAIN("entry root")).put(l).digest(); }
inline bool pay(const Address &a, const Opened &o, int color, int m) {       // Rule D4
    for (u32 x : o.base.quotient) if (x == 0 || x >= (Q + 6) / 8) return false;
    return a.fp == a.fingerprint() && root_of(o.leaves) == a.root && leaf(o.base) == o.leaves[0] && canonical(o.base.K[0].data(), 3 * D)
        && (m < 2 || (leaf(1, color & 1, o.one) == o.leaves[1 + (color & 1)] && canonical(o.one.w[0].data(), 4 * D)))
        && (m < 4 || (leaf(2, color, o.two) == o.leaves[3 + color] && canonical(o.two.w[0].data(), 4 * D)));
}
// out += D_l t + Gamma_side sigma, with t transformed.
inline void add_color(int l, int side, const Poly &that, const Poly &sigma, Poly *out) {
    Poly x;
    for (int j = 0; j < 4; j++) {
        pmul(x.data(), that.data(), COLOR.hat[l][j].data()); intt(x.data()); padd(out[j].data(), out[j].data(), x.data());
        if (j / 2 == side) { pscale(x.data(), sigma.data(), toM(SPLIT2.g[1 + j % 2])); padd(out[j].data(), out[j].data(), x.data()); }
    }
}
struct Wallet {
    std::unique_ptr<Entry> e = std::make_unique<Entry>(); Poly s, t1[2], t2[4]; Address a; std::array<Digest, 7> leaves;
    explicit Wallet(const Digest &seed) {
        const Shape &S = CLUE_SHAPE;
        Stream g = Oracle(DOMAIN("clue key")).put(seed).stream();
        for (bool ok = false; !ok;) {
            Poly err, b; g.shorts(s.data(), D); g.shorts(err.data(), D); g.read(e->base.string.data(), 32);
            ring_mul(b.data(), s.data(), S.ahat); padd(b.data(), b.data(), err.data());
            Poly o = dither(e->base.string); ok = true;
            for (int m = 0; m < D; m++) { u32 x = e->base.quotient[m] = (b[m] + o[m]) / 8; ok &= x != 0 && x != (Q + 6) / 8; }
        }
        for (Poly &k : e->base.K) g.shorts(k.data(), D);
        add_switch(S, s, hat(s.data()), e->base.K);
        for (int c = 0; c < 2; c++) { g.shorts(t1[c].data(), D); for (Poly &w : e->one[c].w) g.shorts(w.data(), D); add_color(0, c, hat(t1[c].data()), s, e->one[c].w); }
        for (int c = 0; c < 4; c++) { g.shorts(t2[c].data(), D); for (Poly &w : e->two[c].w) g.shorts(w.data(), D); add_color(1, c >> 1, hat(t2[c].data()), t1[c & 1], e->two[c].w); }
        leaves[0] = leaf(e->base);
        for (int c = 0; c < 2; c++) leaves[1 + c] = leaf(1, c, e->one[c]);
        for (int c = 0; c < 4; c++) leaves[3 + c] = leaf(2, c, e->two[c]);
        a = {Oracle(DOMAIN("pk")).put(seed).digest(), root_of(leaves)};
        a.fp = a.fingerprint();
    }
    std::unique_ptr<Opened> open(int color) const { auto o = std::make_unique<Opened>(); *o = {e->base, e->one[color & 1], e->two[color], leaves}; return o; }
};
struct Ticket { Poly e[12]; Digest h; };             // u, K', W'_1, W'_2
struct Shifted { Ticket T; Poly t, delta[3]; };      // t is transformed
inline void rebuild(const Address &a, const Opened &o, const Digest &ad, const Digest &k, int color, int m, Shifted &x) {
    const Shape &S = CLUE_SHAPE;
    Stream g = Oracle(DOMAIN("clue randomness")).put(a.ah()).put(ad).put(k).put(color).put(m).stream();
    Poly r, e, u;
    g.read(x.T.h.data(), 32);
    g.shorts(r.data(), D); g.shorts(e.data(), D); g.shorts(x.t.data(), D);
    int levels = log2i(m);
    for (int l = 0; l <= levels; l++) g.shorts(x.delta[l].data(), D);
    for (int j = 1; j < 4 + 4 * levels; j++) { g.shorts(x.T.e[j].data(), D); padd(x.T.e[j].data(), x.T.e[j].data(), (j < 4 ? o.base.K[j - 1] : j < 8 ? o.one.w[j - 4] : o.two.w[j - 8]).data()); }
    Poly dh = hat(x.delta[0].data());
    add_switch(S, x.delta[0], dh, x.T.e + 1);
    for (int l = 0; l < levels; l++) add_color(l, color >> l & 1, hat(x.delta[l + 1].data()), x.delta[l], x.T.e + 4 + 4 * l);
    ntt(r.data()); ntt(x.t.data()); pmul(u.data(), r.data(), S.ahat.data());
    pmuladd(x.t.data(), r.data(), multiplier(expand(o.base).data()).data());
    pscale(dh.data(), dh.data(), R2); pmuladd(x.t.data(), u.data(), dh.data());
    intt(u.data()); padd(x.T.e[0].data(), u.data(), e.data());
}
// The element whose coefficients i and i + N give pad(s, s_1, s_2) before [s eta_i] is subtracted.
inline Poly pad_element(const Salted &z, const Poly &U, int color, const Poly &s, const Poly &s1, const Poly &s2) {
    int m = z.p.colors; Poly out, t;
    ring_mul(out.data(), U.data(), multiplier((m == 1 ? s : m == 2 ? s1 : s2).data()));
    if (m == 2) negate(out.data(), out.data(), D);
    if (m == 4) { ring_mul(t.data(), z.xi[1 + (color >> 1)].data(), multiplier(s1.data())); padd(out.data(), out.data(), t.data()); }
    if (m > 1 && color & 1) { ring_mul(t.data(), z.xi[0].data(), multiplier(s.data())); psub(out.data(), out.data(), t.data()); }
    return out;
}
inline Pair with_dither(const Salted &z, int i, const Poly &regrouped) { Pair o = {}; CLUE_SHAPE.bracket(z.eta.p + (size_t)(i % N) * D, regrouped.data(), o.data(), nullptr); return o; }
inline bool tag(const Shifted &x, const Salted &z, const Poly &U, int i, const Pair &P, const Poly &zeta, Pair &y) {
    Poly ct, pad = pad_element(z, U, i / N % z.p.colors, x.delta[0], x.delta[1], x.delta[2]), d;
    pmul(ct.data(), x.t.data(), z.chat.data()); intt(ct.data());
    CLUE_SHAPE.regroup(x.delta[0].data(), d.data());
    Pair de = with_dither(z, i, d); bool ok = true;
    for (int c = 0; c < 2; c++) {
        u32 w = add(sub(sub(ct[N * c], sub(pad[i % N + N * c], de[c])), P[c]), zeta[2 * (i % N) + c]);
        ok &= w != Q - 1; y[c] = w / STEP;
    }
    return ok;
}
inline Digest element_leaf(u32 j, const u32 *top) { return Oracle(DOMAIN("U leaf")).put(j).put(top, 4 * D).digest(); }
inline Digest element_node(const Digest &l, const Digest &r) { return Oracle(DOMAIN("U node")).put(l).put(r).digest(); }
inline Digest first_id(const Digest &salt, int m, const Digest &root) { return Oracle(DOMAIN("id0")).put(salt).put(m).put(root).digest(); }
inline Digest full_id(const Digest &id0, const Digest &tags) { return Oracle(DOMAIN("id")).put(id0).put(tags).digest(); }
inline Half check_value(const Digest &id, u32 i, const Digest &h, const u32 *f, const Pair &P) { return Oracle(DOMAIN("check value")).put(id).put(i).put(h).put(f, 24).put(P).bytes<16>(); }
inline Bytes fields(int m, const std::vector<Digest> &h, const Digest &context) {
    Digest d = Oracle(DOMAIN("clue fields")).put(m).put(h).put(context).digest(); Bytes f(d.begin(), d.end()); f.resize(36, 0); return f;
}
struct Reply { int n; Digest salt; std::array<u32, D> top; std::vector<Digest> path; u32 i; Pair P; Digest tags; };
struct Record {                                      // what a validator rebuilds and a block header binds
    Params p; const Batch &b; std::vector<Digest> tree; Digest tags, id; std::vector<Half> chi; std::unique_ptr<Salted> z; const char *refused;
    Record(int n, int m, const Batch &b, const std::vector<Digest> &h, const Digest &context, const Digest &tags) : p(CLUE, n, m), b(b), tags(tags) {
        refused = verify_argument(p, b);
        if (!refused && (h.size() != (size_t)n || b.fields.size() != 36 || memcmp(fields(m, h, context).data(), b.fields.data(), 32))) refused = "fields";
        std::vector<std::array<u32, 6>> f(n);
        if (!refused) { memcpy(f.data(), b.f.data(), 24 * n); std::sort(f.begin(), f.end()); if (std::adjacent_find(f.begin(), f.end()) != f.end()) refused = "distinctness"; }
        if (refused) return;
        int k = p.records / m; tree.resize(2 * k);
        for (int j = 0; j < k; j++) tree[k + j] = element_leaf(j, &b.top[j * D]);
        for (int v = k - 1; v > 0; v--) tree[v] = element_node(tree[2 * v], tree[2 * v + 1]);
        id = full_id(first_id(b.salt, m, tree[1]), tags);
        for (int i = 0; i < n; i++) chi.push_back(check_value(id, i, h[i], &b.f[6 * i], {b.P[2 * i], b.P[2 * i + 1]}));
        z = std::make_unique<Salted>(p, b.salt, false);
    }
    Poly element(u32 i) const { Poly U; shared_element(p, *z, &b.top[i / (N * p.colors) * D], U.data()); return U; }
    Reply reply(u32 i) const {
        Reply r{p.n, b.salt, {}, {}, i, {b.P[2 * i], b.P[2 * i + 1]}, tags};
        int j = i / (N * p.colors); memcpy(r.top.data(), &b.top[j * D], 4 * D);
        for (int v = tree.size() / 2 + j; v > 1; v /= 2) r.path.push_back(tree[v ^ 1]);
        return r;
    }
};
inline Batch aggregate(const std::vector<Ticket> &t, int m, const Digest &context, std::function<void(Argument &, Batch &)> tamper = nullptr) {
    Params p(CLUE, t.size(), m); std::vector<Buf<u32>> tables(p.elements); std::vector<Digest> h;
    for (int e = 0; e < p.elements; e++) { tables[e].resize(t.size() * D); for (size_t i = 0; i < t.size(); i++) memcpy(tables[e].p + i * D, t[i].e[e].data(), 4 * D); }
    for (auto &x : t) h.push_back(x.h);
    Batch b; Argument a(p, std::move(tables));
    a.tamper = tamper;
    a.commit_tickets(b);
    for (b.fields = fields(m, h, context); !a.pack(b);) step_counter(b.fields);
    a.commit_digits(b); a.finish(b);
    return b;
}
inline void fingerprint(const Ticket &T, const Salted &z, u32 *f) { const u32 *p[12]; for (int e = 0; e < 12; e++) p[e] = T.e[e].data(); z.forms.apply(p, nullptr, f); }
struct Sender {
    Address a; Digest ad, k; int color, m; std::unique_ptr<Shifted> x = std::make_unique<Shifted>(); bool filler = false; Digest prf;
    bool start(const Opened &o) { if (!pay(a, o, color, m)) return false; rebuild(a, o, ad, k, color, m, *x); return true; }
    void start_filler(Stream &g) { filler = true; for (Poly &e : x->T.e) g.uniform(e.data(), D); g.read(x->T.h.data(), 32); g.read(prf.data(), 32); }
    // Rule D1: id and chi are those under the block header. z is the expansion of the reply's salt.
    std::optional<Pair> finish(const Reply &r, const Salted &z, const Digest &id, const Half &chi, bool tie = true) const {
        if (z.salt != r.salt || z.p.colors != m || r.i >= (u32)r.n || r.P[0] >= Q || r.P[1] >= Q) return {};
        u32 j = r.i / (N * m), f[6]; Digest at = element_leaf(j, r.top.data());
        for (size_t l = 0; l < r.path.size(); l++) at = j >> l & 1 ? element_node(r.path[l], at) : element_node(at, r.path[l]);
        if (tie && full_id(first_id(r.salt, m, at), r.tags) != id) return {};
        fingerprint(x->T, z, f);
        if (check_value(id, r.i, x->T.h, f, r.P) != chi || (int)(r.i / N % m) != color || r.i % N == 0) return {};
        Pair y; Poly U, zeta = z.zeta(r.i / N);
        if (filler) { u32 w[2]; Oracle(prf).put(r.salt).stream().uniform(w, 2); for (int c = 0; c < 2; c++) { w[c] = add(sub(w[c], r.P[c]), zeta[2 * (r.i % N) + c]); if (w[c] == Q - 1) return {}; } return Pair{w[0] / STEP, w[1] / STEP}; }
        shared_element(z.p, z, r.top.data(), U.data());
        if (!tag(*x, z, U, r.i, r.P, zeta, y)) return {};
        return y;
    }
};
inline bool check(const Address &a, const Opened &o, const Digest &ad, const Digest &k, const Record &r, u32 i, const Pair &y) {
    if (r.refused || i >= (u32)r.p.n || i % N == 0) return false;
    auto x = std::make_unique<Shifted>(); u32 f[6]; Pair P = {r.b.P[2 * i], r.b.P[2 * i + 1]}, mine;
    rebuild(a, o, ad, k, i / N % r.p.colors, r.p.colors, *x);
    fingerprint(x->T, *r.z, f);
    return check_value(r.id, i, x->T.h, f, P) == r.chi[i] && tag(*x, *r.z, r.element(i), i, P, r.z->zeta(i / N), mine) && mine == y;
}
struct Scanner {                                     // Near, for all the slots of a batch
    const Wallet &w; const Salted &z; std::vector<Pair> eta; Poly pad, zeta;
    Scanner(const Wallet &w, const Salted &z) : w(w), z(z), eta(N) { Poly r; CLUE_SHAPE.regroup(w.s.data(), r.data()); for (int i = 0; i < N; i++) eta[i] = with_dither(z, i, r); }
    void record(const Poly &U, int index) { int c = index % z.p.colors; pad = pad_element(z, U, c, w.s, w.t1[c & 1], w.t2[c]); zeta = z.zeta(index); }
    int32_t offset(int i, int c, u32 y) const { return centered(sub(sub(y * STEP + STEP / 2, zeta[2 * i + c]), sub(pad[i + N * c], eta[i][c]))); }
    bool near(int i, const Pair &y) const { i %= N; return (abs(offset(i, 0, y[0])) <= (int)NEAR) & (abs(offset(i, 1, y[1])) <= (int)NEAR); }
};
}
