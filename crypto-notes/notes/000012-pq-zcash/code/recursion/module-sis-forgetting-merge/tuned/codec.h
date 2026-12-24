// The wire formats. The receiver of a body has the object's nodes, and recomputes t_0, y_0,
// v_0, the values of the tables and the copies of active and empty slots.
#pragma once
#include "verify.h"

typedef vector<u8> Bytes;

struct BitWriter {
    Bytes out;
    U pending = 0;
    int count = 0;
    void put(u64 v, int bits) {
        pending |= (U)(v & ((1ULL << bits) - 1)) << count;
        for (count += bits; count >= 8; count -= 8) out.push_back(pending), pending >>= 8;
    }
    void finish() {
        if (count) put(0, 8 - count);
    }
};

struct BitReader {
    const u8 *p, *end;
    U pending = 0;
    int count = 0;
    bool overrun = false;
    u64 get(int bits) {
        for (; count < bits; count += 8) {
            if (p == end) return overrun = true, 0;
            pending |= (U)*p++ << count;
        }
        u64 v = (u64)pending & ((1ULL << bits) - 1);
        pending >>= bits, count -= bits;
        return v;
    }
};

// A vector of integers is coded under a discrete Gaussian. The low bits of each value are
// sent as they are, and the rest goes through rANS. A value outside the table is escaped.
struct Gaussian {
    static constexpr int REACH = 95, SYMBOLS = 2 * REACH + 2, ESCAPE = SYMBOLS - 1;
    static constexpr int PRECISION = 18, INDEX_SHIFT = 8;
    u32 start[SYMBOLS + 1];
    u8 index[1 << (PRECISION - INDEX_SHIFT)];

    // Weights a^(n^2) with a = exp(-1 / 8 variance), in integers so that both sides agree.
    // Symbol h has n = 2h + 1 if low bits were cut off, and n = 2h otherwise.
    Gaussian(int variance, bool shifted) {
        auto mul = [](u64 a, u64 b) { return (u64)((U)a * b >> 62); };
        u64 a = 0, term = 1ULL << 62;
        for (int k = 1; term; k++) a += k & 1 ? term : -term, term /= 8 * variance * k;
        u64 weight[2 * REACH + 2], step = a, a2 = mul(a, a), total = 0;
        weight[0] = 1ULL << 62;
        for (int n = 1; n < 2 * REACH + 2; n++) weight[n] = mul(weight[n - 1], step), step = mul(step, a2);
        auto of = [&](int s) { return weight[abs(2 * (s - REACH) + shifted)] >> 24; };
        for (int s = 0; s < ESCAPE; s++) total += of(s);
        u32 frequency[SYMBOLS], sum = 0, spare = (1 << PRECISION) - SYMBOLS;
        for (int s = 0; s < SYMBOLS; s++) sum += frequency[s] = 1 + (s < ESCAPE ? of(s) * spare / total : 0);
        frequency[REACH] += (1 << PRECISION) - sum;
        start[0] = 0;
        for (int s = 0; s < SYMBOLS; s++) start[s + 1] = start[s] + frequency[s];
        for (u32 i = 0, s = 0; i < sizeof index; i++) {
            while (start[s + 1] <= i << INDEX_SHIFT) s++;
            index[i] = s;
        }
    }
    static const Gaussian &get(int variance, bool shifted) {
        static unique_ptr<Gaussian> made[256][2];
        auto &g = made[variance][shifted];
        if (!g) g.reset(new Gaussian(variance, shifted));
        return *g;
    }
};

// Range ANS (Duda, arXiv 1311.2540), streamed. m = 2^K, symbol s owns [c, c+f) of [0, m).
// State x in I = [l, b*l), l = 2^31, b = 2^32. m divides l, so the encoder's and
// decoder's digit moves mirror each other. The decoder reads digits last-out first.
template <int K> struct Ans {
    static_assert(12 <= K && K <= 24, "m must divide l");
    static constexpr u64 L = u64(1) << 31;  // l
    u64 state = L;

    // C(s,x) = m*floor(x/f) + (x mod f) + c. It is in I iff x is in [f*l/m, f*b*l/m).
    // f*b*l/m <= 2^63. One digit suffices: x/b < l <= f*b*l/m.
    template <class Sink> void put(u32 c, u32 f, Sink out) {
        if (state >= u64(f) << (63 - K)) { out(u32(state)); state >>= 32; }
        u64 q = state / f;
        state = (q << K) + (state - q * f) + c;
    }

    // x mod m; the symbol is the s with c <= slot < c+f.
    u32 slot() const { return u32(state) & ((u32(1) << K) - 1); }

    // D(x) = f*floor(x/m) + (x mod m) - c. True iff the new x < l.
    bool take(u32 c, u32 f) {
        state = f * (state >> K) + (slot() - c);
        return state < L;
    }

    // x = b*x + digit. One digit suffices: 1 <= x < l gives b <= b*x + digit < b*l.
    void feed(u32 digit) { state = state << 32 | digit; }
};
typedef Ans<Gaussian::PRECISION> Coder;

struct Encoder {
    BitWriter raw;
    struct Coded {
        u32 start, frequency;
    };
    vector<Coded> symbols;

    void field(const u64 *v, size_t n) {
        for (size_t i = 0; i < n; i++) raw.put(v[i], 48);
    }
    template <class T> void gaussian(const T *v, size_t n) {
        double energy = 0;
        for (size_t i = 0; i < n; i++) energy += (double)v[i] * v[i];
        int shift = 0;
        for (energy /= n; energy >= 255.5; energy /= 4) shift++;
        int variance = max(1, (int)(energy + .5));
        raw.put(shift, 6), raw.put(variance, 8);
        auto &g = Gaussian::get(variance, shift);
        for (size_t i = 0; i < n; i++) {
            i64 high = (i64)v[i] >> shift;
            int s = abs(high) <= g.REACH ? high + g.REACH : g.ESCAPE;
            symbols.push_back({g.start[s], g.start[s + 1] - g.start[s]});
            if (s == g.ESCAPE)
                raw.put(v[i], 49);
            else if (shift)
                raw.put(v[i], shift);
        }
    }
    double bytes_so_far() const {
        double bits = 8. * raw.out.size() + raw.count;
        for (auto &s : symbols) bits += Gaussian::PRECISION - log2(s.frequency);
        return bits / 8;
    }
    // The length of the rANS part (3 bytes), that part, and the raw bits.
    Bytes finish() {
        vector<u32> words;
        Coder coder;
        for (size_t i = symbols.size(); i--;)
            coder.put(symbols[i].start, symbols[i].frequency, [&](u32 digit) { words.push_back(digit); });
        words.push_back(coder.state), words.push_back(coder.state >> 32);
        reverse(words.begin(), words.end());
        raw.finish();
        Bytes out(3 + 4 * words.size());
        size_t n = words.size();
        memcpy(out.data(), &n, 3);
        memcpy(out.data() + 3, words.data(), 4 * n);
        out.insert(out.end(), raw.out.begin(), raw.out.end());
        return out;
    }
};

struct Decoder {
    BitReader raw, words;
    Coder coder;
    bool malformed = false;

    explicit Decoder(const Bytes &in) {
        size_t n = 0;
        if (in.size() >= 3) memcpy(&n, in.data(), 3);
        malformed = in.size() < 3 + 4 * n || n < 2;
        const u8 *split = in.data() + (malformed ? 0 : 3 + 4 * n);
        words = {malformed ? split : in.data() + 3, split};
        raw = {split, in.data() + in.size()};
        coder.state = words.get(32);
        coder.feed(words.get(32));
    }
    void field(u64 *v, size_t n) {
        for (size_t i = 0; i < n; i++) v[i] = raw.get(48);
    }
    template <class T> void gaussian(T *v, size_t n) {
        int shift = raw.get(6), variance = raw.get(8);
        if (!variance || shift > 42) return malformed = true, void();
        auto &g = Gaussian::get(variance, shift);
        for (size_t i = 0; i < n; i++) {
            u32 slot = coder.slot(), s = g.index[slot >> g.INDEX_SHIFT];
            while (g.start[s + 1] <= slot) s++;
            if (coder.take(g.start[s], g.start[s + 1] - g.start[s])) coder.feed(words.get(32));
            i64 value = s == g.ESCAPE ? (i64)raw.get(49) << 15 >> 15
                                      : (i64)((int)s - g.REACH) << shift | (shift ? raw.get(shift) : 0);
            v[i] = value;
            if (v[i] != value) malformed = true;
        }
    }
    bool finished() const {
        return !malformed && !raw.overrun && !words.overrun && raw.p == raw.end && !raw.pending &&
               words.p == words.end && coder.state == Coder::L;
    }
};

// ---- Ring arithmetic for the omitted column

static FV ring_product(const FV &a, const FV &b) { // modulo X^n + 1
    int n = a.size();
    FV out(n);
    for (int k = 0; k < n; k++) {
        U plus = 0, minus = 0;
        for (int i = 0; i <= k; i++) plus += (U)a[i] * b[k - i];
        for (int i = k + 1; i < n; i++) minus += (U)a[i] * b[n + k - i];
        out[k] = sb(red(plus), red(minus));
    }
    return out;
}

// 1 / a(X) = a(-X) / b(X^2), where b(X^2) = a(X) a(-X).
static FV ring_inverse(const FV &a) {
    int n = a.size();
    if (n == 1) return {inv(a[0])};
    FV mirror = a, half(n / 2), spread(n);
    for (int i = 1; i < n; i += 2) mirror[i] = sb(0, a[i]);
    FV even = ring_product(a, mirror);
    for (int i = 0; i < n / 2; i++) half[i] = even[2 * i];
    half = ring_inverse(half);
    for (int i = 0; i < n / 2; i++) spread[2 * i] = half[i];
    return ring_product(mirror, spread);
}

// ---- Bodies

enum SlotForm { DERIVED, EMPTY, SENT };

// X and the copy rows that an honest parent has for this child, apart from X_17 to X_24.
static void expected_copy(const Record &rec, const KV &I, const K &s, K *X, Copy &copy) {
    u8 tag[TAG];
    for (int n = 0; n < BASE_U; n++) X[n] = I[pos(n)];
    X[BASE_U] = link_query(rec, s, tag);
    copy = rec.cp;
}

struct Parts {
    double z, t, f, y, v, g, X, copies;
};

// The node must be derived. Returns nothing if a cut slot's c' is not ternary.
static Bytes encode(const Node &node, const Body &b, Parts *parts = nullptr) {
    Encoder e;
    double before = 0;
    auto account = [&](double Parts::*part) {
        if (!parts) return;
        double now = e.bytes_so_far();
        parts->*part += now - before, before = now;
    };
    if (parts) *parts = {};
    for (int n = 0; n < 3; n++) e.raw.put(b.nonce[n], 8);
    for (int s = 0; s < SLOTS; s++) {
        SlotForm form = DERIVED;
        if (!node.child[s]) {
            K X[BASES];
            static Copy copy;
            expected_copy(dummy.rec, dummy.I, dummy_symbol, X, copy);
            bool same = !memcmp(X, b.X[s], sizeof X) && !memcmp(&copy, &b.copy[s], sizeof copy);
            form = same ? EMPTY : SENT;
            e.raw.put(form == SENT, 1);
        }
        if (form != EMPTY) e.field(b.X[s][17].a, 3 * 8);
        account(&Parts::X);
        if (form != SENT) continue;
        auto &cp = b.copy[s];
        e.field(b.X[s][0].a, 3 * 17);
        for (int j = 0; j < P; j++)
            for (int l = 0; l < D; l++) {
                if (abs(cp.c[j][l]) > 1) return {};
                e.raw.put(cp.c[j][l] != 0, 1);
                if (cp.c[j][l]) e.raw.put(cp.c[j][l] > 0, 1);
            }
        e.gaussian(cp.psi1[0], 97 * D);
        for (int n = 0; n < 3; n++)
            for (int l = 0; l < D; l++) {
                if (l < (kHashed ? DIGEST : D))
                    e.raw.put(cp.digest[n][l] + 128, 8);
                else if (cp.digest[n][l])
                    return {};
            }
        account(&Parts::copies);
    }
    e.field(b.t[1][0], (P - 1) * KA * D), account(&Parts::t);
    e.field(b.y[1][0].a, (P - 1) * 3 * D), account(&Parts::y);
    if (!kLate) e.field(b.f[0].a, 9 * M), account(&Parts::f);
    i64 centered[D];
    for (int j = 1; j < P; j++) {
        for (int l = 0; l < D; l++) centered[l] = ce(b.v[j][l]);
        e.gaussian(centered, D);
    }
    account(&Parts::v);
    for (int j = 0; j < GATED; j++) {
        e.raw.put(b.g[j][0], 27);
        for (int l = 1; l < D; l++) centered[l] = ce(b.g[j][l]);
        e.gaussian(centered + 1, D - 1);
    }
    account(&Parts::g);
    e.gaussian(b.z.data(), CELLS), account(&Parts::z);
    return e.finish();
}

// The node must be derived. Returns null on a malformed string.
static shared_ptr<Body> decode(const Node &node, const Bytes &in) {
    auto body = make_shared<Body>();
    Body &b = *body;
    Decoder d(in);
    for (int n = 0; n < 3; n++) b.nonce[n] = d.raw.get(8);
    for (int s = 0; s < SLOTS; s++) {
        auto &child = node.child[s];
        SlotForm form = child ? DERIVED : d.raw.get(1) ? SENT : EMPTY;
        auto &cp = b.copy[s];
        if (form == DERIVED) expected_copy(child->rec, child->I, node.s[s], b.X[s], cp);
        if (form == EMPTY) expected_copy(dummy.rec, dummy.I, dummy_symbol, b.X[s], cp);
        if (form != EMPTY) d.field(b.X[s][17].a, 3 * 8);
        if (form != SENT) continue;
        d.field(b.X[s][0].a, 3 * 17);
        for (int j = 0; j < P; j++)
            for (int l = 0; l < D; l++) cp.c[j][l] = !d.raw.get(1) ? 0 : d.raw.get(1) ? 1 : -1;
        d.gaussian(cp.psi1[0], 97 * D);
        for (int n = 0; n < 3; n++)
            for (int l = 0; l < (kHashed ? DIGEST : D); l++) cp.digest[n][l] = (int)d.raw.get(8) - 128;
    }
    d.field(b.t[1][0], (P - 1) * KA * D);
    d.field(b.y[1][0].a, (P - 1) * 3 * D);
    if (!kLate) d.field(b.f[0].a, 9 * M);
    i64 centered[D];
    for (int j = 1; j < P; j++) {
        d.gaussian(centered, D);
        for (int l = 0; l < D; l++) b.v[j][l] = fq(centered[l]);
    }
    for (int j = 0; j < GATED; j++) {
        b.g[j][0] = d.raw.get(27);
        d.gaussian(centered + 1, D - 1);
        for (int l = 1; l < D; l++) b.g[j][l] = fq(centered[l]);
    }
    d.gaussian(b.z.data(), CELLS);
    if (!d.finished() || !z_is_small(b.z)) return nullptr;

    // Solve (K4) for column 0, whose entries are still zero.
    const Record &rec = node.rec;
    KV L = lagrange(rec.r, M);
    Folded left(rec, L.data());
    FV c0(D);
    for (int l = 0; l < D; l++) c0[l] = fq(rec.cp.c[0][l]);
    c0 = ring_inverse(c0);
    auto solve = [&](auto term, auto folded) {
        u64 right[256];
        FV rest(D);
        combine(rec.cp, term, right);
        for (int l = 0; l < D; l++) rest[l] = sb(folded(l), sb(right[l], right[l + D]));
        return ring_product(c0, rest);
    };
    for (int r = 0; r < KA; r++) {
        FV t = solve([&](int j, int l) { return b.t[j][r][l]; }, [&](int l) { return left.t[r][l]; });
        copy(t.begin(), t.end(), b.t[0][r]);
    }
    for (int c = 0; c < 3; c++) {
        FV y = solve([&](int j, int l) { return b.y[j][l].a[c]; }, [&](int l) { return left.y[l].a[c]; });
        for (int l = 0; l < D; l++) b.y[0][l].a[c] = y[l];
    }
    FV v = solve([&](int j, int l) { return b.v[j][l]; }, [&](int l) { return left.v[l]; });
    copy(v.begin(), v.end(), b.v[0]);
    for (int n = 0; n < 2; n++) yeval(table[n].data(), L.data(), b.y[P + n]);
    return body;
}

// ---- Nodes

struct ChainParts {
    size_t nodes, statements, kept, active, cut, shape;
};

// The nodes under top, children first. A node has one byte that marks its active slots, its
// statements and its digests (riding: preimages). An active slot has the child's index, in
// four bytes, and s. A cut slot has its tag and fingerprint.
static Bytes encode_nodes(const Node &top, ChainParts *parts = nullptr) {
    BitWriter w;
    ChainParts count = {};
    map<const Node *, int> index;
    auto bytes = [&](size_t &part, const u8 *p, int n) {
        for (int i = 0; i < n; i++) w.put(p[i], 8);
        part += n;
    };
    auto element = [&](size_t &part, const K &x) {
        for (u64 a : x.a) w.put(a, 48);
        part += 18;
    };
    auto walk = [&](auto &self, const Node &n) -> void {
        if (index.count(&n)) return;
        for (auto &child : n.child)
            if (child) self(self, *child);
        w.put(!!n.child[0] + 2 * !!n.child[1], 8), count.shape++;
        bytes(count.statements, n.x[0], sizeof n.x);
        for (auto &kept : n.kept) bytes(count.kept, kept, kHashed ? DIGEST : D);
        for (int s = 0; s < SLOTS; s++)
            if (n.child[s]) {
                w.put(index.at(&*n.child[s]), 32), count.shape += 4;
                element(count.active, n.s[s]);
            } else {
                bytes(count.cut, n.tag[s], TAG);
                element(count.cut, n.fp[s]);
            }
        index[&n] = count.nodes++;
    };
    walk(walk, top);
    if (parts) *parts = count;
    return w.out;
}

// Returns the last node, which is the top, or null on a malformed string.
static shared_ptr<Node> decode_nodes(const Bytes &in) {
    BitReader r{in.data(), in.data() + in.size()};
    vector<shared_ptr<Node>> nodes;
    auto bytes = [&](u8 *p, int n) {
        for (int i = 0; i < n; i++) p[i] = r.get(8);
    };
    auto element = [&](K &x) {
        for (u64 &a : x.a) a = r.get(48);
    };
    while (r.p != r.end) {
        auto n = make_shared<Node>();
        int active = r.get(8);
        if (active > 3) return nullptr;
        bytes(n->x[0], sizeof n->x);
        for (auto &kept : n->kept) bytes(kept, kHashed ? DIGEST : D);
        for (int s = 0; s < SLOTS; s++)
            if (active >> s & 1) {
                size_t child = r.get(32);
                if (child >= nodes.size()) return nullptr;
                n->child[s] = nodes[child];
                n->height = max(n->height, nodes[child]->height + 1);
                element(n->s[s]);
            } else {
                bytes(n->tag[s], TAG);
                element(n->fp[s]);
            }
        nodes.push_back(n);
    }
    if (r.overrun || nodes.empty()) return nullptr;
    for (size_t i = 0; i + 1 < nodes.size(); i++)
        if (nodes[i].use_count() == 1) return nullptr; // a second top
    return nodes.back();
}
