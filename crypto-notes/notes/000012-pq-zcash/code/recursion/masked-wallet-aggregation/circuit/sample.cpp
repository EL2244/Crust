// Stand-in programs for P_V and P_S, with records that pass. They have the parts of a wallet proof's verifier
// (a transcript, columns, 4-ary Merkle paths, hints of three kinds, five stages of products) and its counts, but prove
// nothing.
//   sample small|full groups seed DIR   writes DIR/V.prog, S.prog, records, list (plain tail) and list-marked (tail
//   with bounds)
extern "C" {
#include "field.h"
}
#include <algorithm>
#include <array>
#include <map>
#include <random>
#include <string>
#include <vector>
using std::vector;
typedef uint32_t u32;
typedef u128 K;
enum : u32 { NOL = ~0u };
static FILE *create(const std::string &p) {
    FILE *f = fopen(p.c_str(), "wb");
    if (!f) perror(p.c_str()), exit(1);
    return f;
}
struct Op {
    u32 t, d, a, b;
    u64 c;
};
struct Wire {
    u8 t, dep, op, pad;
    u32 map, k, src, ln[4], x0, nx, l0, nl, p0, np;
};
struct Pair {
    u32 a, b;
};
struct Fx {
    u32 ln[6], pad[2];
    K c;
};
static K mul(K a, K b) { return fu(fm(uf(a), uf(b))); }
struct Sizes {
    int calls, hints, queries, blocks, depth, free, E[5], responses;
};

struct Builder {
    Sizes z;
    int lane;
    std::mt19937_64 shape, data; // shape fixes the program, data the record
    vector<Op> ops;
    vector<Wire> w;
    vector<u32> X, az;
    vector<Pair> L, P;
    vector<K> kc{0}, mp, val;
    vector<Fx> fx;
    vector<u64> ln;
    vector<u8> rec;
    std::map<K, u32> kix{{0, 0}};
    int ncall = 0, nhint = 0, half = 0, left;
    u32 emap;
    Builder(Sizes s, int lane, u64 seed) : z(s), lane(lane), shape(lane + 1), data(seed), ln(102400), left(s.free) {}
    static u32 in(int s, int l) { return 50 * s + 2 * l; }
    static u32 out(int s, int l) { return in(s, l) + 1; }
    u64 get(u32 l) { return l == NOL ? 0 : ln[l]; }
    u32 cst(K c) {
        auto i = kix.find(c);
        if (i != kix.end()) return i->second;
        kc.push_back(c);
        return kix[c] = kc.size() - 1;
    }
    template <class T> u32 map(T f) {
        for (int i = 0; i < 128; i++) mp.push_back(f(i));
        return mp.size() / 128 - 1;
    }
    K apply(u32 m, K x) {
        K r = 0;
        for (int i = 0; i < 128; i++)
            if (x >> i & 1) r ^= mp[128 * m + i];
        return r;
    }
    // ---- ops ----
    void read(u32 d, u64 v, int n = 8) {
        ops.push_back({0, d, (u32)rec.size(), NOL, (u64)n});
        for (int i = 0; i < n; i++) rec.push_back(v >> 8 * i);
        ln[d] = n < 8 ? v & ((1ull << 8 * n) - 1) : v;
    }
    void copy(u32 d, u32 a, u64 c) {
        ops.push_back({1, d, a, NOL, c});
        ln[d] = c ^ get(a);
    }
    void tie(u32 d, u32 a, u64 c) { // a copy or constant, and half of a lane constraint
        copy(d, a, c);
        if (half ^= 1)
            fx.push_back({{d, a, NOL, NOL, NOL, NOL}, {}, c});
        else {
            Fx &f = fx.back();
            f.ln[2] = d;
            f.ln[3] = a;
            f.c ^= (K)c << 64;
        }
    }
    void swap4(u32 d, u32 b, u32 a, int bit) {
        ops.push_back({3, d, a, b, (u64)bit});
        if (ln[a] >> bit & 1)
            for (int i = 0; i < 8; i += 2) std::swap(ln[d + i], ln[b + i]);
    }
    void call(int s) {
        ops.push_back({2, (u32)s, 0, 0, 0});
        u64 a[25];
        for (int i = 0; i < 25; i++) a[i] = ln[in(s, i)];
        kp(a, 24);
        for (int i = 0; i < 25; i++) ln[out(s, i)] = a[i];
    }
    static u64 tagw(u64 kind, u64 number, u64 index) { return index | kind << 32 | number << 40 | 0x9full << 56; }
    void zeros(int s, int from, int to) {
        for (int l = from; l < to; l++) tie(in(s, l), NOL, 0);
    }
    // ---- wires ----
    u32 put(Wire x, K v) {
        w.push_back(x);
        val.push_back(v);
        return w.size() - 1;
    }
    u32 view(u32 m, u32 a, u32 b, u32 c = NOL, u32 d = NOL) { // map m of (a + c, b + d)
        Wire x = {0};
        x.map = m;
        x.ln[0] = a;
        x.ln[1] = c;
        x.ln[2] = b;
        x.ln[3] = d;
        K v = get(a) ^ get(c) | (K)(get(b) ^ get(d)) << 64;
        return put(x, m ? apply(m, v) : v);
    }
    u32 sum(K c, vector<u32> xs, vector<std::pair<u32, K>> ls = {}, vector<Pair> ps = {}) {
        Wire x = {1};
        x.k = cst(c);
        x.x0 = X.size();
        x.nx = xs.size();
        x.l0 = L.size();
        x.nl = ls.size();
        x.p0 = P.size();
        x.np = ps.size();
        int d = 0;
        for (u32 i : xs) X.push_back(i), c ^= val[i], d = std::max<int>(d, w[i].dep);
        for (auto t : ls)
            L.push_back({t.first, cst(t.second)}), c ^= mul(val[t.first], t.second),
                d = std::max<int>(d, w[t.first].dep);
        for (auto t : ps)
            P.push_back(t), c ^= mul(val[t.a], val[t.b]), d = std::max<int>(d, 1 + std::max(w[t.a].dep, w[t.b].dep));
        x.dep = d;
        return put(x, c);
    }
    void zero(u32 i) {
        az.push_back(i);
        if (val[i]) {
            fprintf(stderr, "constraint %zu fails\n", az.size());
            exit(1);
        }
    }
    u32 pub(int k, u64 v) {
        Wire x = {2};
        x.k = k;
        return put(x, v);
    }
    u32 hint(u32 src, int op, K v, u32 x0 = 0) {
        u32 l = in(z.calls + nhint / 12, nhint % 12 * 2);
        nhint++;
        Wire x = {3};
        x.op = op;
        x.src = src;
        x.x0 = x0;
        x.ln[0] = l;
        x.ln[2] = l + 2;
        x.ln[1] = x.ln[3] = NOL;
        ln[l] = v;
        ln[l + 2] = v >> 64;
        return put(x, v);
    }
    u32 copied(u32 a) {
        u32 h = hint(a, 0, val[a]);
        zero(sum(0, {h, a}));
        return h;
    }
    u32 inverse(u32 a) {
        u32 h = hint(a, 1, fu(finv(uf(val[a]))));
        zero(sum(1, {}, {}, {{h, a}}));
        return h;
    }
    u32 pick(const vector<u32> &v) { return v[shape() % v.size()]; }
    K coef() {
        static vector<K> c;
        if (c.empty()) {
            std::mt19937_64 g(7);
            for (int i = 0; i < 4096; i++) c.push_back((K)g() << 64 | g() | 2);
        }
        return c[shape() % 4096];
    }

    vector<u32> words; // wires of depth 0
    // a step of the transcript: state, up to 16 lanes of message, tag; v gives the lanes that are forced
    int step(int prev, int number, int lanes, vector<u64> v = {}, int nonce = 0) {
        int s = ncall++;
        for (int l = 0; l < 4; l++)
            prev < 0 ? tie(in(s, l), NOL, 0x4446ull + l + 16 * lane) : tie(in(s, l), out(prev, l), 0);
        for (int l = 0; l < lanes; l++) read(in(s, 4 + l), l < (int)v.size() ? v[l] : data());
        left -= lanes + (prev < 0 ? 0 : 4);
        zeros(s, 4 + lanes, 20);
        if (nonce) { // four bytes of nonce in the tag, and grinding bits in Out lane 20
            static u32 hi = 0, g = 0;
            if (nonce == 1)
                hi = map([](int i) { return i >= 32 && i < 64 ? (K)1 << i : 0; }),
                g = map([](int i) { return i < 3 ? (K)1 << i : 0; });
            u64 a[25], n = 0;
            for (;; n++) {
                for (int l = 0; l < 20; l++) a[l] = ln[in(s, l)];
                a[20] = tagw(1, number, n);
                a[21] = a[22] = a[23] = a[24] = 0;
                kp(a, 24);
                if (!(a[20] & 7)) break;
            }
            read(in(s, 20), n, 4);
            copy(in(s, 20), in(s, 20), tagw(1, number, 0));
            left--;
            zeros(s, 21, 25);
            call(s);
            late.push_back({s, (int)hi, (int)g, number});
        } else
            tie(in(s, 20), NOL, tagw(1, number, 0)), zeros(s, 21, 25), call(s);
        return s;
    }
    vector<std::array<int, 4>> late;
    // the products of one stage: e factors of depth d - 1, six products each, eight products to a sum
    vector<u32> stage(int d, int e, vector<vector<u32>> &pool, vector<u32> &open) {
        vector<u32> made, partner;
        vector<Pair> ps;
        const vector<u32> &top = pool[d - 1];
        for (int i = 0; i < 3 * e; i++) partner.push_back(sum(0, {pick(pool[shape() % d])}, {{pick(pool[0]), coef()}}));
        for (int i = 0; i < e; i++) {
            u32 u = d == 1 ? top[i % top.size()] : sum(0, {top[i % top.size()]}, {{pick(pool[shape() % d]), coef()}});
            if (d == 1 && i >= (int)top.size()) u = sum(coef(), {u, pick(top)});
            for (int j = 0; j < 6; j++) {
                ps.push_back({u, partner[(3 * i + j) % partner.size()]});
                if (ps.size() == 8) made.push_back(sum(0, {}, {}, ps)), ps.clear();
            }
        }
        if (ps.size()) made.push_back(sum(0, {}, {}, ps));
        for (size_t i = d < 5 ? std::min<size_t>(made.size(), z.E[d] / 2) : 0; i < made.size(); i++)
            open.push_back(made[i]); // not read by the next stage
        return made;
    }
    void build(const u64 *statement) {
        map([](int i) { return (K)1 << i; });
        emap = map([](int i) { return i < 16 ? fu(CB[i]) : 0; });
        u32 frob = map([](int i) { return fu(fsn(uf((K)1 << i), 64)); }),
            square = map([](int i) { return fu(fs(uf((K)1 << i))); }), part[8], bit[64], field[16];
        for (int j = 0; j < 8; j++) part[j] = map([&](int i) { return i / 16 == j ? fu(CB[i % 16]) : 0; });
        int np = lane ? 4 : 8, paths = z.queries * (z.blocks + z.depth), roots = (z.queries + 3) / 4,
            resp = (z.responses + 7) / 8, steps = z.calls - paths - roots - resp - 2;
        int s = step(-1, 0, 16, vector<u64>(statement, statement + np)), number = 1, first = s;
        int sq = ncall++;
        for (int l = 0; l < 4; l++)
            tie(in(sq, l), out(s, l), 0); // a squeeze: the second copy of these Out lanes is defined by the first
        zeros(sq, 4, 20);
        tie(in(sq, 20), NOL, tagw(4, 0, 0));
        zeros(sq, 21, 25);
        call(sq);
        // paths: query q reads its position from 16 bits of the squeeze
        vector<int> tops;
        vector<std::array<u32, 4>> nodes, tags;
        for (int q = 0; q < z.queries; q++) {
            u32 pos = out(sq, 4 + q / 4);
            int sh = 16 * (q % 4), bits = 2 * z.depth, c = -1;
            auto tag = [&](int t, int kind, int num, int h) {
                u64 k = tagw(kind, num, (u64)q << (bits - 2 * h));
                ops.push_back({5, in(t, 20), pos, (u32)(sh + 2 * h + 256 * (bits - 2 * h)), k});
                ln[in(t, 20)] = k ^ (ln[pos] >> (sh + 2 * h) & ((1ull << (bits - 2 * h)) - 1));
                tags.push_back({(u32)t, pos, (u32)(sh + 2 * h), (u32)(bits - 2 * h)});
                left--;
            };
            for (int b = 0; b < z.blocks; b++) {
                int t = ncall++;
                for (int l = 0; l < 20; l++) b &&l < 4 ? tie(in(t, l), out(c, l), 0) : read(in(t, l), data());
                if (!b)
                    tag(t, 2, 0, 0);
                else
                    tie(in(t, 20), in(t - b, 20), (u64)b << 40);
                zeros(t, 21, 25);
                call(t);
                c = t;
                left -= 20;
            }
            for (int h = 0; h < z.depth; h++) {
                int t = ncall++;
                for (int l = 0; l < 4; l++) copy(in(t, l), out(c, l), 0);
                for (int l = 4; l < 16; l++) read(in(t, l), data());
                swap4(in(t, 0), in(t, 4), pos, sh + 2 * h);
                swap4(in(t, 0), in(t, 8), pos, sh + 2 * h + 1);
                swap4(in(t, 4), in(t, 12), pos, sh + 2 * h + 1);
                zeros(t, 16, 20);
                tag(t, 3, h + 1, h + 1);
                zeros(t, 21, 25);
                call(t);
                nodes.push_back({(u32)t, (u32)c, pos, (u32)(sh + 2 * h)});
                c = t;
                left -= 16;
            }
            tops.push_back(c);
        }
        for (int i = 0; i < roots; i++) { // steps that hold the tops of the paths
            int t = ncall++;
            for (int l = 0; l < 4; l++) tie(in(t, l), out(s, l), 0);
            if (i) left -= 4;
            for (int l = 0; l < 16; l++)
                if (4 * i + l / 4 < z.queries)
                    tie(in(t, 4 + l), out(tops[4 * i + l / 4], l % 4), 0), left--;
                else
                    tie(in(t, 4 + l), NOL, 0);
            tie(in(t, 20), NOL, tagw(1, number++, 0));
            zeros(t, 21, 25);
            call(t);
            s = t;
        }
        left -= 4 + 2 * z.hints + 4 * resp + 2 * z.responses; // the squeeze's state, the hints, and the last steps
        vector<int> msg;
        for (int i = 0; i < steps; i++) {
            int room = left - 4 * (steps - i) - (steps - i + 7 - (8 - i % 8) % 8) / 8,
                n = std::clamp((room + steps - i - 1) / (steps - i), 0, 16);
            s = step(s, number++, n, {}, i % 8 ? 0 : 1 + !!i);
            msg.push_back(s);
            msg.push_back(n);
        }
        // wires: the statement, tags, nonces and paths
        for (int k = 0; k < np; k++) {
            u32 a = view(0, in(first, 4 + k), NOL);
            zero(sum(0, {a, pub(k, statement[k])}));
        }
        for (auto t : late)
            zero(sum(tagw(1, t[3], 0), {view(t[1], in(t[0], 20), NOL)})), zero(view(t[2], out(t[0], 20), NOL));
        std::map<std::pair<u32, u32>, u32> fm_;
        std::map<u32, u32> bm;
        for (auto t : tags) {
            u32 &m = fm_[{t[2], t[3]}];
            if (!m)
                m = map([&](int i) {
                    return i < 64                                               ? (K)1 << i
                           : i - 64 >= (int)t[2] && i - 64 < (int)(t[2] + t[3]) ? (K)1 << (i - 64 - t[2])
                                                                                : 0;
                });
            u32 v = view(m, in(t[0], 20), t[1]);
            zero(sum(val[v], {v}));
        }
        auto bitv = [&](u32 l, u32 b) {
            u32 &m = bm[b];
            if (!m) m = map([&](int i) { return (K)(i == (int)b); });
            return view(m, l, NOL);
        };
        for (auto t : nodes) {
            u32 b0 = bitv(t[2], t[3]), b1 = bitv(t[2], t[3] + 1);
            for (int e = 0; e < 4; e += 2) {
                auto mux = [&](int o) {
                    return sum(0, {view(0, in(t[0], o), in(t[0], o + 1))}, {},
                               {{b0, view(0, in(t[0], o), in(t[0], o + 1), in(t[0], o + 4), in(t[0], o + 5))}});
                };
                u32 y = mux(e), x = mux(8 + e);
                zero(sum(0, {y, view(0, out(t[1], e), out(t[1], e + 1))}, {}, {{b1, sum(0, {y, x})}}));
            }
        }
        for (size_t i = 0; i < msg.size(); i += 2) {
            for (int l = 0; l + 1 < msg[i + 1]; l += 2) words.push_back(view(0, in(msg[i], 4 + l), in(msg[i], 5 + l)));
            for (int l = 4; l < 8; l += 2)
                words.push_back(view(l == 4 ? 0 : square, out(msg[i], l), out(msg[i], l + 1)));
        }
        for (int t = 2; t < 2 + paths; t++)
            if ((t - 2) % (z.blocks + z.depth) < z.blocks)
                for (int l = 4; l < 20; l += 2) words.push_back(view(l % 4 ? part[l / 4] : 0, in(t, l), in(t, l + 1)));
        // powers of one challenge outside GF(2^64), for hints that hold coordinates
        u32 x[8];
        x[0] = sum(1, {});
        x[1] = view(0, out(s, 8), out(s, 9));
        inverse(sum(0, {x[1], view(frob, out(s, 8), out(s, 9))}));
        for (int j = 2; j < 8; j++) x[j] = copied(sum(0, {}, {}, {{x[j - 1], x[1]}}));
        u32 x0 = X.size();
        for (int j = 0; j < 8; j++) X.push_back(x[j]);
        F col[128], inv[128];
        for (int i = 0; i < 128; i++) col[i] = fm(CB[i % 16], uf(val[x[i / 16]]));
        if (!lm_inv(col, inv)) abort();
        int spare = z.hints - 7, coords = spare / 20, invs = spare / 10;
        for (int phase = 0; phase < 2; phase++) { // the hints of the first half are words of the second
            vector<vector<u32>> pool{words};
            vector<u32> open, fresh;
            for (int d = 1; d <= 5; d++) pool.push_back(stage(d, z.E[d - 1] / 2, pool, open));
            int nh = phase ? z.hints - nhint : spare / 2, sinks = nh + (phase ? z.responses : 0);
            vector<u32> sink;
            for (int i = 0; i < sinks; i++) {
                vector<u32> g{pick(words)};
                for (size_t j = i; j < open.size(); j += sinks) g.push_back(open[j]);
                sink.push_back(sum(0, g));
            }
            for (int i = 0; i < nh; i++) {
                u32 a = sink[i];
                if (i < coords / 2) {
                    a = pick(words);
                    K c = 0;
                    for (int b = 0; b < 128; b++)
                        if (val[a] >> b & 1) c ^= fu(inv[b]);
                    u32 h = hint(a, 2, c, x0);
                    vector<Pair> ps;
                    for (int j = 0; j < 8; j++) ps.push_back({x[j], view(part[j], w[h].ln[0], w[h].ln[2])});
                    zero(sum(0, {a}, {}, ps));
                    sink[i + coords] = sum(0, {sink[i + coords], sink[i]});
                } else if (i < coords / 2 + invs / 2 && w[a].dep < 5)
                    fresh.push_back(inverse(a));
                else
                    fresh.push_back(copied(a));
            }
            if (phase)
                for (int i = 0; i < resp; i++) { // the last steps hold words that must equal wires
                    vector<u64> v;
                    int n = std::min(8, z.responses - 8 * i);
                    for (int j = 0; j < n; j++)
                        v.push_back(val[sink[nh + 8 * i + j]]), v.push_back(val[sink[nh + 8 * i + j]] >> 64);
                    left += 4 + 2 * n;
                    s = step(s, number++, 2 * n, v);
                    for (int j = 0; j < n; j++)
                        zero(sum(0, {sink[nh + 8 * i + j], view(0, in(s, 4 + 2 * j), in(s, 5 + 2 * j))}));
                }
            words.insert(words.end(), fresh.begin(), fresh.end());
        }
        if (ncall != z.calls || nhint != z.hints) {
            fprintf(stderr, "calls %d hints %d\n", ncall, nhint);
            exit(1);
        }
    }
    template <class T> static void vec(FILE *f, vector<T> &v) {
        u64 n = v.size();
        fwrite(&n, 8, 1, f);
        fwrite(v.data(), sizeof(T), n, f);
    }
    void write(std::string p) {
        FILE *f = create(p);
        u32 h[6] = {(u32)ncall, (u32)nhint, lane ? 4u : 8u, (u32)rec.size(), 5, emap};
        fwrite(h, 24, 1, f);
        vec(f, ops);
        vec(f, w);
        vec(f, X);
        vec(f, az);
        vec(f, L);
        vec(f, P);
        vec(f, kc);
        vec(f, mp);
        vec(f, fx);
        fclose(f);
    }
};

int main(int c, char **a) {
    if (c != 5 || (strcmp(a[1], "small") && strcmp(a[1], "full")) || atoi(a[2]) < 1)
        return fputs("usage: sample small|full groups seed DIR\n", stderr), 2;
    f_init();
    int full = !strcmp(a[1], "full"), n = atoi(a[2]);
    u64 seed = atoll(a[3]);
    std::string dir = a[4];
    Sizes z[2] = {{40, 41, 3, 3, 2, 700, {60, 90, 90, 60, 40}, 9}, {45, 38, 4, 2, 3, 760, {50, 80, 90, 50, 30}, 8}};
    if (full)
        z[0] = {716, 761, 26, 11, 5, 14360, {2260, 2828, 3218, 1638, 812}, 40},
        z[1] = {717, 761, 27, 10, 5, 14372, {2258, 2828, 3218, 1640, 812}, 42};
    std::mt19937_64 g(seed);
    vector<std::array<u64, 4>> T(8192), it(2 * n);
    vector<int> j(n);
    int na = std::min(8192, std::max(3, n / 2));
    for (auto &t : T)
        for (auto &x : t) x = g();
    for (auto &t : it)
        for (auto &x : t) x = g();
    for (int i = 0; i < n; i++) j[i] = g() % na;
    vector<vector<u8>> rec(2 * n);
    for (int i = 0; i < 2 * n; i++) {
        u64 st[8];
        memcpy(st, &it[i], 32);
        memcpy(st + 4, &T[j[i / 2]], 32);
        Builder b(z[i % 2], i % 2, seed * 100003 + i);
        b.build(st);
        rec[i] = b.rec;
        if (i < 2) {
            b.write(dir + (i ? "/S.prog" : "/V.prog"));
            printf("%c: calls %d hints %d wires %zu products %zu constraints %zu+%zu record %zu B, lanes left %d\n",
                   "VS"[i], b.ncall, b.nhint, b.w.size(), b.P.size(), b.az.size(), b.fx.size(), b.rec.size(), b.left);
        }
    }
    FILE *f = create(dir + "/records");
    for (auto &r : rec) fwrite(r.data(), 1, r.size(), f);
    fclose(f);
    f = create(dir + "/list");
    u32 h[2] = {(u32)n, (u32)na};
    fwrite(h, 8, 1, f);
    fwrite(it.data(), 64, n, f);
    fwrite(T.data(), 32, na, f);
    fclose(f);
    vector<uint16_t> u((n + 15) / 16 * 16);
    for (int i = 0; i < n; i++) u[i] = i % 3 ? j[i] + g() % (8192 - j[i]) : j[i];
    f = create(dir + "/list-marked");
    h[1] = 8192 + u.size() / 16 + 1;
    fwrite(h, 8, 1, f);
    fwrite(it.data(), 64, n, f);
    fwrite(T.data(), 32, 8192, f);
    fwrite(u.data(), 2, u.size(), f);
    u64 m[4] = {~0ull, ~0ull, ~0ull, ~0ull};
    fwrite(m, 32, 1, f);
    fclose(f);
}
