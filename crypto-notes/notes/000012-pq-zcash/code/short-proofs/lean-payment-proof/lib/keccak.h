// Keccak-f[1600] cut into segments and layers, and the pull-back of weights through one layer.
// A call is 6 rounds forward, then twice (3 backward and 6 forward from a committed state).
#pragma once
#include <array>
#include "field.h"

namespace lp {
constexpr u64 RC[24] = {0x1,
                        0x8082,
                        0x800000000000808a,
                        0x8000000080008000,
                        0x808b,
                        0x80000001,
                        0x8000000080008081,
                        0x8000000000008009,
                        0x8a,
                        0x88,
                        0x80008009,
                        0x8000000a,
                        0x8000808b,
                        0x800000000000008b,
                        0x8000000000008089,
                        0x8000000000008003,
                        0x8000000000008002,
                        0x8000000000000080,
                        0x800a,
                        0x800000008000000a,
                        0x8000000080008081,
                        0x8000000000008080,
                        0x80000001,
                        0x8000000080008008};
constexpr int RHO[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
constexpr int moved(int lane) { return lane / 5 + 5 * ((2 * (lane % 5) + 3 * (lane / 5)) % 5); }
inline u64 rol(u64 a, int r) {
    r &= 63;
    return r ? a << r | a >> (64 - r) : a;
}
constexpr int LAYERS = 6, SEGMENTS = 5, MAX_LANES = 45, SLOT_LANES = 65;
using Lanes = std::array<u64, MAX_LANES>;

inline void linear(const u64 *a, u64 *b) { // theta, rho, pi
    u64 c[5];
    for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    for (int i = 0; i < 25; i++) b[moved(i)] = rol(a[i] ^ c[(i + 4) % 5] ^ rol(c[(i + 1) % 5], 1), RHO[i]);
}
// On column parities theta multiplies by t = 1 + x + z/x. As t^64 has order 3, 1/t = t t^2 t^4 .. t^32 (t^64)^2.
inline void linear_inverse(const u64 *b, u64 *a) {
    u64 c[5] = {}, p[5], t[5];
    for (int i = 0; i < 25; i++) a[i] = rol(b[moved(i)], -RHO[i]), c[i % 5] ^= a[i];
    memcpy(p, c, 40);
    for (int k = 0; k < 7; k++) {
        int s = k < 6 ? 1 << k : 128;
        for (int x = 0; x < 5; x++) t[x] = p[x] ^ p[(x + 5 - s % 5) % 5] ^ rol(p[(x + s) % 5], s);
        memcpy(p, t, 40);
    }
    for (int i = 0; i < 25; i++) a[i] ^= c[i % 5] ^ p[i % 5];
}
inline void keccak_round(u64 *a, int r) {
    u64 b[25];
    linear(a, b);
    for (int i = 0; i < 25; i++) a[i] = b[i] ^ (~b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]);
    a[0] ^= RC[r];
}
inline void shake128(const u8 *in, size_t n, u8 *out, size_t outlen) { // one block in, one block out
    u64 a[25] = {};
    if (n) memcpy(a, in, n);
    ((u8 *)a)[n] ^= 0x1f;
    ((u8 *)a)[167] ^= 0x80;
    for (int r = 0; r < 24; r++) keccak_round(a, r);
    memcpy(out, a, outlen);
}

// The quadratic map of a layer on one row. Output o is the sum of the inputs p with bit o of linear[p] set, and of
// the products in[slot[s]] * in[q] of the terms with bit o of 'outs' set.
struct Gate {
    struct Term {
        int slot, q;
        u32 outs;
    };
    int nin, nout;
    vector<int> slot;
    u32 linear[9] = {};
    vector<Term> terms;
    void product(int o, int s, int q) {
        for (auto &t : terms)
            if (t.slot == s && t.q == q) {
                t.outs ^= 1 << o;
                return;
            }
        terms.push_back({s, q, 1u << o});
    }
};
constexpr int lane(int y, int p) { return p < 5 ? p + 5 * y : 25 + 4 * y + p - 5; } // entry p of row y
enum Kind { FORWARD, BACK_A, BACK_B };
// FORWARD is chi. BACK_A passes y on with four products, and BACK_B finishes the inverse of chi.
inline const Gate &gate(Kind kind) {
    static const std::array<Gate, 3> g = [] {
        std::array<Gate, 3> g;
        g[0] = {5, 5, {1, 3, 0}};
        for (int i = 0; i < 5; i++) {
            g[0].linear[i] |= 1 << i | 1 << (i + 3) % 5;
            int a = (i + 1) % 5, b = (i + 2) % 5;
            if (b == 1 || b == 3 || i == 3) std::swap(a, b);
            g[0].product(i, a == 1 ? 0 : a == 3 ? 1 : 2, b);
        }
        const int pair[4][2] = {{4, 2}, {4, 3}, {3, 2}, {3, 0}};
        g[1] = {5, 9, {4, 3}};
        for (int i = 0; i < 5; i++) g[1].linear[i] = 1 << i;
        for (int j = 0; j < 4; j++) g[1].product(5 + j, j / 2, pair[j][1]);
        g[2] = {9, 5, {0, 1}};
        auto carried = [&](int m) { // the input that holds the monomial m, or -1
            if (!(m & (m - 1))) return __builtin_ctz(m);
            for (int j = 0; j < 4; j++)
                if (m == (1 << pair[j][0] | 1 << pair[j][1])) return 5 + j;
            return -1;
        };
        for (int i = 0; i < 5; i++) { // x_i = y_i + (1 + y_(i+1))(y_(i+2) + (1 + y_(i+3)) y_(i+4))
            auto y = [&](int j) { return 1 << (i + j) % 5; };
            for (int m : {y(0), y(2), y(4), y(3) | y(4), y(1) | y(2), y(1) | y(4), y(1) | y(3) | y(4)}) {
                if (carried(m) >= 0)
                    g[2].linear[carried(m)] ^= 1 << i;
                else if (m & 1 && carried(m ^ 1) >= 0)
                    g[2].product(i, 0, carried(m ^ 1));
                else if (m & 2 && carried(m ^ 2) >= 0)
                    g[2].product(i, 1, carried(m ^ 2));
                else
                    abort();
            }
        }
        return g;
    }();
    return g[kind];
}
inline Kind kind_of(int segment, int layer) { return segment % 2 == 0 ? FORWARD : layer % 2 ? BACK_B : BACK_A; }
inline int round_of(int segment, int layer) {
    return segment % 2 == 0 ? 9 * (segment / 2) + layer : 9 * (segment / 2 + 1) - 1 - layer / 2;
}

// The inputs of every gate of one call, computed from the input state and the states after rounds 9 and 18.
struct Trace {
    Lanes in[LAYERS][SEGMENTS], top[SEGMENTS];
    Trace() {}
    Trace(const u64 *input, const u64 *state9, const u64 *state18) {
        for (int s = 0; s < SEGMENTS; s++) {
            Lanes z = {};
            memcpy(z.data(), s == 0 ? input : s < 3 ? state9 : state18, 200);
            for (int l = 0; l < LAYERS; l++) {
                Kind k = kind_of(s, l);
                const Gate &g = gate(k);
                Lanes &u = in[l][s], out = {};
                u = z;
                if (k == FORWARD) linear(z.data(), u.data());
                if (k == BACK_A) u[0] ^= RC[round_of(s, l)];
                for (int y = 0; y < 5; y++) {
                    auto add = [&](u32 outs, u64 v) {
                        for (; outs; outs &= outs - 1) out[lane(y, __builtin_ctz(outs))] ^= v;
                    };
                    for (int p = 0; p < g.nin; p++) add(g.linear[p], u[lane(y, p)]);
                    for (auto &t : g.terms) add(t.outs, u[lane(y, g.slot[t.slot])] & u[lane(y, t.q)]);
                }
                z = out;
                if (k == FORWARD) z[0] ^= RC[round_of(s, l)];
                if (k == BACK_B) linear_inverse(out.data(), z.data());
            }
            top[s] = z;
        }
    }
};

// Weights: one element of L for each bit, 64 to a lane.
using WLane = std::array<L, 64>;
using Weights = std::array<WLane, MAX_LANES>;
struct CallWeights {
    Weights seg[SEGMENTS];
};
inline void add_rotated(WLane &out, const WLane &a, int r) { // out[z] += a[z + r]
    r &= 63;
    add_to(out.data(), a.data() + r, 64 - r);
    add_to(out.data() + 64 - r, a.data(), r);
}
inline void pull_linear(Weights &w) { // weights on linear(a) become weights on a
    static thread_local WLane t[25], c[5];
    for (int i = 0; i < 25; i++) {
        int r = RHO[i];
        memcpy(&t[i][0], &w[moved(i)][r], 16 * (64 - r));
        memcpy(&t[i][64 - r], &w[moved(i)][0], 16 * r);
    }
    for (int x = 0; x < 5; x++) {
        c[x] = t[x];
        for (int y = 1; y < 5; y++) add_to(c[x].data(), t[x + 5 * y].data(), 64);
    }
    for (int x = 0; x < 5; x++) {
        WLane d = c[(x + 1) % 5];
        add_rotated(d, c[(x + 4) % 5], 1);
        for (int y = 0; y < 5; y++)
            for (int z = 0; z < 64; z += 4) store(&w[x + 5 * y][z], vxor(load(&t[x + 5 * y][z]), load(&d[z])));
    }
}
inline void pull_linear_inverse(Weights &w) { // weights on linear_inverse(b) become weights on b
    static thread_local WLane c[5], p[5], t[25];
    for (int x = 0; x < 5; x++) {
        c[x] = w[x];
        for (int y = 1; y < 5; y++) add_to(c[x].data(), w[x + 5 * y].data(), 64);
        p[x] = c[x];
    }
    for (int s : {1, 2, 4, 8, 16, 32, 128}) {
        for (int x = 0; x < 5; x++) {
            t[x] = p[x];
            add_to(t[x].data(), p[(x + s) % 5].data(), 64);
            add_rotated(t[x], p[(x + 5 - s % 5) % 5], s);
        }
        for (int x = 0; x < 5; x++) p[x] = t[x];
    }
    for (int x = 0; x < 5; x++) add_to(p[x].data(), c[x].data(), 64);
    for (int i = 0; i < 25; i++) {
        t[i] = w[i];
        add_to(t[i].data(), p[i % 5].data(), 64);
    }
    for (int i = 0; i < 25; i++) {
        int r = RHO[i];
        memcpy(&w[moved(i)][r], &t[i][0], 16 * (64 - r));
        memcpy(&w[moved(i)][0], &t[i][64 - r], 16 * r);
    }
}
inline void sum_outs(const Weights &w, int y, u32 outs, WLane &out) {
    out = w[lane(y, __builtin_ctz(outs))];
    for (outs &= outs - 1; outs; outs &= outs - 1) add_to(out.data(), w[lane(y, __builtin_ctz(outs))].data(), 64);
}
// Weights on a layer's results become weights on its gates' outputs. Returns the weighted constant.
inline L to_gate_outputs(CallWeights &w, int layer) {
    L c;
    for (int s = 0; s < SEGMENTS; s++) {
        Kind k = kind_of(s, layer);
        if (k == FORWARD) c += select_sum(w.seg[s][0].data(), RC[round_of(s, layer)]);
        if (k == BACK_B) pull_linear_inverse(w.seg[s]);
    }
    return c;
}
// The first slot lane of each segment. A slot lane holds the 64 products of one slot of one row.
inline int first_slot_lane(int segment) { return segment / 2 * 25 + segment % 2 * 15; }

// With weights u on the gates' outputs, the claim is sum_slots a b + linear. This gives a (64 per slot lane),
// the lanes of bits b, and the linear part, for one call.
inline L split_claim(const CallWeights &u, const Lanes *in, int layer, L *a, u64 *b, bool with_linear = true) {
    V lin = _mm512_setzero_si512();
    WLane t;
    memset((void *)a, 0, 16 * 64 * SLOT_LANES);
    for (int s = 0; s < SEGMENTS; s++) {
        const Gate &g = gate(kind_of(s, layer));
        int ns = g.slot.size();
        for (int y = 0; y < 5; y++) {
            int base = first_slot_lane(s) + ns * y;
            for (int j = 0; j < ns; j++) b[base + j] = in[s][lane(y, g.slot[j])];
            for (int p = 0; p < g.nin; p++) {
                if (!g.linear[p] || !with_linear) continue;
                sum_outs(u.seg[s], y, g.linear[p], t);
                u64 bits = in[s][lane(y, p)];
                for (int z = 0; z < 64; z += 4) lin = vxor(lin, keep(bits >> z & 15, load(&t[z])));
            }
            for (auto &term : g.terms) {
                sum_outs(u.seg[s], y, term.outs, t);
                u64 bits = in[s][lane(y, term.q)];
                L *o = a + 64 * (base + term.slot);
                for (int z = 0; z < 64; z += 4) store(o + z, vxor(load(o + z), keep(bits >> z & 15, load(&t[z]))));
            }
        }
    }
    return lane_sum(lin);
}
// After a stage: the linear part is scaled by 'rest', each a has the factor ta and each b the factor tb.
// 'ua' holds the weights inside a (u itself, or its image under the descent). Writes the weights on the
// layer below into out, and returns the weighted constant.
inline L pull_gates(const CallWeights &u, const CallWeights &ua, int layer, L rest, const L *ta, const L *tb,
                    CallWeights &out) {
    L c;
    V r = spread(rest);
    auto sum = [](const Weights &w, int y, u32 outs, int z) {
        V t = load(&w[lane(y, __builtin_ctz(outs))][z]);
        for (outs &= outs - 1; outs; outs &= outs - 1) t = vxor(t, load(&w[lane(y, __builtin_ctz(outs))][z]));
        return t;
    };
    for (int s = 0; s < SEGMENTS; s++) {
        Kind k = kind_of(s, layer);
        const Gate &g = gate(k);
        int ns = g.slot.size();
        for (int y = 0; y < 5; y++) {
            int base = first_slot_lane(s) + ns * y;
            for (int p = 0; p < g.nin; p++) {
                const Gate::Term *mine[2];
                int count = 0, own = -1;
                for (auto &term : g.terms)
                    if (term.q == p) mine[count++] = &term;
                for (int j = 0; j < ns; j++)
                    if (g.slot[j] == p) own = j;
                for (int z = 0; z < 64; z += 8) {
                    Acc x, w;
                    if (g.linear[p])
                        x.add(sum(u.seg[s], y, g.linear[p], z), r), w.add(sum(u.seg[s], y, g.linear[p], z + 4), r);
                    for (int i = 0; i < count; i++) {
                        const L *f = ta + 64 * (base + mine[i]->slot) + z;
                        x.add(sum(ua.seg[s], y, mine[i]->outs, z), load(f));
                        w.add(sum(ua.seg[s], y, mine[i]->outs, z + 4), load(f + 4));
                    }
                    V a = x.lanes(), b = w.lanes();
                    if (own >= 0)
                        a = vxor(a, load(tb + 64 * (base + own) + z)),
                        b = vxor(b, load(tb + 64 * (base + own) + z + 4));
                    store(&out.seg[s][lane(y, p)][z], a);
                    store(&out.seg[s][lane(y, p)][z + 4], b);
                }
            }
        }
        if (k == FORWARD) pull_linear(out.seg[s]);
        if (k == BACK_A) c += select_sum(out.seg[s][0].data(), RC[round_of(s, layer)]);
    }
    return c;
}
} // namespace lp
