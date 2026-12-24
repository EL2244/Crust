// recursion.cpp: checks (I1) to (I5) and (H3) on the index of the two-child format.
// usage: recursion index.bin
#include <string>
#include "index.h"

static const Prog &V = PT;  // the verifier of a mergeable proof, as a list of operations
static const u32 ONE = ~1u; // stands for a word that is known to be 1

struct Report {
    bool quiet;
    int faults = 0;
    std::string first;
    void line(const char *name, int bad, const std::string &what) {
        if (bad && !faults) first = name;
        faults += bad;
        if (!quiet) printf("%-10s faults %d; %s\n", name, bad, what.c_str());
    }
};
static std::string N(size_t n) { return std::to_string(n); }
static std::set<Equation> as_set(const std::map<u32, Equation> &m) {
    std::set<Equation> s;
    for (auto &e : m) s.insert(e.second);
    return s;
}
static Equation substitute(const Equation &e, const std::set<u32> &ones) {
    Equation r;
    for (auto &t : e)
        add_term(r, ones.count(t.first.first) ? ONE : t.first.first, ones.count(t.first.second) ? ONE : t.first.second,
                 t.second);
    return r;
}
// The equation that a defining or checking operation states, with its variables renamed.
template <class F> static Equation equation_of(const Prog &p, const Op &o, F name) {
    Equation e;
    for (u32 i = o.e0; i < o.e1; i++) add_term(e, name(p.en[i].a), name(p.en[i].b), p.en[i].k);
    if (o.t == DEF) add_term(e, name(o.v), name(0), 1);
    return e;
}

// ---------- the verifier alone: do its equations force the values that it computes by other means?

// Rank over F_2 of a list of words.
static int rank2(vector<K> a) {
    int r = 0;
    for (size_t i = 0; i < a.size(); i++) {
        if (!a[i]) continue;
        K low = a[i] & -a[i];
        for (size_t j = i + 1; j < a.size(); j++)
            if (a[j] & low) a[j] ^= a[i];
        r++;
    }
    return r;
}
// Grinding by g bits asks for a_1..a_g with y = a_1^2 + c_1 a_1, a_1 = a_2^2 + c_2 a_2, and so on. The y that have such
// roots form a subspace. It should have dimension 128 - g and hold the basis words EPS[k] with k >= g, and on these the
// roots that the verifier picks should pass. All the maps are additive, so a basis is enough.
static int grinding_faults(int g) {
    vector<K> image;
    for (int k = 0; k < 128; k++) {
        K a = (K)1 << k;
        for (int i = g - 1; i >= 0; i--) a = sqr(a) ^ mul(GRC[i], a);
        image.push_back(a);
    }
    int bad = (rank2(image) != 128 - g) + (rank2(VK(EPS + g, EPS + 128)) != 128 - g);
    for (int k = g; k < 128; k++) {
        K y = EPS[k];
        for (int i = 0; i < g; i++) {
            K a = mul(GRC[i], asroot(mul(y, GI[i])));
            bad += (sqr(a) ^ mul(GRC[i], a)) != y;
            y = a;
        }
    }
    return bad;
}

static void check_verifier(const Prog &V, Report &R) {
    auto name = [](u32 v) { return v ? v : ONE; };
    std::set<Equation> eq;
    vector<int> readers(V.nv, 0);
    vector<u8> known(V.nv, 0), bit(V.nv, 0);
    known[0] = known[1] = known[2] = 1;
    for (auto &o : V.ops)
        if (o.t == DEF || o.t == CHK) eq.insert(equation_of(V, o, name));
    auto has = [&](std::initializer_list<std::tuple<u32, u32, K>> t) {
        Equation e;
        for (auto &[a, b, k] : t) add_term(e, a, b, k);
        return eq.count(e) > 0;
    };
    int order = 0, bits = 0, digits = 0, places = 0, roots = 0, nbits = 0, ndigits = 0, nplaces = 0, nroots = 0;
    std::set<vector<u32>> one_hot; // lists of five words of which exactly one is 1 and the others 0
    vector<u32> root_vars;
    auto read = [&](u32 v) {
        order += !known[v];
        readers[v]++;
    };
    auto define = [&](u32 v, int n) {
        for (int i = 0; i < n; i++) order += known[v + i]++;
    };
    for (size_t n = 0; n < V.ops.size(); n++) {
        const Op &o = V.ops[n];
        order += V.unit[o.sec] != 0; // its switch is the word 1, so it always runs
        switch (o.t) {
        case IN: define(o.v, 1); break;
        case DEF:
        case CHK: {
            std::set<u32> r;
            for (u32 i = o.e0; i < o.e1; i++) r.insert(V.en[i].a), r.insert(V.en[i].b);
            for (u32 v : r) read(v);
            if (o.t == DEF) define(o.v, 1);
        } break;
        case CALL: { // the type reads the digits of a position
            const Call &a = V.calls[o.x];
            for (u32 v : a.x) read(v);
            if (a.ds >= 0) {
                const Dset &d = V.dset[a.ds];
                if (d.top != NO) read(d.top);
                for (int l = a.l0; l < d.nl; l++)
                    for (int x = 1; x < 5; x++) read(d.o[l][x]);
            }
            define(o.v, a.J);
        } break;
        case BITS: { // 128 bits whose sum along the basis is the word
            read(o.x), define(o.v, 128), nbits++;
            Equation sum;
            add_term(sum, o.x, ONE, 1);
            for (u32 i = 0; i < 128; i++) {
                bits += !(bit[o.v + i] = has({{o.v + i, o.v + i, 1}, {o.v + i, ONE, 1}}));
                add_term(sum, o.v + i, ONE, BAS[i]);
            }
            bits += !eq.count(sum);
        } break;
        case OH: { // base-5 digits, in unary, of a number given by bits
            int nb = o.e0, nd = o.e1;
            const u32 *b = &V.aux[o.x];
            for (int i = 0; i < nb; i++) read(b[i]), digits += !bit[b[i]];
            define(o.v, 4 * nd), ndigits++;
            for (int l = 0; l < nd; l++) {
                u32 a = o.v + 4 * l;
                for (u32 d = 0; d < 4; d++) { // a_d (1 + a_1 + ... + a_d) = 0
                    Equation e;
                    add_term(e, a + d, ONE, 1);
                    for (u32 i = 0; i <= d; i++) add_term(e, a + d, a + i, 1);
                    digits += !eq.count(e);
                }
            }
            // The operations up to the next check on exponents, run on every value of the bits and every string of
            // digits.
            size_t end = n + 1;
            while (end + 1 < V.ops.size() && !(V.ops[end].t == CHK && V.ops[end].fam == F_EXP)) end++;
            std::set<u32> local(b, b + nb);
            local.insert(0);
            for (int i = 0; i < 4 * nd; i++) local.insert(o.v + i);
            for (size_t k = n + 1; k <= end; k++) {
                const Op &q = V.ops[k];
                digits += q.t != DEF && q.t != CHK;
                for (u32 i = q.e0; i < q.e1; i++) digits += !local.count(V.en[i].a) + !local.count(V.en[i].b);
                if (q.t == DEF) local.insert(q.v);
                for (int l = 0; l < nd; l++) {
                    u32 a = o.v + 4 * l;
                    if (q.t == DEF && has({{q.v, ONE, 1},
                                           {ONE, ONE, 1},
                                           {a, ONE, 1},
                                           {a + 1, ONE, 1},
                                           {a + 2, ONE, 1},
                                           {a + 3, ONE, 1}}))
                        one_hot.insert({q.v, a, a + 1, a + 2, a + 3});
                }
            }
            if (digits) break;
            static VK v;
            v.assign(V.nv, 0);
            v[0] = 1;
            for (int x = 0; x < 1 << nb; x++)
                for (int y = 0; y < P5[nd]; y++) {
                    for (int i = 0; i < nb; i++) v[b[i]] = x >> i & 1;
                    for (int l = 0, t = y; l < nd; l++, t /= 5)
                        for (int d = 1; d < 5; d++) v[o.v + 4 * l + d - 1] = t % 5 == d;
                    bool pass = true;
                    for (size_t k = n + 1; k <= end; k++) {
                        K s = V.ev(V.ops[k], v.data());
                        if (V.ops[k].t == DEF)
                            v[V.ops[k].v] = s;
                        else
                            pass &= !s;
                    }
                    digits += pass != (x == y);
                }
        } break;
        case PLACE: { // a digest among four siblings
            const u32 *a = &V.aux[o.x];
            for (int i = 0; i < 7; i++) read(a[i]);
            define(o.v, 10), nplaces++;
            places += !one_hot.count(vector<u32>(a + 2, a + 7));
            for (u32 k = 0; k < 2; k++) {
                Equation e;
                add_term(e, a[k], ONE, 1);
                for (u32 i = 0; i < 5; i++) add_term(e, o.v + 2 * i + k, a[2 + i], 1);
                places += !eq.count(e);
            }
        } break;
        case QS:
            read(o.x), define(o.v, 1), nroots++;
            roots += !has({{o.v, o.v, 1}, {o.v, ONE, GRC[o.e0]}, {o.x, ONE, 1}});
            // a chain starts at the last word of an answer, and each root is read by its equation and the next link
            // alone
            root_vars.push_back(n);
            break;
        case ASKF:
            for (u32 v : V.pl[0]) read(v);
            for (u32 v : V.Zt[0]) read(v);
            for (u32 v : V.Y[0]) read(v);
            order += o.x != 0;
            break;
        case ASKP:
            for (int i = 0; i < P.NT; i++) read(V.T[0][i]), read(V.T[1][i]);
            read(V.val[0]), define(o.v, 1);
            order += o.v != V.val[1] || o.x != 1;
            break;
        default: order++;
        }
    }
    for (u32 v : TOPX) read(v);
    std::set<int> lengths;
    for (size_t i = 0; i < root_vars.size(); i++) {
        const Op &o = V.ops[root_vars[i]];
        bool last = i + 1 == root_vars.size() || V.ops[root_vars[i + 1]].e0 == 0;
        if (last)
            lengths.insert(o.e0 + 1);
        else
            roots += V.ops[root_vars[i + 1]].x != o.v || V.ops[root_vars[i + 1]].e0 != o.e0 + 1;
        roots += readers[o.v] != (last ? 1 : 3);
        if (o.e0 == 0) {
            bool ok = false;
            for (auto &c : V.calls) ok |= c.J == 8 && c.y[7] == o.x;
            roots += !ok;
        }
    }
    std::string gs;
    for (int g : lengths) roots += grinding_faults(g), gs += " " + N(g);
    R.line("order", order,
           N(V.ops.size()) + " operations on " + N(V.nv) + " words, each defined once and before it is read");
    R.line("bits", bits + (rank2(VK(BAS, BAS + 128)) != 128), N(nbits) + " words split into bits");
    R.line("digits", digits, N(ndigits) + " addresses written in base 5");
    R.line("paths", places, N(nplaces) + " digests placed among their siblings");
    R.line("grinding", roots, N(nroots) + " roots, in chains of lengths" + gs);
}

// ---------- the index

static void check_index(const Index &I, Report &R) {
    const u32 one = I.pub[0];
    auto zero = I.equations(0);
    auto zero_set = as_set(zero);
    auto has0 = [&](const Equation &e) { return zero_set.count(e) > 0; };

    { // (I1)
        int bad = 0;
        std::set<u32> taken = {0, 1 << 15};
        for (auto &e : I.entries) {
            if (!e.cls) {
                bad += e.row >> 16 != 0;
                continue;
            }
            int c = (e.cls - 1) / 4, k = (e.cls - 1) % 4 + 1;
            bad += e.cls > 8 || e.row >> (k == 3 ? 15 : 14) != 0;
            taken.insert(e.row + (c << 15));
        }
        for (auto &e : zero) bad += taken.count(e.first);
        for (auto &e : I.entries) bad += e.grid >> 15 != 0 || e.pos >> 4 >= 7168 || (e.pos & 15) >= 10;
        R.line("(I1)", bad, N(I.entries.size()) + " entries, " + N(zero.size()) + " equations of class 0");
    }
    { // (I2)
        int bad = 0;
        for (int c = 0; c < 2; c++) {
            Equation pi;
            add_term(pi, I.pi[c], one, 1);
            for (int k = 1; k <= 4; k++) {
                Equation e;
                add_term(e, I.flag(c, k), one, 1);
                for (int j = 1; j <= k; j++) add_term(e, I.flag(c, k), I.flag(c, j), 1);
                bad += !has0(e);
                add_term(pi, I.flag(c, k), I.mask[c][k - 1], 1);
            }
            bad += !has0(pi);
        }
        R.line("(I2)", bad, "8 flags and 2 sums of masks");
    }
    // (I3). An equation a (phi + a + s) = 0, where s is a sum of words that is known to be 0 or phi, makes a and a + s
    // such values too. Here phi is the flag of a child. side[a] records whose flag it is.
    std::map<u32, int> side;
    for (int c = 0; c < 2; c++) {
        u32 phi = I.flag(c, 1);
        std::set<std::set<u32>> sums = {{}};
        for (int pass = 0; pass < 4; pass++)
            for (auto &[n, e] : zero)
                for (auto &[m, k] : e) {
                    u32 a = m.first;
                    if (m.second != a || a == phi || side.count(a)) continue;
                    std::set<u32> others;
                    bool shape = true;
                    for (auto &[t, l] : e) {
                        shape &= l == 1 && (t.first == a || t.second == a);
                        if (t.first != t.second) others.insert(t.first ^ t.second ^ a);
                    }
                    if (!shape || !others.erase(phi) || !sums.count(others)) continue;
                    side[a] = c;
                    others.insert(a);
                    sums.insert(others);
                }
    }
    auto flag_of = [&](u32 q) {
        for (int i = 0; i < 8; i++)
            if (q == I.flag(i / 4, i % 4 + 1)) return i;
        return -1;
    };
    {
        int bad = 0, n = 0;
        for (auto &g : I.gates)
            for (auto &[b, q] : g.type) n++, bad += b > 31 || !(q == one || flag_of(q) >= 0 || side.count(q));
        R.line("(I3)", bad, N(n) + " terms in type forms, " + N(side.size()) + " words that are 0 or a child's flag");
    }
    // App is the set of types with bit 31 clear. That bit of a gate must be 0, or the flag of a child.
    vector<int> child_of(I.gates.size(), -1);
    {
        int bad = 0, n[2] = {}, seed = 0;
        for (size_t g = 0; g < I.gates.size(); g++) {
            u32 constant[9] = {}; // the type when the flag i is set, or none
            for (auto &[b, q] : I.gates[g].type) {
                if (b > 31) continue; // counted in (I3)
                int f = flag_of(q);
                if (b == 31) {
                    if (f % 4 || child_of[g] >= 0)
                        bad++;
                    else
                        n[child_of[g] = f / 4]++;
                }
                if (f >= 0)
                    constant[f] ^= 1u << b;
                else if (q == one)
                    constant[8] ^= 1u << b;
            }
            std::set<int> sides;
            for (auto &[b, q] : I.gates[g].type) {
                if (flag_of(q) >= 0) sides.insert(flag_of(q) / 4);
                if (side.count(q)) sides.insert(side[q]), bad += side[q] != child_of[g];
            }
            bad += sides.size() > 1;
            for (int i = 0; i < 9; i++) seed += (i < 8 ? constant[i] ^ constant[8] : constant[8]) == TA_SEED + 1;
        }
        bad += n[0] != (int)V.calls.size() || n[1] != (int)V.calls.size(); // "calls" below matches them one to one
        R.line("App", bad + seed,
               N(n[0]) + " and " + N(n[1]) +
                   " gates leave App when their side holds a child, and no other gate does; "
                   "none has the type of the seeded randomness");
    }
    // (I4), (I5). The words u_A, u_B and z are named by the node's program.
    {
        u32 uB = TB.pos[PN.ub], uA = NO, z = NO;
        for (auto &o : PN.ops)
            if (o.t == CHK && o.fam == F_MASK) z = TB.pos[PN.en[o.e0].a], uA = TB.pos[PN.en[o.e0 + 1].a];
        std::map<u32, char> own; // Z, T: masking points; m, p: masks and their sums; A, B, z
        int bad = 0;
        auto claim = [&](u32 q, char c) { bad += !own.insert({q, c}).second; };
        for (int u = 0; u < 128; u++)
            for (int j = 0; j < 10; j++) claim(I.slice(2, u, j), 'Z');
        for (u32 q : I.ztype[2]) claim(q, 'Z');
        for (u32 q : I.T[4]) claim(q, 'T');
        for (int c = 0; c < 2; c++) {
            for (u32 q : I.mask[c]) claim(q, 'm');
            claim(I.pi[c], 'p');
        }
        claim(uA, 'A'), claim(uB, 'B'), claim(z, 'z');
        auto apart = [&](u32 q) { bad += own.count(q); };
        for (size_t g = 0; g < I.gates.size(); g++) {
            for (int j = 0; j < 10; j++) apart(I.block(g, j));
            for (int j = 0; j < I.outputs(g); j++) apart(I.gates[g].out[j]);
            for (auto &t : I.gates[g].type) apart(t.second);
        }
        for (int c = 0; c < 2; c++) {
            for (int u = 0; u < 128; u++)
                for (int j = 0; j < 10; j++) apart(I.slice(c, u, j));
            for (u32 q : I.ztype[c]) apart(q);
            for (u32 q : I.v[c]) apart(q);
            for (int k = 1; k <= 4; k++) apart(I.flag(c, k));
        }
        for (int n = 0; n < 4; n++) {
            for (u32 q : I.T[n]) apart(q);
            apart(I.p[n]);
        }
        for (u32 q : I.pub) apart(q);
        std::set<std::pair<u32, u32>> reading; // the equations that read one of these words
        for (auto &e : I.entries)
            if (own.count(e.pos) || own.count(I.grid[e.grid])) reading.insert({e.cls, e.row});
        Equation zu;
        add_term(zu, z, z, 1), add_term(zu, z, uA, 1);
        bad += !has0(zu) + (reading.size() != 3); // the two sums of (I2), and z (z + u_A) = 0
        for (auto &r : reading) bad += r.first != 0;
        R.line("(I4)", bad,
               N(own.size()) + " words with positions of their own, read by " + N(reading.size()) + " equations");
        bad = 0;
        int nB = 0, nA = 0;
        for (u32 q : I.grid)
            if (own.count(q)) nB += q == uB, bad += own[q] != 'B' && own[q] != 'z' && own[q] != 'p';
        for (auto &e : I.entries)
            if (own.count(e.pos)) {
                char c = own[e.pos];
                if (c == 'A')
                    nA++, bad += e.cls || !e.coef;
                else if (c == 'm' || c == 'p' || c == 'z')
                    bad += e.cls != 0;
                else
                    bad++;
            }
        R.line("(I5)", bad + (nB != 1) + (nA != 1), "u_B is " + N(nB) + " grid point, u_A is in " + N(nA) + " entry");
    }
    // (H3). Each word of the verifier is given a position on side c. Any such map will do; this one is the prover's.
    for (int c = 0; c < 2; c++) {
        const u32 unit = TB.pos[PN.unit[1 + 5 * c]], phi = I.flag(c, 1);
        auto place = [&](u32 v) { return !v ? ONE : TB.pos[v < 3 ? PN.unit[1 + 5 * c] + v : PN.cv[c] + v - 11]; };
        int bad = 0;
        for (u32 i = 0; i < 3; i++) { // the side's copies of 1 and idx
            Equation e;
            add_term(e, i ? place(i) : unit, one, 1), add_term(e, I.pub[i], one, 1);
            bad += !has0(e);
        }
        std::set<u32> ones = {one, unit, phi};
        std::set<Equation> child, always;
        for (auto &[n, e] : I.equations(I.cls(c, 1))) child.insert(substitute(e, ones));
        for (auto &[n, e] : zero) always.insert(substitute(e, ones));
        size_t in_child = 0, in_zero = 0;
        std::set<Equation> used;
        for (auto &o : V.ops)
            if (o.t == DEF || o.t == CHK) {
                Equation e = equation_of(V, o, place);
                if (child.count(e))
                    in_child++, used.insert(e);
                else if (always.count(e))
                    in_zero++;
                else
                    bad++;
            }
        // What is left copies the child's eight message words to eight other words, where the predicate reads them.
        std::set<u32> words, message, from, to;
        for (u32 v = 11; v < V.nv; v++) words.insert(place(v));
        for (u32 v : TOPX) message.insert(place(v));
        for (auto &e : child)
            if (!used.count(e)) {
                int sources = 0;
                for (auto &[m, k] : e) {
                    bad += k != 1 || m.second != ONE;
                    if (message.count(m.first))
                        from.insert(m.first), sources++;
                    else if (!words.count(m.first))
                        to.insert(m.first);
                }
                bad += e.size() != 2 || sources != 1;
            }
        bad += child.size() - used.size() != 8 || from.size() != 8 || to.size() != 8;
        std::string s = c ? "side 1" : "side 0";
        R.line("equations", bad,
               s + ": " + N(in_child) + " of the verifier's are in the child's class and " + N(in_zero) +
                   " in class 0; " + N(child.size() - used.size()) + " more copy the message");

        bad = 0;
        std::set<int> cells;
        int rounds = 0;
        for (size_t i = 0; i < V.calls.size(); i++) {
            const Call &a = V.calls[i];
            int g = PN.calls[PN.c0[c] + i].cell;
            bad += !cells.insert(g).second || child_of[g] != c || I.outputs(g) < a.J;
            for (int j = 0; j < 10; j++) bad += place(a.x[j]) != I.block(g, j);
            for (int j = 0; j < a.J; j++) bad += place(a.y[j]) != I.gates[g].out[j];
            rounds += a.J == 8;
            std::map<std::pair<u32, u32>, int> want, got; // the type as a linear form, once the other flags are 0
            for (u32 b = 0; b < 32; b++)
                if (a.tag >> b & 1) want[{b, ONE}] ^= 1;
            if (a.ds >= 0) {
                const Dset &d = V.dset[a.ds];
                if (d.top != NO) want[{18, place(d.top)}] ^= 1;
                for (int l = a.l0; l < d.nl; l++)
                    for (int x = 1; x < 5; x++)
                        for (u32 b = 0; b < 3; b++)
                            if (x >> b & 1) want[{3 * l + b, place(d.o[l][x])}] ^= 1;
            }
            for (auto &[b, q] : I.gates[g].type)
                if (ones.count(q) || flag_of(q) < 0) got[{b, ones.count(q) ? ONE : q}] ^= 1;
            bad += want != got;
        }
        R.line("calls", bad,
               s + ": " + N(cells.size()) + " calls are gates, " + N(rounds) + " of them with all 8 output words");

        bad = 0;
        for (int i = 0; i < 1280; i++) bad += place(V.pl[0][i]) != I.slice(c, i / 10, i % 10);
        for (int i = 0; i < 32; i++) bad += place(V.Zt[0][i]) != I.ztype[c][i];
        for (int i = 0; i < 8; i++) bad += place(V.Y[0][i]) != I.v[c][i];
        for (int n = 0; n < 2; n++) {
            for (int i = 0; i < 56; i++) bad += place(V.T[n][i]) != I.T[2 * c + n][i];
            bad += place(V.val[n]) != I.p[2 * c + n];
        }
        std::set<u32> reserved(I.v[c], I.v[c] + 8),
            outputs; // the prover fills these in itself when the side holds no child
        for (int n = 2 * c; n < 2 * c + 2; n++) reserved.insert(I.T[n], I.T[n] + 56), reserved.insert(I.p[n]);
        int holders = 0; // gates whose blocks hold such words, and whose outputs therefore follow them
        for (size_t g = 0; g < I.gates.size(); g++) {
            bool holds = false;
            for (int j = 0; j < 10; j++) holds |= reserved.count(I.block(g, j));
            if (holds) holders++, outputs.insert(I.gates[g].out, I.gates[g].out + I.outputs(g));
        }
        for (size_t g = 0; g < I.gates.size(); g++) {
            for (int j = 0; j < 10; j++) bad += outputs.count(I.block(g, j));
            for (auto &t : I.gates[g].type) bad += reserved.count(t.second) + outputs.count(t.second);
        }
        reserved.insert(outputs.begin(), outputs.end());
        for (int k = 0; k < 2; k++) { // no accumulator holds T, p or those outputs
            auto held = [&](u32 q) { bad += reserved.count(q) && !std::count(I.v[c], I.v[c] + 8, q); };
            for (int i = 0; i < 1280; i++) held(I.slice(k, i / 10, i % 10));
            for (u32 q : I.ztype[k]) held(q);
            for (u32 q : I.v[k]) held(q);
        }
        for (u32 q : I.v[c]) {
            bad += outputs.count(q);
            for (int n = 2 * c; n < 2 * c + 2; n++) bad += std::count(I.T[n], I.T[n] + 56, q) + (q == I.p[n]);
        }
        for (auto &e : I.entries)
            bad += e.cls != I.cls(c, 1) && (reserved.count(e.pos) || reserved.count(I.grid[e.grid]));
        R.line(
            "claims", bad,
            s +
                ": (Z, v) is the accumulator and both values of the wiring map are rows; only the child's class reads v, T, p "
                "and the outputs of the " +
                N(holders) + " gates that hold them, and no accumulator holds T, p or those outputs");

        // The verifier's words are read outside the side's own classes only by the equations that make them bits.
        bad = 0;
        for (auto &e : I.entries) {
            if (e.cls && (int)(e.cls - 1) / 4 == c) continue;
            for (u32 q : {e.pos, I.grid[e.grid]}) bad += words.count(q) && (e.cls || !side.count(q));
        }
        R.line("apart", bad + (words.size() != V.nv - 11),
               s + ": " + N(words.size()) + " distinct positions, which the rest of the circuit does not read");
    }
}

int main(int argc, char **argv) {
    if (argc != 2) DIE("usage: recursion index.bin");
    P.nl = 11;
    setup(1, 0);
    Index I;
    I.read(argv[1]);
    Report R{false};
    check_verifier(V, R);
    check_index(I, R);
    printf("faults in all: %d\n", R.faults);

    puts("controls: one planted fault each, with the first check that reports it");
    int missed = 0;
    auto verdict = [&](const char *name, const Report &Q) {
        missed += !Q.faults;
        printf(" %-52s %s\n", name, Q.faults ? Q.first.c_str() : "NOT FOUND");
    };
    auto in_list = [&](const char *name, std::function<void(Prog &)> spoil) {
        Prog W = V;
        spoil(W);
        Report Q{true};
        check_verifier(W, Q);
        verdict(name, Q);
    };
    auto nth = [](Prog &W, int t, int fam, int n) { // an operation by its kind and, if fam >= 0, its family
        for (auto o = W.ops.begin();; o++)
            if (o->t == t && (fam < 0 || o->fam == fam) && !n--) return o;
    };
    auto without = [&](int fam, int n) { return [=](Prog &W) { W.ops.erase(nth(W, CHK, fam, n)); }; };
    in_list("a word is read before it is defined", [&](Prog &W) {
        auto o = nth(W, IN, -1, 0);
        std::rotate(o, o + 1, W.ops.end());
    });
    in_list("a call's type reads a word that is defined later", [&](Prog &W) { W.dset[3].o[2][4] = W.nv - 1; });
    in_list("a bit is not forced to be 0 or 1", without(F_BOOL, 200));
    in_list("the bits need not sum to the word", without(F_REC, 2));
    in_list("a digit is not forced to be in unary", without(F_OH, 50));
    in_list("digits are not compared with the bits", without(F_EXP, 7));
    in_list("the comparison has another constant", [&](Prog &W) {
        auto o = nth(W, CHK, F_EXP, 7) - 1;
        W.en[o->e1 - 1].k ^= 2;
    });
    in_list("a digest is not placed among its siblings", without(F_MUX, 301));
    in_list("a root is not tested", without(F_GR, 40));
    in_list("a root is read by another equation",
            [&](Prog &W) { W.en[nth(W, CHK, F_FIN, 0)->e0].a = nth(W, QS, -1, 5)->v; });
    auto control = [&](const char *name, std::function<void(Index &)> spoil) {
        Index J = I;
        spoil(J);
        Report Q{true};
        check_index(J, Q);
        verdict(name, Q);
    };
    auto drop = [](Index &J, u32 cls, u32 row) {
        J.entries.erase(
            std::remove_if(J.entries.begin(), J.entries.end(), [&](auto &e) { return e.cls == cls && e.row == row; }),
            J.entries.end());
    };
    auto row_with = [&](u32 cls, u32 q) {
        for (auto &e : I.entries)
            if (e.cls == cls && e.pos == q) return e.row;
        return NO;
    };
    int g0 = PN.calls[PN.c0[0] + 700].cell, coin = 0;
    for (size_t i = 0; i < V.calls.size(); i++)
        if (V.calls[i].J == 8) coin = PN.calls[PN.c0[1] + i].cell;
    control("an equation of a child is missing", [&](Index &J) { drop(J, 1, 5000); });
    control("the last equation of a child is missing",
            [&](Index &J) { drop(J, 5, I.equations(5).rbegin()->first - 8); });
    control("a coefficient differs", [&](Index &J) {
        for (auto &e : J.entries)
            if (e.cls == 5 && e.row == 9000) {
                e.coef ^= 2;
                break;
            }
    });
    control("an equation of class 0 has a child's number", [&](Index &J) {
        for (auto &e : J.entries)
            if (!e.cls) {
                e.row = 17;
                break;
            }
    });
    control("a flag is not forced to be a bit", [&](Index &J) { drop(J, 0, row_with(0, I.flag(1, 3))); });
    control("a digit is not forced to be a bit", [&](Index &J) { drop(J, 0, row_with(0, TB.dset[3].o[2][4])); });
    control("the copy of idx is free", [&](Index &J) { drop(J, 0, row_with(0, TB.pos[PN.unit[6] + 1])); });
    control("a gate has another type", [&](Index &J) {
        J.gates[g0].type.push_back({20, I.flag(0, 1)});
        J.gates[g0].type.push_back({21, I.flag(0, 1)});
    });
    control("a signature's gate leaves App", [&](Index &J) { J.gates[g0].type.push_back({31, I.flag(0, 3)}); });
    control("a challenge word is not an output", [&](Index &J) { J.gates[coin].out[2] = J.gates[coin].out[3]; });
    control("the accumulator's value lies elsewhere", [&](Index &J) { J.v[1][5] = J.v[0][5]; });
    control("a claim on the wiring map lies elsewhere", [&](Index &J) { std::swap(J.p[1], J.p[3]); });
    control("a payment's equation reads a child's point T",
            [&](Index &J) { J.entries.push_back({2, 3, I.entries[0].grid, I.T[0][7], 1}); });
    control("an equation reads the masking point",
            [&](Index &J) { J.entries.push_back({2, 3, I.entries[0].grid, I.T[4][7], 1}); });
    control("a mask is a grid word", [&](Index &J) {
        for (auto &q : J.grid)
            if (q == NO) {
                q = I.mask[0][2];
                break;
            }
    });
    control("the other side reads a word of the child",
            [&](Index &J) { J.entries.push_back({6, 3, I.entries[0].grid, I.gates[g0].out[0], 1}); });
    control("two words of the message are equated, not copied", [&](Index &J) {
        u32 a = TB.pos[PN.cv[0] + TOPX[0] - 11], b = TB.pos[PN.cv[0] + TOPX[1] - 11];
        auto copy = [&](u32 q) {
            u32 r = 0;
            for (auto &e : J.entries)
                if (e.cls == 1 && e.pos == q) r = std::max(r, e.row);
            return r;
        };
        u32 ra = copy(a), rb = copy(b);
        Index::Entry *x = 0, *y = 0;
        for (auto &e : J.entries)
            if (e.cls == 1) {
                if (e.row == ra && e.pos != a) x = &e;
                if (e.row == rb && e.pos == b) y = &e;
            }
        std::swap(x->pos, y->pos);
    });
    return R.faults || missed;
}
