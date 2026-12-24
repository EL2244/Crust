// Circuits on bytes whose only nonlinear parts are inversions in GF(2^8) and a few products.
// A node is a byte that is affine in the committed bits. AES and Groestl's permutations are built from nodes.
#pragma once
#include <array>
#include "../lib/field.h"

namespace lp::aes {
using Nodes = vector<int>;

struct Byte { // GF(2^8) with AES's modulus, and its image in L
    u8 inv[256] = {}, aff[256];
    L image[256], left[256], right[256]; // x, x^2 + beta x^128 and beta x^128, inside L
    L bit_image[8], bit_left[8], bit_right[8];
    static u8 xtime(u8 a) { return a << 1 ^ (a >> 7) * 0x1b; }
    Byte() {
        u8 p = 1, ex[255];
        for (int i = 0; i < 255; i++) ex[i] = p, p ^= xtime(p);
        for (int i = 0; i < 255; i++) inv[ex[i]] = ex[(255 - i) % 255];
        for (int a = 0; a < 256; a++) {
            int t = a | a << 8;
            aff[a] = a ^ t >> 4 ^ t >> 5 ^ t >> 6 ^ t >> 7 ^ 0x63;
        }
        const Fields &f = fields();
        L g;
        for (int a = 2;; a++) {
            g = f.embed(a);
            if ((frobenius(g, 3) + frobenius(g, 2) + g * g * g + g + ONE).zero()) break;
        }
        L c = ONE;
        for (int k = 0; k < 8; k++, c *= g)
            bit_image[k] = c, bit_right[k] = f.power[1] * frobenius(c, 7), bit_left[k] = c * c + bit_right[k];
        for (int a = 1; a < 256; a++) {
            int k = __builtin_ctz(a), r = a & (a - 1);
            image[a] = image[r] + bit_image[k];
            left[a] = left[r] + bit_left[k];
            right[a] = right[r] + bit_right[k];
        }
    }
};
inline const Byte &bytes() {
    static const Byte *b = new Byte;
    return *b;
}

// A term is the masked byte of a node, shifted to its place in a 128-bit word. A form is a sum of terms.
struct Term {
    int node;
    u8 mask;
    int shift;
};
using Form = vector<Term>;
inline Form operator+(Form a, const Form &b) {
    a.insert(a.end(), b.begin(), b.end());
    return a;
}
inline Form word(const Nodes &n, int first = 0) {
    Form f;
    for (int i = 0; i < 16; i++) f.push_back({n[first + i], 0xff, 8 * i});
    return f;
}
inline Form bit(const Nodes &n, int i, int place = 0) { // bit i of a string, or 0 beyond its end
    if (i >= 8 * (int)n.size()) return {};
    return {{n[i / 8], u8(1 << i % 8), place - i % 8}};
}
inline Form at(Form f, int place) {
    for (Term &t : f) t.shift += place;
    return f;
}

struct Circuit {
    enum Op : u8 { ZERO, FREE, INV, PUBLIC, XOR, CONST, XTIME, AFFINE, BITS };
    struct Node {
        Op op;
        u8 c = 0;
        int in[4] = {};
        int index = 0;
    };
    struct Product {
        int slot, equation;
        Form a;
    };
    // Two unit vectors of 'side' bits at these bit offsets select a row of the table.
    struct Lookup {
        int e1, e2, equation, unit1, unit2;
    };
    vector<Node> nodes{{ZERO}};
    vector<std::array<vector<int>, 8>> gathers; // for BITS: the committed bits summed into each bit
    vector<Form> slot_b, linear;                // the factor b of each slot for glue, and C of each equation
    vector<Product> products;
    vector<Lookup> lookups;
    vector<int> boxes, place; // the INV nodes, and where each node's weights are kept
    int committed = 0, publics = 0, side = 0, width = 0, scratch = 0, bit_equation = -1, bit_place = 128;

    int add(Node n) {
        nodes.push_back(n);
        return nodes.size() - 1;
    }
    int sum(int a, int b, int c = 0, int d = 0) { return add({XOR, 0, {a, b, c, d}}); }
    int constant(int a, u8 c) { return c ? add({CONST, c, {a}}) : a; }
    int xtime(int a) { return add({XTIME, 0, {a}}); }
    int sbox(int a) { return add({AFFINE, 0, {add({INV, 0, {a}})}}); }
    Nodes free(int n) {
        Nodes o;
        while (n--) o.push_back(add({FREE, 0, {}, committed++}));
        return o;
    }
    Nodes known(int n) {
        Nodes o;
        while (n--) o.push_back(add({PUBLIC, 0, {}, publics++}));
        return o;
    }
    Nodes sum(const Nodes &a, const Nodes &b) {
        Nodes o;
        for (size_t i = 0; i < a.size(); i++) o.push_back(sum(a[i], b[i]));
        return o;
    }
    // The string whose bit i is the sum of the committed bits in lists[i].
    Nodes gather(const vector<vector<int>> &lists) {
        Nodes o;
        for (size_t i = 0; i < lists.size(); i += 8) {
            gathers.emplace_back();
            for (size_t k = 0; k < 8 && i + k < lists.size(); k++) gathers.back()[k] = lists[i + k];
            o.push_back(add({BITS, 0, {}, (int)gathers.size() - 1}));
        }
        return o;
    }
    int offset(const Nodes &n) const { return 8 * nodes[n[0]].index; }

    int slot(Form b) {
        slot_b.push_back(b);
        return slot_b.size() - 1;
    }
    int equation(Form c) {
        linear.push_back(c);
        return linear.size() - 1;
    }
    void equal(const Nodes &a, const Nodes &b) {
        for (size_t i = 0; i < a.size(); i += 16) equation(word(a, i) + word(b, i));
    }
    void times(int equation, int slot, Form a) { products.push_back({slot, equation, a}); }
    // One equation on bits, a * b + c = 0. Up to 128 of these share a word.
    void on_bits(int slot, const Form &a, const Form &c) {
        if (bit_place == 128) bit_equation = equation({}), bit_place = 0;
        linear[bit_equation] = linear[bit_equation] + at(c, bit_place);
        if (slot >= 0) times(bit_equation, slot, at(a, bit_place));
        bit_place++;
    }
    // x + y = z over the integers, on n bits. The carries are x + y + z.
    void adder(const Nodes &x, const Nodes &y, const Nodes &z, int n) {
        auto carry = [&](int i) { return i < n ? bit(x, i) + bit(y, i) + bit(z, i) : Form{}; };
        on_bits(-1, {}, carry(0));
        for (int i = 0; i < n; i++)
            on_bits(slot(bit(y, i) + bit(z, i)), bit(x, i) + bit(z, i), carry(i) + carry(i + 1));
    }
    // The selected row plus 'rest' is zero. Returns the committed bits that make each bit of the row's index.
    vector<vector<int>> lookup(const vector<Form> &rest) {
        Nodes e1 = free(side / 8), e2 = free(side / 8);
        int first = linear.size();
        for (const Form &f : rest) equation(f);
        int units = linear.size();
        for (int i = 0; i < 2 * ((side + 127) / 128); i++) equation({});
        lookups.push_back({offset(e1), offset(e2), first, units, units + (side + 127) / 128});
        vector<vector<int>> index;
        for (int e : {offset(e1), offset(e2)}) {
            vector<int> all;
            for (int i = 0; i < side; i++) all.push_back(e + i);
            on_bits(-1, {}, bit({constant(gather({all})[0], 1)}, 0));
            for (int t = 1; t < side; t *= 2) {
                index.emplace_back();
                for (int i = 0; i < side; i++)
                    if (i & t) index.back().push_back(e + i);
            }
        }
        return index;
    }

    Nodes expand_key(Nodes w) {
        int nk = w.size() / 4, total = 4 * (nk + 7);
        u8 rcon = 1;
        for (int i = nk; i < total; i++) {
            int t[4] = {w[4 * i - 4], w[4 * i - 3], w[4 * i - 2], w[4 * i - 1]};
            if (i % nk == 0) {
                int r[4] = {constant(sbox(t[1]), rcon), sbox(t[2]), sbox(t[3]), sbox(t[0])};
                std::copy(r, r + 4, t);
                rcon = Byte::xtime(rcon);
            } else if (nk == 8 && i % 8 == 4)
                for (int &x : t) x = sbox(x);
            for (int j = 0; j < 4; j++) w.push_back(sum(w[4 * (i - nk) + j], t[j]));
        }
        return w;
    }
    Nodes encrypt(const Nodes &keys, Nodes s) {
        int rounds = keys.size() / 16 - 1;
        for (int i = 0; i < 16; i++) s[i] = sum(s[i], keys[i]);
        for (int r = 1; r <= rounds; r++) {
            Nodes a(16);
            for (int i = 0; i < 16; i++) a[i] = sbox(s[(i + 4 * (i % 4)) % 16]);
            for (int c = 0; c < 16; c += 4) {
                int all = r < rounds ? sum(a[c], a[c + 1], a[c + 2], a[c + 3]) : 0;
                for (int i = 0; i < 4; i++)
                    s[c + i] = r < rounds
                                   ? sum(a[c + i], all, xtime(sum(a[c + i], a[c + (i + 1) % 4])), keys[16 * r + c + i])
                                   : sum(a[c + i], keys[16 * r + c + i]);
            }
        }
        return s;
    }
    Nodes groestl(Nodes s, bool q = false) { // the 512-bit permutation P, or Q; byte 8j + i is row i of column j
        static const int shift_q[8] = {1, 3, 5, 7, 0, 2, 4, 6};
        for (int r = 0; r < 10; r++) {
            Nodes a(64);
            for (int j = 0; j < 8; j++)
                for (int i = 0; i < 8; i++) {
                    int from = (j + (q ? shift_q[i] : i)) % 8;
                    u8 c = (q ? 0xff : 0) ^ (i == (q ? 7 : 0) ? from << 4 ^ r : 0);
                    a[8 * j + i] = sbox(constant(s[8 * from + i], c));
                }
            for (int j = 0; j < 8; j++)
                for (int i = 0; i < 8; i++) { // the row (2, 2, 3, 4, 5, 3, 5, 7), bit by bit
                    auto x = [&](int k) { return a[8 * j + (i + k) % 8]; };
                    int four = xtime(sum(x(3), x(4), x(6), x(7)));
                    int two = xtime(sum(sum(x(0), x(1), x(2), x(5)), x(7), four));
                    s[8 * j + i] = sum(sum(x(2), x(4), x(5), x(6)), x(7), two);
                }
        }
        return s;
    }
    Nodes omega(const Nodes &x) { // the last 256 bits of P(x) + x
        Nodes p = groestl(x), o;
        for (int i = 32; i < 64; i++) o.push_back(sum(p[i], x[i]));
        return o;
    }

    // Drops the nodes that no equation reads, numbers the S-boxes, and assigns room for weights.
    void finish(const Nodes &keep = {}) {
        vector<char> live(nodes.size());
        auto mark = [&](const Form &f) {
            for (const Term &t : f) live[t.node] = 2;
        };
        for (auto &f : slot_b) mark(f);
        for (auto &f : linear) mark(f);
        for (auto &p : products) mark(p.a);
        for (int n : keep) live[n] = 2;
        place.assign(nodes.size(), -1);
        vector<int> spare;
        auto take = [&](int n) {
            if (place[n] >= 0 || nodes[n].op == FREE || nodes[n].op == INV) return;
            if (spare.empty()) spare.push_back(scratch++);
            place[n] = spare.back();
            spare.pop_back();
        };
        take(0);
        for (size_t n = 0; n < nodes.size(); n++)
            if (live[n]) take(n);
        for (size_t n = nodes.size(); n-- > 1;) {
            if (!live[n]) {
                if (nodes[n].op != FREE) nodes[n].op = ZERO;
                continue;
            }
            for (int i : nodes[n].in)
                if (i) live[i] |= 1, take(i);
            if (place[n] >= 0) spare.push_back(place[n]);
        }
        for (size_t n = 0; n < nodes.size(); n++)
            if (nodes[n].op == INV) nodes[n].index = committed++, boxes.push_back(n);
    }

    // Slots: the unit vectors e1, then the e2, then glue, then S-boxes. The last slot is the spare one.
    int glue_slot(int s) const { return 2 * side * lookups.size() + s; }
    int box_slot(int s) const { return glue_slot(slot_b.size()) + s; }
    int rounds() const {
        int m = 0;
        while (1 << m <= box_slot(boxes.size())) m++;
        return m;
    }
    int elements() const { return (committed + 15) / 16; }
    int equations() const { return linear.size() + (boxes.size() + 7) / 8; }

    // The value of every node. With 'solve', the result of each S-box but 'except' is computed and stored in the
    // witness.
    Bytes evaluate(Bytes &witness, const Bytes &statement, bool solve, size_t except = 0) const {
        const Byte &b = bytes();
        Bytes v(nodes.size());
        witness.resize(16 * elements());
        for (size_t n = 1; n < nodes.size(); n++) {
            const Node &x = nodes[n];
            switch (x.op) {
            case ZERO: break;
            case INV:
                if (solve && n != except) witness[x.index] = b.inv[v[x.in[0]]];
                [[fallthrough]];
            case FREE: v[n] = witness[x.index]; break;
            case PUBLIC: v[n] = statement[x.index]; break;
            case XOR: v[n] = v[x.in[0]] ^ v[x.in[1]] ^ v[x.in[2]] ^ v[x.in[3]]; break;
            case CONST: v[n] = v[x.in[0]] ^ x.c; break;
            case XTIME: v[n] = Byte::xtime(v[x.in[0]]); break;
            case AFFINE: v[n] = b.aff[v[x.in[0]]]; break;
            case BITS:
                for (int k = 0; k < 8; k++)
                    for (int i : gathers[x.index][k]) v[n] ^= (witness[i / 8] >> i % 8 & 1) << k;
            }
        }
        return v;
    }
    static L value(const Form &f, const Bytes &v) {
        u128 w = 0;
        for (const Term &t : f) {
            u128 x = v[t.node] & t.mask;
            w ^= t.shift >= 0 ? x << t.shift : x >> -t.shift;
        }
        return L(w);
    }
};

// The public table: side^2 rows of 'width' words. Word w of row j * side + i is at (j * width + w) * side + i.
struct Table {
    int side = 0, width = 0;
    vector<L> words;
    L &at(int row, int w) { return words[((size_t)(row / side) * width + w) * side + row % side]; }
    const L *line(int j, int w) const { return &words[((size_t)j * width + w) * side]; }
};
} // namespace lp::aes
