// The lean payment on AES and Groestl's P, with cipher nodes or Omega nodes, and the device's relation.
#pragma once
#include "front.h"

namespace lp::aes {
constexpr int CHUNK = 12;
// The tree has chunks of 2^12 notes and groups of 2^group chunks, under a table of side^2 rows. With side = 0
// there is one group, whose record is part of the statement.
struct Tree {
    bool cipher;
    int group, side;
    int depth() const { return CHUNK + group; }
    int width() const { return cipher ? 3 : 2; }
};
enum Tag : u8 { KEY = 1, NOTE = 2, DESCRIPTOR = 3 };

// ---- the same functions outside the circuit ----
struct Function { // a circuit with free inputs, used as a plain function
    Circuit c;
    Nodes out;
    Bytes operator()(Bytes in) const {
        Bytes v = c.evaluate(in, {}, true), o;
        for (int n : out) o.push_back(v[n]);
        return o;
    }
};
inline Bytes cat(std::initializer_list<Bytes> parts) {
    Bytes o;
    for (auto &p : parts) o.insert(o.end(), p.begin(), p.end());
    return o;
}
inline Bytes number(u64 x, int n) {
    Bytes o(n);
    memcpy(o.data(), &x, n < 8 ? n : 8);
    return o;
}
inline Bytes part(const Bytes &b, int from, int n) { return Bytes(b.begin() + from, b.begin() + from + n); }
inline Bytes omega(const Bytes &x) {
    static const Function f = [] {
        Function g;
        g.out = g.c.omega(g.c.free(64));
        g.c.finish(g.out);
        return g;
    }();
    return f(x);
}
inline __m128i aes_ni(const __m128i *key, int words, __m128i x) { // AES-128 or AES-256
    auto next = [](__m128i k, __m128i t) {
        for (int i = 0; i < 3; i++) t = _mm_xor_si128(t, k = _mm_slli_si128(k, 4));
        return t;
    };
    auto sub = [](__m128i k, bool rotate, int rcon) {
        __m128i pick = _mm_set1_epi32(rotate ? 0x0c0f0e0d : 0x0f0e0d0c);
        return _mm_aesenclast_si128(_mm_shuffle_epi8(k, pick), _mm_set1_epi32(rcon));
    };
    __m128i k[15] = {key[0], key[words - 1]};
    int rounds = words == 1 ? 10 : 14;
    u8 rcon = 1;
    for (int i = words; i <= rounds; i++) {
        bool rotate = i % words == 0;
        k[i] = next(k[i - words], _mm_xor_si128(k[i - words], sub(k[i - 1], rotate, rotate ? rcon : 0)));
        if (rotate) rcon = Byte::xtime(rcon);
    }
    x = _mm_xor_si128(x, k[0]);
    for (int i = 1; i < rounds; i++) x = _mm_aesenc_si128(x, k[i]);
    return _mm_aesenclast_si128(x, k[rounds]);
}
inline L to_word(const Bytes &b, int at = 0) { return _mm_loadu_si128((const __m128i *)(b.data() + at)); }
inline Bytes to_bytes(L a) { return Bytes((u8 *)&a, (u8 *)&a + 16); }
inline Bytes encrypt(const Bytes &key, const Bytes &x) {
    __m128i k[2] = {to_word(key).v, to_word(key, key.size() - 16).v};
    return to_bytes(aes_ni(k, key.size() / 16, to_word(x).v));
}
struct Salt {
    L s, s2;
};
inline L cipher_node(const Salt &salt, int level, u64 index, L a, L b) {
    L t = salt.s + L((u128)level | (u128)index << 8);
    __m128i key[2] = {(a + salt.s2).v, b.v};
    return L(aes_ni(key, 2, t.v)) + t;
}
inline Salt derive_salt(const Bytes &x) { // two passes: a digest of x, then a chain over its blocks from that digest
    Digest d = hash(tag_key("lean payment salt"), x.data(), x.size());
    for (size_t i = 0; i < x.size(); i += 64) d = hash(d, &x[i], 64);
    Salt s;
    memcpy(&s, &d, 32);
    return s;
}
// A tree over these lowest values, whose level is 'level'. tree[h][i] is node i, h levels up.
inline vector<vector<L>> cipher_tree(const Salt &salt, vector<L> lowest, int level) {
    vector<vector<L>> tree{lowest};
    while (tree.back().size() > 1) {
        vector<L> up;
        for (size_t i = 0; i < tree.back().size(); i += 2)
            up.push_back(cipher_node(salt, level + tree.size(), i / 2, tree.back()[i], tree.back()[i + 1]));
        tree.push_back(up);
    }
    return tree;
}
struct Object {
    Salt salt;
    vector<vector<L>> tree;
    Bytes record() const { return cat({to_bytes(tree.back()[0]), to_bytes(salt.s), to_bytes(salt.s2)}); }
};
inline Object close_chunk(const Bytes &leaves) { // 2^12 leaves of 32 bytes
    Object o{derive_salt(leaves)};
    vector<L> low;
    for (int i = 0; i < 1 << CHUNK; i++)
        low.push_back(cipher_node(o.salt, 0, i, to_word(leaves, 32 * i), to_word(leaves, 32 * i + 16)));
    o.tree = cipher_tree(o.salt, low, 0);
    return o;
}
inline Object close_group(const Bytes &records) { // records of 48 bytes: a chunk's root and salt
    Object o{derive_salt(records)};
    vector<L> low;
    for (size_t i = 0; i < records.size() / 48; i++) {
        L first = cipher_node(o.salt, 0, i, to_word(records, 48 * i), to_word(records, 48 * i + 16));
        low.push_back(cipher_node(o.salt, 1, i, first, to_word(records, 48 * i + 32)));
    }
    o.tree = cipher_tree(o.salt, low, 1);
    return o;
}

// ---- the relation ----
// Statement: two nullifiers, x and AES_ak(x), the payee's and the change's commitments, the descriptor,
// the fee (7 bytes) and the fee plus v_bal (8 bytes, below 2^57).
inline Circuit payment_circuit(Tree tree) {
    Circuit c;
    c.side = tree.side;
    c.width = tree.width();
    const bool cipher = tree.cipher;
    const int words = cipher ? 1 : 2, DEPTH = tree.depth();
    auto join = [](std::initializer_list<Nodes> parts) {
        Nodes o;
        for (auto &p : parts) o.insert(o.end(), p.begin(), p.end());
        o.resize(std::max<size_t>(o.size(), 16));
        return o;
    };
    auto tag = [&](Tag t) { return Nodes{c.constant(0, t)}; };
    auto plus = [&](Nodes a, int i, u8 x) {
        a[i] = c.constant(a[i], x);
        return a;
    };
    auto half = [](const Nodes &n, int i) { return Nodes(n.begin() + 16 * i, n.begin() + 16 * i + 16); };
    auto note = [&](const Nodes &pk, const Nodes &v, Tag t, const Nodes &rho) {
        return c.omega(join({pk, v, tag(t), rho}));
    };
    Nodes nf[2] = {c.known(32), c.known(32)}, x = c.known(16), y = c.known(16), cm_p = c.known(32), cm_c = c.known(32),
          descriptor = c.known(32), fee = c.known(7), leaving = c.known(8),
          anchor = c.known(tree.side ? 0 : 16 * c.width);
    Nodes ak = c.free(16), v[2];
    for (int n = 0; n < 2; n++) {
        Nodes nk = c.free(32), rho = c.free(24), position = c.free(DEPTH / 8 + 1);
        v[n] = c.free(7);
        int bits = c.offset(position);
        auto shifted = [&](int from, int to) {
            vector<vector<int>> l;
            for (int i = from; i < to; i++) l.push_back({bits + i});
            l.resize(std::max<size_t>(l.size(), 1));
            return c.gather(l);
        };
        Nodes key = join({ak, nk, tag(KEY)});
        key.resize(64);
        Nodes cur = note(c.omega(key), v[n], NOTE, rho), s, s2;
        auto node = [&](int level, const Nodes &index, const Nodes &a, const Nodes &b) {
            Nodes t = c.sum(s, join({{c.constant(0, level)}, index}));
            return c.sum(c.encrypt(c.expand_key(join({c.sum(a, s2), b})), t), t);
        };
        auto climb = [&](int from, int to, int level) { // the levels that position bits from..to-1 direct
            for (int i = from; i < to; i++) {
                Nodes a = c.free(16 * words), b = c.free(16 * words);
                int direction = c.slot(bit(position, i));
                for (int w = 0; w < words; w++)
                    c.times(c.equation(word(cur, 16 * w) + word(a, 16 * w)), direction,
                            word(a, 16 * w) + word(b, 16 * w));
                cur = cipher ? node(level + i - from, shifted(i + 1, to), a, b) : c.omega(join({a, b}));
            }
        };
        if (cipher) {
            s = c.free(16);
            s2 = c.free(16);
            cur = node(0, shifted(0, CHUNK), half(cur, 0), half(cur, 1));
            climb(0, CHUNK, 1);
            Nodes chunk_s = s, chunk_s2 = s2;
            s = c.free(16);
            s2 = c.free(16);
            cur = node(0, shifted(CHUNK, DEPTH), cur, chunk_s);
            cur = node(1, shifted(CHUNK, DEPTH), cur, chunk_s2);
            climb(CHUNK, DEPTH, 2);
        } else
            climb(0, DEPTH, 0);
        // Only the second input may be a dummy. Then its value is 0, and its root may differ from the table's by d.
        vector<Form> row;
        for (int w = 0; w < words; w++) row.push_back(word(cur, 16 * w));
        vector<int> flag;
        if (n == 1) {
            Nodes d = c.free(16 * words), value = join({v[n]});
            int dummy = c.slot(bit(position, DEPTH));
            flag = {bits + DEPTH};
            for (int w = 0; w < words; w++)
                row[w] = row[w] + word(d, 16 * w), c.times(c.equation(word(d, 16 * w)), dummy, word(d, 16 * w));
            c.times(c.equation({}), dummy, word(value));
        }
        if (cipher) row.push_back(word(s)), row.push_back(word(s2));
        vector<vector<int>> p;
        if (tree.side)
            p = c.lookup(row);
        else
            for (int w = 0; w < c.width; w++) c.equation(row[w] + word(anchor, 16 * w));
        for (int i = 0; i < DEPTH; i++) p.insert(p.begin() + i, {bits + i});
        p.resize(40);
        p.push_back(flag);
        Nodes block = join({c.gather(p)}), keys = c.expand_key(nk);
        for (int i = 0; i < 2; i++) {
            Nodes pi = plus(block, 6, i);
            c.equal(c.sum(c.encrypt(keys, pi), pi), half(nf[n], i));
        }
    }
    c.equal(c.encrypt(c.expand_key(ak), x), y);
    Nodes pk_p = c.free(32), rho_p = c.free(24), v_p = c.free(7), pk_c = c.free(32), rho_c = c.free(24),
          v_c = c.free(7), cap = c.free(7), slack = c.free(7), in = c.free(8), out = c.free(8);
    c.equal(note(pk_p, v_p, NOTE, rho_p), cm_p);
    c.equal(note(pk_c, v_c, NOTE, rho_c), cm_c);
    c.equal(note(pk_c, cap, DESCRIPTOR, rho_c), descriptor);
    c.adder(v[0], v[1], in, 57);
    c.adder(v_p, v_c, out, 57);
    c.adder(out, leaving, in, 57);
    c.adder(fee, slack, cap, 56);
    c.finish();
    return c;
}
inline bool payment_in_range(const Bytes &statement) {
    u64 fee = 0, leaving;
    memcpy(&fee, &statement[192], 7);
    memcpy(&leaving, &statement[199], 8);
    return fee <= leaving && !(leaving >> 57);
}
// The device knows sk with ak = AES_sk(0) and y = AES_ak(x). The statement is x and y.
inline Circuit device_circuit() {
    Circuit c;
    Nodes x = c.known(16), y = c.known(16), sk = c.free(16);
    c.equal(c.encrypt(c.expand_key(c.encrypt(c.expand_key(sk), Nodes(16))), x), y);
    c.finish();
    return c;
}

// ---- a test ledger and a payment ----
struct Input {
    Bytes nk, rho;
    u64 v, leaf;
    int row;
    bool dummy = false;
    Bytes salts[2];
    vector<Bytes> sibling;
};
struct Payment {
    bool cipher;
    int side, depth;
    Bytes sk, ak, x, pk_p, rho_p, pk_c, rho_c;
    Input in[2];
    u64 v_p, v_c, fee, cap, v_bal;
    Table table;
    static Bytes note(const Bytes &pk, u64 v, Tag t, const Bytes &rho) {
        return omega(cat({pk, number(v, 7), {t}, rho}));
    }
    Bytes commitment(const Input &i) const { return note(omega(cat({ak, i.nk, {KEY}, Bytes(15)})), i.v, NOTE, i.rho); }

    Payment(Tree tree, Tape &tape) : cipher(tree.cipher), side(std::max(tree.side, 1)), depth(tree.depth()) {
        auto draw = [&](size_t n) {
            Bytes b(n);
            tape.fill(b.data(), n);
            return b;
        };
        auto below = [&](u64 n) {
            u64 r;
            tape.fill(&r, 8);
            return r % n;
        };
        sk = draw(16);
        ak = encrypt(sk, Bytes(16));
        x = draw(16);
        pk_p = draw(32);
        rho_p = draw(24);
        pk_c = draw(32);
        rho_c = draw(24);
        table = {side, tree.width(), vector<L>((size_t)side * side * tree.width())};
        tape.fill(table.words.data(), 16 * table.words.size());
        for (Input &i : in) {
            i.nk = draw(32);
            i.rho = draw(24);
            i.v = below(1ull << 56);
            i.leaf = below(1ull << depth);
            do i.row = below(side * side);
            while (side > 1 && &i != in && i.row == in[0].row);
            Bytes row = commitment(i);
            if (side == 1 && &i != in) { // without a table, the test spends one note and a dummy
                i.sibling = in[0].sibling;
                i.salts[0] = in[0].salts[0];
                i.salts[1] = in[0].salts[1];
                i.v = 0;
                i.dummy = true;
                continue;
            }
            if (cipher) { // a whole chunk and a whole group, closed as validators close them
                int leaf = i.leaf % (1 << CHUNK), chunk = i.leaf >> CHUNK;
                Bytes leaves = draw(32 << CHUNK);
                memcpy(&leaves[32 * leaf], row.data(), 32);
                Object c = close_chunk(leaves);
                Bytes records = draw(48 << std::min(tree.group, 10));
                if (tree.group > 10) chunk = i.leaf >> CHUNK & 1023, i.leaf = leaf | chunk << CHUNK;
                memcpy(&records[48 * chunk], c.record().data(), 48);
                Object g = close_group(records);
                for (int h = 10; h < tree.group;
                     h++) { // a deeper test group has random nodes beside its first 2^10 chunks
                    g.tree.back().push_back(to_word(draw(16)));
                    g.tree.push_back({cipher_node(g.salt, h + 2, 0, g.tree[h][0], g.tree[h][1])});
                }
                for (int h = 0; h < CHUNK; h++) i.sibling.push_back(to_bytes(c.tree[h][leaf >> h ^ 1]));
                for (int h = 0; h < tree.group; h++) i.sibling.push_back(to_bytes(g.tree[h][chunk >> h ^ 1]));
                i.salts[0] = part(c.record(), 16, 32);
                i.salts[1] = part(g.record(), 16, 32);
                row = g.record();
            } else
                for (int h = 0; h < depth; h++) {
                    i.sibling.push_back(draw(32));
                    row = omega(i.leaf >> h & 1 ? cat({i.sibling[h], row}) : cat({row, i.sibling[h]}));
                }
            for (int w = 0; w < table.width; w++) table.at(i.row, w) = to_word(row, 16 * w);
        }
        fee = 10000;
        cap = 20000;
        v_bal = 500;
        split();
    }
    void split() {
        u64 rest = in[0].v + in[1].v - fee - v_bal;
        v_p = rest / 2;
        v_c = rest - v_p;
    }
    void make_dummy(Tape &tape) {
        tape.fill(in[1].nk.data(), 32);
        in[1].v = 0;
        in[1].dummy = true;
        split();
    }

    Bytes nullifier(const Input &i) const {
        int t = __builtin_ctz(side);
        u64 p = i.leaf | (u64)(i.row % side) << depth | (u64)(i.row / side) << (depth + t) | (u64)i.dummy << 40;
        Bytes o;
        for (u64 b = 0; b < 2; b++) {
            Bytes q = number(p | b << 48, 16);
            o = cat({o, to_bytes(to_word(encrypt(i.nk, q)) + to_word(q))});
        }
        return o;
    }
    Bytes statement() const {
        return cat({nullifier(in[0]), nullifier(in[1]), x, encrypt(ak, x), note(pk_p, v_p, NOTE, rho_p),
                    note(pk_c, v_c, NOTE, rho_c), note(pk_c, cap, DESCRIPTOR, rho_c), number(fee, 7),
                    number(fee + v_bal, 8),
                    side > 1 ? Bytes() : Bytes((u8 *)table.words.data(), (u8 *)(table.words.data() + table.width))});
    }
    Bytes witness() const { // the free bytes, in the circuit's order
        Bytes w = ak;
        for (const Input &i : in) {
            w = cat({w, i.nk, i.rho, number(i.leaf | (u64)i.dummy << depth, depth / 8 + 1), number(i.v, 7)});
            Bytes cur = commitment(i);
            Salt salt;
            auto node = [&](int level, u64 index, const Bytes &a, const Bytes &b) {
                return to_bytes(cipher_node(salt, level, index, to_word(a), to_word(b)));
            };
            auto climb = [&](int from, int to, int level) {
                for (int h = from; h < to; h++) {
                    Bytes pair = i.leaf >> h & 1 ? cat({i.sibling[h], cur}) : cat({cur, i.sibling[h]});
                    w = cat({w, pair});
                    cur = cipher ? node(level + h - from, i.leaf % (1ull << to) >> (h + 1), part(pair, 0, 16),
                                        part(pair, 16, 16))
                                 : omega(pair);
                }
            };
            if (cipher) {
                memcpy(&salt, i.salts[0].data(), 32);
                w = cat({w, i.salts[0]});
                cur = node(0, i.leaf % (1 << CHUNK), part(cur, 0, 16), part(cur, 16, 16));
                climb(0, CHUNK, 1);
                memcpy(&salt, i.salts[1].data(), 32);
                w = cat({w, i.salts[1]});
                cur = node(0, i.leaf >> CHUNK, cur, part(i.salts[0], 0, 16));
                cur = node(1, i.leaf >> CHUNK, cur, part(i.salts[0], 16, 16));
                climb(CHUNK, depth, 2);
            } else
                climb(0, depth, 0);
            if (&i != in)
                for (size_t k = 0; k < cur.size() / 16; k++)
                    w = cat({w, to_bytes(i.dummy ? to_word(cur, 16 * k) + table.line(i.row / side, k)[i.row % side]
                                                 : L())});
            if (side == 1) continue;
            Bytes e(side / 4);
            e[i.row % side / 8] |= 1 << i.row % 8;
            e[side / 8 + i.row / side / 8] |= 1 << i.row / side % 8;
            w = cat({w, e});
        }
        return cat({w, pk_p, rho_p, number(v_p, 7), pk_c, rho_c, number(v_c, 7), number(cap, 7), number(cap - fee, 7),
                    number(in[0].v + in[1].v, 8), number(v_p + v_c, 8)});
    }
};
} // namespace lp::aes
