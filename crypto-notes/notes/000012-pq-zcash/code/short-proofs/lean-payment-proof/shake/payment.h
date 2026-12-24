// The lean payment on SHAKE128: 26 calls with a table, or more levels without one.
#pragma once
#include "../lib/proof.h"

namespace lp::shake {
using Word2 = std::array<u128, 2>; // 32 bytes
inline Word2 h(const void *in, size_t n, std::initializer_list<u8> tag) {
    u8 b[168];
    Word2 o;
    memcpy(b, in, n);
    std::copy(tag.begin(), tag.end(), b + n);
    shake128(b, n + tag.size(), (u8 *)&o, 32);
    return o;
}
struct Statement {
    Word2 nf[2], x, y, cm_p, cm_c, descriptor;
    u64 fee, leaving;
    Word2 anchor;
}; // leaving = fee + v_bal < 2^57
struct Input {
    Word2 nk, rho;
    u64 v = 0;
    int row = 0;
    bool dummy = false;
    vector<int> digit;
    vector<std::array<Word2, 5>> node;
};
struct Witness {
    Word2 ak, pk_p, rho_p, pk_c, rho_c;
    Input in[2];
    u64 v_p = 0, v_c = 0, cap = 0;
};
struct Table {
    int side = 0;
    vector<L> lines; // in the layout of Circuit::line
    Word2 row(int r) const {
        Word2 o = {};
        for (int w = 0; w < 2; w++)
            for (int b = 0; b < 128; b++)
                o[w] |= (lines[((size_t)(r / side) * 2 + w) * side + r % side / 128 * 128 + b].word() >> r % 128 & 1)
                        << b;
        return o;
    }
    void set(int r, const Word2 &v) {
        Word2 old = row(r);
        for (int w = 0; w < 2; w++)
            for (int b = 0; b < 128; b++)
                lines[((size_t)(r / side) * 2 + w) * side + r % side / 128 * 128 + b] +=
                    L(((old[w] ^ v[w]) >> b & 1) << r % 128);
    }
};
inline Word2 note(const Word2 &pk, const Word2 &rho, u64 v, u8 tag) {
    u128 b[5] = {pk[0], pk[1], rho[0], rho[1], v};
    return h(b, 71, {tag});
}
inline Word2 address(const Word2 &ak, const Word2 &nk) {
    Word2 b[2] = {ak, nk};
    return h(b, 64, {'k'});
}
inline Word2 tree_node(const std::array<Word2, 5> &c, int height) { return h(&c, 160, {'t', (u8)height}); }
// The position holds the row's index, four bits for each level, and the flag for a dummy.
inline Word2 nullifier(const Input &i, int index_bits) {
    u128 b[3] = {i.nk[0], i.nk[1], (u128)i.row};
    for (size_t l = 0; l < i.digit.size(); l++)
        if (i.digit[l]) b[2] |= (u128)1 << (index_bits + 4 * l + i.digit[l] - 1);
    b[2] |= (u128)i.dummy << (index_bits + 4 * i.digit.size());
    return h(b, 48, {'n'});
}

// Builds the circuit for a statement. The verifier passes no witness.
inline Circuit payment(const Statement &st, const Witness *secret, const Table &table, int levels) {
    Witness blank;
    for (Input &i : blank.in) i.digit.resize(levels), i.node.resize(levels);
    const Witness &w = secret ? *secret : blank;
    Circuit c;
    c.proving = secret;
    c.side = table.side;
    c.width = 2;
    c.table = table.lines.data();
    int index_bits = table.side ? 2 * __builtin_ctz(table.side) : 0;
    u128 out[10] = {};
    auto two = [&](const Word2 &v) { return c.new_words(secret ? &v : nullptr, 2); };
    auto put = [](Circuit::Call &k, int at, int word) {
        k.in[at].word = word;
        k.in[at + 1].word = word + 1;
    };
    auto pair_of = [&] {
        int e = c.new_equation();
        c.new_equation();
        return e;
    };
    auto output = [&](int eq, int call) {
        c.add_output(eq, call, 0);
        c.add_output(eq + 1, call, 1);
    };
    auto is_public = [&](int call, const Word2 &v) {
        int e = pair_of();
        output(e, call);
        c.add_constant(e, v[0]);
        c.add_constant(e + 1, v[1]);
    };
    auto commit = [&](int pk, int rho, Circuit::Number v, const char *tag) {
        Circuit::Call k;
        put(k, 0, pk);
        put(k, 2, rho);
        k.in[4].pieces = {{v.bit, 56, 0}};
        return c.add_call(k, 71, tag, 1, out);
    };
    int root[2] = {pair_of(), pair_of()}, ak = two(w.ak);
    Circuit::Lookup read[2];
    for (int n = 0; n < 2 && table.side; n++) read[n] = c.lookup(w.in[n].row, root[n]);
    Circuit::Number v[2];
    for (int n = 0; n < 2; n++) {
        const Input &in = w.in[n];
        int nk = two(in.nk), rho = two(in.rho);
        v[n] = c.new_number(56, in.v);
        Circuit::Call k;
        put(k, 0, ak);
        put(k, 2, nk);
        int call = c.add_call(k, 64, "k", 1, out), pk = two({out[0], out[1]}), e = pair_of();
        output(e, call);
        c.add_word(e, pk);
        c.add_word(e + 1, pk + 1);
        call = commit(pk, rho, v[n], "c");
        Circuit::Call nf;
        put(nf, 0, nk);
        if (index_bits) {
            int index = c.new_bits(index_bits, in.row);
            nf.in[2].pieces.push_back({index, index_bits, 0});
            for (int t = 0; t < index_bits; t++) {
                auto s = c.new_single();
                c.add_bit(s.eq, index + t, s.mask);
                for (int i = 0; i < table.side; i++)
                    if (i >> t % (index_bits / 2) & 1)
                        c.add_bit(s.eq, (t < index_bits / 2 ? read[n].e1 : read[n].e2) + i, s.mask);
            }
        }
        for (int l = 0; l < levels; l++) { // the output below is the child that the selector names
            int children = c.new_words(secret ? &in.node[l] : nullptr, 10),
                pick = c.new_bits(4, in.digit[l] ? 1 << (in.digit[l] - 1) : 0);
            nf.in[2].pieces.push_back({pick, 4, index_bits + 4 * l});
            e = pair_of();
            output(e, call);
            c.add_word(e, children);
            c.add_word(e + 1, children + 1);
            for (int i = 0; i < 4; i++) {
                vector<Circuit::Term> t;
                for (int j = 0; j < 2; j++)
                    t.push_back(c.of_word(e + j, children + j)),
                        t.push_back(c.of_word(e + j, children + 2 * i + 2 + j));
                for (int j = i + 1; j < 4; j++) {
                    auto s = c.new_single();
                    t.push_back(c.of_bit(s.eq, pick + j, s.mask));
                }
                c.new_slot({pick + i}, false).terms = t;
            }
            Circuit::Call node;
            for (int j = 0; j < 10; j++) node.in[j].word = children + j;
            char tag[2] = {'t', (char)(l + 1)};
            call = c.add_call(node, 160, tag, 2, out);
        }
        output(root[n], call);
        if (!table.side) c.add_constant(root[n], st.anchor[0]), c.add_constant(root[n] + 1, st.anchor[1]);
        if (n == 1) { // only this input may be a dummy: its value is 0, and its root may differ from the row by d
            Word2 row = table.side && secret ? table.row(in.row) : st.anchor;
            int dummy = c.new_bits(1, in.dummy), d = two(in.dummy ? Word2{out[0] ^ row[0], out[1] ^ row[1]} : Word2{}),
                zero = c.new_equation();
            nf.in[2].pieces.push_back({dummy, 1, index_bits + 4 * levels});
            c.add_word(root[n], d);
            c.add_word(root[n] + 1, d + 1);
            e = pair_of();
            c.add_word(e, d);
            c.add_word(e + 1, d + 1);
            vector<Circuit::Term> t = {c.of_word(e, d), c.of_word(e + 1, d + 1)};
            for (int i = 0; i < 56; i++) t.push_back(c.of_bit(zero, v[n].bit + i, (u128)1 << i));
            c.new_slot({dummy}, false).terms = t;
        }
        is_public(c.add_call(nf, 48, "n", 1, out), st.nf[n]);
    }
    Circuit::Call rk;
    put(rk, 0, ak);
    rk.in[2].constant = st.x[0];
    rk.in[3].constant = st.x[1];
    is_public(c.add_call(rk, 64, "r", 1, out), st.y);
    auto v_p = c.new_number(56, w.v_p), v_c = c.new_number(56, w.v_c), cap = c.new_number(56, w.cap),
         slack = c.new_number(56, w.cap - st.fee), in = c.new_number(57, w.in[0].v + w.in[1].v),
         made = c.new_number(57, w.v_p + w.v_c);
    int pk_c = two(w.pk_c), rho_c = two(w.rho_c), pk_p = two(w.pk_p), rho_p = two(w.rho_p);
    is_public(commit(pk_p, rho_p, v_p, "c"), st.cm_p);
    is_public(commit(pk_c, rho_c, v_c, "c"), st.cm_c);
    is_public(commit(pk_c, rho_c, cap, "d"), st.descriptor);
    c.adder(v[0], v[1], in, 57);
    c.adder(v_p, v_c, made, 57);
    c.adder(made, c.known(st.leaving), in, 57);
    c.adder(c.known(st.fee), slack, cap, 56);
    return c;
}

// The device knows sk with ak = H(sk) and y = H(ak, x).
inline Circuit device(const Word2 &x, const Word2 &y, const Word2 *sk) {
    Circuit c;
    c.proving = sk;
    u128 out[10] = {};
    Circuit::Call a, b;
    a.in[0].word = c.new_words(sk, 2);
    a.in[1].word = a.in[0].word + 1;
    int call = c.add_call(a, 32, "a", 1, out), ak = c.new_words(out, 2);
    for (int j = 0; j < 2; j++) {
        int e = c.new_equation();
        c.add_output(e, call, j);
        c.add_word(e, ak + j);
        b.in[j].word = ak + j;
        b.in[2 + j].constant = x[j];
    }
    call = c.add_call(b, 64, "r", 1, out);
    for (int j = 0; j < 2; j++) {
        int e = c.new_equation();
        c.add_output(e, call, j);
        c.add_constant(e, y[j]);
    }
    return c;
}

// A test payment: two notes under random paths, in a table whose other rows are random.
struct Payment {
    Witness w;
    Table table;
    Word2 x, anchor = {};
    u64 fee = 10000, v_bal = 500;
    int levels;
    Payment(int side, int levels, Tape &tape) : levels(levels) {
        table.side = side;
        table.lines.resize((size_t)2 * side * side);
        tape.fill(table.lines.data(), 16 * table.lines.size());
        for (Word2 *p : {&w.ak, &w.pk_p, &w.rho_p, &w.pk_c, &w.rho_c, &x}) tape.fill(p, 32);
        for (Input &i : w.in) {
            u64 r[2];
            tape.fill(r, 16);
            tape.fill(&i.nk, 32);
            tape.fill(&i.rho, 32);
            i.v = r[0] >> 8;
            i.row = side ? (r[1] % (side * side / 2)) * 2 + (&i != w.in) : 0;
            Word2 cur = note(address(w.ak, i.nk), i.rho, i.v, 'c');
            i.node.resize(levels);
            for (int l = 0; l < levels; l++) {
                tape.fill(&i.node[l], 160);
                tape.fill(r, 8);
                i.digit.push_back(r[0] % 5);
                i.node[l][r[0] % 5] = cur;
                cur = tree_node(i.node[l], l + 1);
            }
            if (side)
                table.set(i.row, cur);
            else if (&i == w.in)
                anchor = cur;
        }
        w.cap = 20000;
        if (side)
            split();
        else
            make_dummy();
    }
    void split() {
        u64 rest = w.in[0].v + w.in[1].v - fee - v_bal;
        w.v_p = rest / 2;
        w.v_c = rest - w.v_p;
    }
    void make_dummy(u64 value = 0) {
        Input &i = w.in[1];
        i.dummy = true;
        i.v = value;
        i.nk[0] ^= 1;
        Word2 cur = note(address(w.ak, i.nk), i.rho, i.v, 'c');
        for (int l = 0; l < levels; l++) i.node[l][i.digit[l]] = cur, cur = tree_node(i.node[l], l + 1);
        split();
    }
    Statement statement() const {
        int bits = table.side ? 2 * __builtin_ctz(table.side) : 0;
        Word2 b[2] = {w.ak, x};
        return {{nullifier(w.in[0], bits), nullifier(w.in[1], bits)},
                x,
                h(b, 64, {'r'}),
                note(w.pk_p, w.rho_p, w.v_p, 'c'),
                note(w.pk_c, w.rho_c, w.v_c, 'c'),
                note(w.pk_c, w.rho_c, w.cap, 'd'),
                fee,
                fee + v_bal,
                anchor};
    }
};
} // namespace lp::shake
