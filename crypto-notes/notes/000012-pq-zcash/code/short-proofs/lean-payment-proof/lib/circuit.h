// A relation made of SHAKE128 calls and equations between 128-bit words.
// The witness is a list of words. Bit i of word e has the number 128 e + i.
#pragma once
#include "keccak.h"

namespace lp {
struct Circuit {
    struct Piece {
        int bit, len, at;
    }; // witness bits bit .. bit+len-1, placed from position 'at'
    struct Chunk {
        int word = -1;
        u128 constant = 0;
        vector<Piece> pieces;
    }; // 16 bytes of a call's input
    struct Call {
        Chunk in[11];
        int states;
    }; // the two committed states are 25 words from 'states'
    // A term of equation eq: a witness word, a constant, a witness bit times a constant, or part of an output.
    // Part 0 of an output is its bit 0, part 1 the rest of its first word, and part j + 1 its word j.
    enum Type { WORD, CONSTANT, BIT, OUTPUT };
    struct Term {
        Type type;
        int eq, index, part;
        u128 mask;
        L value;
    }; // value = element(mask)
    struct Slot {
        vector<int> bits;
        bool one;
        vector<Term> terms;
    }; // (sum of bits + one) times each term
    static constexpr int PARTS = 11;

    vector<u128> word; // the witness; a verifier reads only its length
    vector<Call> calls;
    vector<Term> terms;
    vector<Slot> slots;
    // A read of a public table of side^2 rows, each 'width' words long. Unit vectors at bits e1 and e2 select row
    // j * side + i, which is added to equations eq, eq + 1, ... The slots of e1 and then e2 start at 'slot'.
    // Line (j, w) holds word w of the rows j * side + i, with each run of 128 words bit-transposed.
    struct Lookup {
        int e1, e2, eq, unit, slot;
    };
    vector<Lookup> lookups;
    int side = 0, width = 0;
    const L *table = nullptr;
    const L *line(int j, int w) const { return table + ((size_t)j * width + w) * side; }
    vector<L> entries(int j, int w) const {
        vector<L> o(side);
        for (int i = 0; i < side; i += 128) transpose(line(j, w) + i, &o[i]);
        return o;
    }
    int equations = 0, free_bit = 0, single_eq = 0, single_at = 128;
    bool proving = false;

    int new_word(u128 v = 0) {
        word.push_back(v);
        return word.size() - 1;
    }
    int new_words(const void *bytes, int n) {
        int e = word.size();
        word.resize(e + n);
        if (bytes) memcpy(&word[e], bytes, 16 * n);
        return e;
    }
    int new_bits(int len, u64 v) { // packs small fields into shared words
        if (free_bit % 128 == 0 || free_bit % 128 + len > 128) free_bit = 128 * new_word();
        int b = free_bit;
        word[b / 128] |= (u128)(len < 64 ? v & ((1ull << len) - 1) : v) << b % 128;
        free_bit += len;
        return b;
    }
    bool bit(int b) const { return word[b / 128] >> b % 128 & 1; }
    int new_equation() { return equations++; }
    struct Single {
        int eq;
        u128 mask;
    }; // an equation on one bit; 128 of them share a word
    Single new_single() {
        if (single_at == 128) single_eq = equations++, single_at = 0;
        return {single_eq, (u128)1 << single_at++};
    }
    static Term of_word(int eq, int e) { return {WORD, eq, e}; }
    static Term of_constant(int eq, u128 m) { return {CONSTANT, eq, 0, 0, m, element(m)}; }
    static Term of_bit(int eq, int b, u128 m) {
        return {BIT, eq, b, 0, m, m & (m - 1) ? element(m) : m ? fields().dual[ctz(m)] : L()};
    }
    static int ctz(u128 m) { return (u64)m ? __builtin_ctzll((u64)m) : 64 + __builtin_ctzll(m >> 64); }
    void add_word(int eq, int e) { terms.push_back(of_word(eq, e)); }
    void add_constant(int eq, u128 m) {
        if (m) terms.push_back(of_constant(eq, m));
    }
    void add_bit(int eq, int b, u128 m) { terms.push_back(of_bit(eq, b, m)); }
    void add_output(int eq, int call, int j, bool with_bit0 = true) {
        terms.push_back({OUTPUT, eq, call, j + 1});
        if (!j && with_bit0) terms.push_back({OUTPUT, eq, call, 0});
    }
    Slot &new_slot(vector<int> bits, bool one) {
        slots.push_back({bits, one, {}});
        return slots.back();
    }

    void input_state(const Call &c, u64 *state) const {
        u128 in[13] = {};
        for (int w = 0; w < 11; w++) {
            in[w] = c.in[w].constant ^ (c.in[w].word >= 0 ? word[c.in[w].word] : 0);
            for (auto &p : c.in[w].pieces)
                for (int i = 0; i < p.len; i++) in[w] ^= (u128)bit(p.bit + i) << (p.at + i);
        }
        memcpy(state, in, 200);
    }
    // Adds a call on these chunks, with a tag after 'length' bytes. When proving, out gets 160 bytes of output.
    int add_call(Call c, int length, const char *tag, int taglen, u128 *out) {
        auto put = [&](int at, u8 v) { c.in[at / 16].constant ^= (u128)v << 8 * (at % 16); };
        for (int i = 0; i < taglen; i++) put(length + i, tag[i]);
        put(length + taglen, 0x1f);
        put(167, 0x80);
        c.states = new_words(nullptr, 25);
        if (proving) {
            u64 a[25], *s = (u64 *)&word[c.states];
            input_state(c, a);
            for (int r = 0; r < 24; r++) {
                if (r == 9 || r == 18) memcpy(s + (r / 18) * 25, a, 200);
                keccak_round(a, r);
            }
            memcpy(out, a, 160);
        }
        calls.push_back(c);
        return calls.size() - 1;
    }
    Trace trace(int g) const {
        u64 a[25];
        input_state(calls[g], a);
        auto *s = (const u64 *)&word[calls[g].states];
        return Trace(a, s, s + 25);
    }
    static u128 output_part(const Trace &t, int part) {
        u128 w;
        memcpy(&w, &t.top[4][part ? 2 * (part - 1) : 0], 16);
        return part == 0 ? w & 1 : part == 1 ? w & ~(u128)1 : w;
    }
    u128 value(const Term &t) const {
        return t.type == WORD ? word[t.index] : t.type == CONSTANT || bit(t.index) ? t.mask : 0;
    }
    bool value(const Slot &s) const {
        bool b = s.one;
        for (int i : s.bits) b ^= bit(i);
        return b;
    }
    int violated() const { // the number of equations and meets that fail
        vector<u128> sum(equations);
        vector<Trace> tr;
        int bad = 0;
        for (size_t g = 0; g < calls.size(); g++) {
            tr.push_back(trace(g));
            for (int m : {0, 2}) bad += memcmp(&tr[g].top[m], &tr[g].top[m + 1], 200) != 0;
        }
        for (auto &t : terms) sum[t.eq] ^= t.type == OUTPUT ? output_part(tr[t.index], t.part) : value(t);
        for (auto &s : slots)
            if (value(s))
                for (auto &t : s.terms) sum[t.eq] ^= value(t);
        for (auto &l : lookups) {
            for (int e : {l.e1, l.e2}) {
                int ones = 0;
                for (int i = 0; i < side; i++) ones += bit(e + i);
                bad += ones > 1;
            }
            for (int j = 0; j < side; j++)
                for (int w = 0; w < width && bit(l.e2 + j); w++) {
                    auto f = entries(j, w);
                    for (int i = 0; i < side; i++)
                        if (bit(l.e1 + i)) sum[l.eq + w] ^= f[i].word();
                }
        }
        for (u128 x : sum) bad += x != 0;
        return bad;
    }

    // Adds the unit vectors for a row, and their equations. Reads come before all other slots.
    Lookup &lookup(int row, int eq) {
        Lookup l{128 * new_words(nullptr, side / 128), 128 * new_words(nullptr, side / 128), eq, equations,
                 (int)slots.size()};
        equations += 2 * side / 128;
        for (int e : {l.e1, l.e2}) {
            int at = e + (e == l.e1 ? row % side : row / side);
            if (proving) word[at / 128] |= (u128)1 << at % 128;
            Single odd = new_single();
            add_constant(odd.eq, odd.mask);
            for (int i = 0; i < side; i++) new_slot({e + i}, false), add_bit(odd.eq, e + i, odd.mask);
        }
        lookups.push_back(l);
        return lookups.back();
    }

    // An n-bit number: witness bits from 'bit' (zero from position len up), or a public value.
    struct Number {
        int bit = -1, len = 0;
        u64 value = 0;
    };
    Number new_number(int len, u64 v) { return {new_bits(len, v), len, v}; }
    static Number known(u64 v) { return {-1, 0, v}; }
    // x + y = z on n bits; the carry out must be 0 unless 'wrap'. Carries are x_i + y_i + z_i.
    void adder(Number x, Number y, Number z, int n, bool wrap = false) {
        auto gather = [&](std::initializer_list<Number> list, int i, vector<int> &bits) {
            bool one = false;
            for (auto &a : list)
                if (a.bit < 0)
                    one ^= a.value >> i & 1;
                else if (i < a.len)
                    bits.push_back(a.bit + i);
            return one;
        };
        auto add_carry = [&](Single e, int i) {
            vector<int> b;
            if (gather({x, y, z}, i, b)) add_constant(e.eq, e.mask);
            for (int j : b) add_bit(e.eq, j, e.mask);
        };
        add_carry(new_single(), 0);
        for (int i = 0; i < n - wrap; i++) { // (y_i + z_i)(x_i + z_i) + c_i + c_(i+1) = 0
            Single e = new_single();
            add_carry(e, i);
            if (i + 1 < n) add_carry(e, i + 1);
            vector<int> b, a;
            bool b1 = gather({y, z}, i, b), a1 = gather({x, z}, i, a);
            Slot &s = new_slot(b, b1);
            for (int j : a) s.terms.push_back(of_bit(e.eq, j, e.mask));
            if (a1) s.terms.push_back(of_constant(e.eq, e.mask));
        }
    }
};
} // namespace lp
