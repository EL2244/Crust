// Tests and sizes of the proof on SHAKE128. With the argument "time", median times instead.
#include <malloc.h>
#include <chrono>
#include <cstdio>
#include "../lib/opening_tests.h"
#include "payment.h"
using namespace lp;
using namespace lp::shake;

static double now() {
    return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
static double median(vector<double> v) {
    std::sort(v.begin(), v.end());
    return v[v.size() / 2];
}
static Bytes encode(const Statement &s, bool anchor) {
    return Bytes((u8 *)&s, (u8 *)&s + sizeof s - (anchor ? 0 : 32));
}
static bool in_range(const Statement &s) { return !(s.fee >> 56) && !(s.leaving >> 57) && s.fee <= s.leaving; }

struct Proof {
    const Payment &p;
    System s;
    static Digest label(const char *name, Shape s, const Table &t) { // round 0: the parameters, then the table
        int a[] = {s.k1, s.k2, s.q, s.samples, s.grind_fold, s.grind_projection, s.grind_points, s.lg_columns, t.side};
        return hash(hash(tag_key(name), a, sizeof a), t.lines.data(), 16 * t.lines.size());
    }
    Proof(const char *name, const Payment &p, Shape s)
        : p(p), s(payment(p.statement(), nullptr, p.table, p.levels), true, s, label(name, s, p.table)) {}
    Bytes prove(const Circuit &c, const Statement &st, u32 fresh = 0) const {
        return s.prove(c, encode(st, !p.table.side), tag_key("test key", fresh));
    }
    bool verify(const Statement &st, const Bytes &proof, const Table *t = nullptr, bool rescan = false) const {
        return in_range(st) &&
               s.verify(payment(st, nullptr, t ? *t : p.table, p.levels), encode(st, !p.table.side), proof, rescan);
    }
};

static void tests(const Proof &f, Tape &tape) {
    const Payment &p = f.p;
    auto run = [&](const char *name, const Statement &st, const Circuit &c) {
        printf("  %-44s false equations %d, accepted %d\n", name, c.violated(), f.verify(st, f.prove(c, st)));
    };
    auto with = [&](const char *name, const std::function<void(Payment &)> &change) {
        Payment q = p;
        change(q);
        run(name, q.statement(), payment(q.statement(), &q.w, p.table, p.levels));
    };
    with("honest", [](Payment &) {});
    with("honest, second input a dummy", [](Payment &q) { q.make_dummy(); });
    with("honest, fee moved up to the cap", [](Payment &q) {
        q.fee = q.w.cap;
        q.split();
    });
    with("fee above the cap", [](Payment &q) {
        q.fee = q.w.cap + 1;
        q.split();
    });
    with("one more unit to the payee", [](Payment &q) { q.w.v_p++; });
    with("outputs of 2^56 - 1 each", [](Payment &q) { q.w.v_p = q.w.v_c = (1ull << 56) - 1; });
    with("v_bal raised by 2^57, out of range", [](Payment &q) { q.v_bal += 1ull << 57; });
    with("v_bal below 0, out of range", [](Payment &q) {
        q.v_bal = -5;
        q.split();
    });
    with("input with a larger value", [](Payment &q) {
        q.w.in[0].v++;
        q.split();
    });
    with("dummy with a value", [](Payment &q) { q.make_dummy(5); });
    with("first input marked as a dummy", [](Payment &q) {
        q.w.in[0].dummy = true;
        q.w.in[0].v = 0;
        q.split();
    });
    with("another nullifier key", [](Payment &q) { q.w.in[0].nk[0] ^= 1; });
    with("another authorizing key", [](Payment &q) { q.w.ak[0] ^= 1; });
    with("another position in the tree", [](Payment &q) {
        int &d = q.w.in[0].digit[3];
        d = (d + 1) % 5;
    });
    with("another row of the table", [](Payment &q) { q.w.in[0].row ^= 2; });
    with("another sibling", [](Payment &q) { q.w.in[1].node[5][(q.w.in[1].digit[5] + 1) % 5][0] ^= 1; });
    Statement st = p.statement();
    Circuit c = payment(st, &p.w, p.table, p.levels);
    auto flip = [](Circuit &x, int b) { x.word[b / 128] ^= (u128)1 << b % 128; };
    for (int half = 0; half < 2; half++) { // three entries, or none, with the index unchanged
        int e = half ? c.lookups[0].e2 : c.lookups[0].e1, i = half ? p.w.in[0].row / c.side : p.w.in[0].row % c.side;
        Circuit x = c;
        for (int j : {i, i ^ 1, i ^ 2, i ^ 3}) flip(x, e + j);
        run("selector with three entries", st, x);
        x = c;
        flip(x, e + i);
        run("selector with no entry", st, x);
    }
    for (int state = 0; state < 2; state++) {
        Circuit x = c;
        flip(x, 128 * x.calls[7].states + 1600 * state + 77);
        run(state ? "a wrong bit after round 18" : "a wrong bit after round 9", st, x);
    }
    int accepted = 0, unread = 0, a = 0, b = 0;
    u32 r[2];
    for (int i = 0; i < 40; i++) {
        Circuit x = c;
        tape.fill(r, 4);
        flip(x, r[0] % (128 * c.word.size()));
        bool ok = f.verify(st, f.prove(x, st)), still = !x.violated();
        accepted += ok && !still;
        unread += still;
    }
    printf("  40 flipped witness bits: %d leave a witness, and %d of the others are accepted\n", unread, accepted);
    Bytes proof = f.prove(c, st);
    Table other = p.table;
    other.lines[5] += ONE;
    printf("  accepted against another table, under the old label: %d\n", f.verify(st, proof, &other));
    for (int i = 0; i < 300; i++) {
        Bytes x = proof;
        tape.fill(r, 8);
        x[r[0] % x.size()] ^= 1 << r[1] % 8;
        a += f.verify(st, x);
    }
    for (size_t i = 0; i < sizeof st - 32; i += 5) {
        Statement x = st;
        ((u8 *)&x)[i] ^= 1 << i % 8;
        b += f.verify(x, proof);
    }
    Bytes shorter(proof.begin(), proof.end() - 1), longer = proof;
    longer.push_back(0);
    printf(
        "  accepted: %d of 300 proofs with a flipped bit, %d of %zu changed statements, %d shortened, %d lengthened\n",
        a, b, (sizeof st - 28) / 5, f.verify(st, shorter), f.verify(st, longer));
    int seen[2] = {};
    for (int search = 0; search < 4; search++) {
        Transcript::skip = search;
        proof = f.prove(c, st);
        for (int rescan = 0; rescan < 2; rescan++) seen[rescan] += f.verify(st, proof, nullptr, rescan);
    }
    printf("  4 proofs with a skipped nonce: the verifier accepts %d, the rescan %d\n", seen[0], seen[1]);
}

// Witnesses that break one rule and keep all others, as a forger would build them.
static void forgeries(const Proof &f) {
    auto run = [&](const char *name, const Payment &q, const Statement &st, const Circuit &c) {
        printf("  %-44s false equations %d, accepted %d\n", name, c.violated(), f.verify(st, f.prove(c, st), &q.table));
    };
    auto build = [](const Payment &q, const Statement &st) { return payment(st, &q.w, q.table, q.levels); };
    auto flip = [](Circuit &x, int b) { x.word[b / 128] ^= (u128)1 << b % 128; };
    auto set = [&](Circuit &x, int bit, int len, u64 v) {
        for (int i = 0; i < len; i++)
            if (x.bit(bit + i) != (v >> i & 1)) flip(x, bit + i);
    };
    auto rerun = [](Circuit &x, int g, int states = 2) { // recomputes committed states of call g from its input
        u64 a[25], *s = (u64 *)&x.word[x.calls[g].states];
        x.input_state(x.calls[g], a);
        for (int r = 0; r <= 9 * states; r++) {
            if (r == 9 || r == 18) memcpy(s + (r / 18) * 25, a, 200);
            keccak_round(a, r);
        }
    };
    auto output = [](const Circuit &x, int g) {
        Word2 o;
        Trace t = x.trace(g);
        memcpy(&o, &t.top[4], 32);
        return o;
    };
    auto replant = [](Payment &q, int n) { // the path and the row for the input as it now stands
        Input &i = q.w.in[n];
        Word2 cur = note(address(q.w.ak, i.nk), i.rho, i.v, 'c');
        for (int l = 0; l < q.levels; l++) i.node[l][i.digit[l]] = cur, cur = tree_node(i.node[l], l + 1);
        q.table.set(i.row, cur);
    };
    const Payment &p = f.p;
    const Statement honest = p.statement();
    const int NOTE = 1, NF = p.levels + 2, NF2 = 2 * NF + 1; // calls of the first input, and the second nullifier
    // One more nullifier for the same note: the witness changes, and the statement follows the call.
    auto again = [&](const char *name, const Payment &q, int g, const std::function<void(Circuit &)> &change) {
        Statement st = q.statement();
        Circuit x = build(q, st);
        change(x);
        rerun(x, g);
        st.nf[g == NF2] = output(x, g);
        Circuit y = build(q, st);
        y.word = x.word;
        run(name, q, st, y);
    };
    again("another nk under the note's pk", p, NF, [&](Circuit &x) {
        x.word[x.calls[0].in[2].word] ^= 1;
        rerun(x, 0);
    });
    for (int t : {0, 9})
        again("an index that is not the selector's", p, NF,
              [&](Circuit &x) { flip(x, x.calls[NF].in[2].pieces[0].bit + t); });
    for (int i = 1; i < 5; i++)
        for (int j = i + 1; j < 5; j++) {
            Payment q = p;
            Input &in = q.w.in[0];
            in.digit[3] = 0;
            in.node[3][i] = in.node[3][j];
            replant(q, 0);
            again("two equal siblings picked at one level", q, NF, [&](Circuit &x) {
                for (int k : {i, j}) flip(x, x.calls[NF].in[2].pieces[4].bit + k - 1);
            });
        }
    Payment q = p;
    q.make_dummy(5);
    again("a root off the table with the flag unset", q, NF2,
          [&](Circuit &x) { flip(x, x.calls[NF2].in[2].pieces.back().bit); });
    for (int half = 0; half < 2; half++) {
        int step = half ? p.table.side : 1, row = p.w.in[0].row;
        q = p;
        Word2 a = q.table.row(row), b = q.table.row(row ^ step), c = q.table.row(row ^ 2 * step);
        q.table.set(row ^ 3 * step, {a[0] ^ b[0] ^ c[0], a[1] ^ b[1] ^ c[1]});
        q.table.set(row, {});
        Circuit x = build(q, honest);
        for (int j = 0; j < 4; j++)
            flip(x, (half ? x.lookups[0].e2 : x.lookups[0].e1) + (row / step % p.table.side ^ j));
        run("three rows that add up to the root", q, honest, x);
        q = p;
        q.w.in[1].row = 0;
        q.table.set(0, {});
        q.make_dummy();
        x = build(q, q.statement());
        flip(x, half ? x.lookups[1].e2 : x.lookups[1].e1);
        run("a dummy that selects no row", q, q.statement(), x);
    }
    for (int states = 0; states < 2; states++) { // a larger value, joined to the true call's end at a meet
        q = p;
        q.w.in[0].v++;
        q.split();
        Circuit x = build(q, q.statement()), c = build(p, honest);
        std::copy_n(&c.word[c.calls[NOTE].states], 25, &x.word[c.calls[NOTE].states]);
        rerun(x, NOTE, states);
        run(states ? "a false meet after round 15" : "a false meet after round 6", q, q.statement(), x);
    }
    int accepted = 0, count = 0;
    for (int level = 0; level <= p.levels;
         level++) { // the path of a larger value, joined to the true path or the true row
        q = p;
        q.w.in[0].v++;
        q.split();
        replant(q, 0);
        q.table = p.table;
        std::copy(p.w.in[0].node.begin() + level, p.w.in[0].node.end(), q.w.in[0].node.begin() + level);
        Circuit x = build(q, q.statement());
        count += x.violated();
        accepted += f.verify(q.statement(), f.prove(x, q.statement()));
    }
    printf("  a larger value joined to the true path at each of %d places: %d false equations, %d accepted\n",
           p.levels + 1, count, accepted);
    Circuit c = build(p, honest);
    int adders = c.slots.size() - 3 * 57 - 56, in = c.slots[adders].bits[1], made = c.slots[adders + 57].bits[1];
    q = p;
    q.w.v_p++;
    Circuit x = build(q, q.statement());
    set(x, in, 57, p.w.in[0].v + p.w.in[1].v + 1);
    run("a carry into the sum of the inputs", q, q.statement(), x);
    x = build(q, q.statement());
    set(x, made, 57, p.w.v_p + p.w.v_c);
    run("a wrong sum of the outputs", q, q.statement(), x);
    q = p;
    q.w.in[0].v = 7;
    replant(q, 0);
    q.make_dummy();
    q.w.v_p = (1ull << 56) - 1;
    q.w.v_c = (1ull << 57) + 7 - q.fee - q.v_bal - q.w.v_p;
    run("a balance that holds modulo 2^57", q, q.statement(), build(q, q.statement()));
    q = p;
    q.w.in[0].v = q.w.in[1].v = (1ull << 56) - 1;
    replant(q, 0);
    replant(q, 1);
    q.fee += 1ull << 56;
    q.split();
    run("fee raised by 2^56, out of range", q, q.statement(), build(q, q.statement()));
    accepted = count = 0;
    for (Word2 Statement::*m :
         {&Statement::x, &Statement::y, &Statement::cm_p, &Statement::cm_c, &Statement::descriptor})
        for (int j = 0; j < 2; j++) {
            Statement st = honest;
            (st.*m)[j] ^= 1;
            x = build(p, st);
            x.word = c.word;
            accepted += f.verify(st, f.prove(x, st));
            count++;
        }
    for (int j = 0; j < 4; j++) {
        Statement st = honest;
        st.nf[j / 2][j % 2] ^= 1;
        accepted += f.verify(st, f.prove(build(p, st), st));
        count++;
    }
    printf("  %d public words changed before proving: %d accepted\n", count, accepted);
    accepted = 0;
    Bytes bytes = encode(honest, false);
    for (int e = 0; e < c.equations; e++) {
        x = c;
        x.add_constant(e, (u128)1 << 37 * e % 128);
        accepted += f.s.verify(x, bytes, f.s.prove(x, bytes, tag_key("test key")));
    }
    printf("  %d equations made false one at a time, by a constant: %d accepted\n", c.equations, accepted);
}

static bool blake3_vectors() { // keyed hashes of the bytes i mod 251, under the key of BLAKE3's test vectors
    struct {
        size_t n, at;
        u32 first;
    } want[] = {{0, 0, 0x92b2b756},       {64, 64, 0x93f77a21},  {65, 1020, 0x17e38089}, {1024, 1024, 0x2899a074},
                {1025, 1196, 0x260975d2}, {3073, 0, 0x68dede9b}, {31744, 0, 0xefa53b38}};
    Digest key;
    memcpy(&key, "whats the Elvish word for friend", 32);
    Bytes in(31744), out(1200);
    for (size_t i = 0; i < in.size(); i++) in[i] = i % 251;
    bool ok = true;
    for (auto &w : want) {
        hash(key, in.data(), w.n, out.data(), out.size());
        u32 x;
        memcpy(&x, &out[w.at], 4);
        ok &= __builtin_bswap32(x) == w.first;
    }
    return ok;
}

int main(int argc, char **) {
    mallopt(M_MMAP_THRESHOLD, 1 << 30);
    mallopt(M_TRIM_THRESHOLD, 1 << 30); // keep freed memory between proofs
    bool timing = argc > 1;
    int runs = timing ? 41 : 100;
    Tape tape{tag_key("test ledger")};
    u8 empty[4];
    shake128(nullptr, 0, empty, 4);
    if (!timing) printf("SHAKE128 test vector: %d\n", !memcmp(empty, "\x7f\x9c\x2b\xa4", 4));
    if (!timing) printf("Keyed BLAKE3 test vectors: %d\n", blake3_vectors());
    struct {
        const char *name;
        int side, levels;
        Shape shape;
    } cases[] = {
        {"SHAKE128", 512, 8, {16, 8, 13, 23, false}},
        {"SHAKE128, no table", 0, 16, {16, 8, 13, 23, false}},
    };
    for (auto &k : cases) {
        Payment p(k.side, k.levels, tape);
        Proof f(k.name, p, k.shape);
        Statement st = p.statement();
        vector<double> tp, tc, tv;
        double bytes = 0;
        int good = 0;
        for (int i = 0; i < runs; i++) {
            double t0 = now();
            Circuit c = payment(st, &p.w, p.table, p.levels);
            Bytes proof = f.prove(c, st, i);
            double t1 = now();
            good += !c.violated() && f.verify(st, proof, nullptr, true);
            double t2 = now();
            good -= !f.verify(st, proof);
            tp.push_back(t1 - t0);
            tc.push_back(t2 - t1);
            tv.push_back(now() - t2);
            bytes += proof.size();
        }
        if (timing) {
            printf("%-34s prove %5.1f ms, checks %5.1f ms, verify %5.2f ms\n", k.name, median(tp), median(tc),
                   median(tv));
            continue;
        }
        Circuit c = payment(st, nullptr, p.table, p.levels);
        Front front(c, true);
        printf("%s\n  %zu calls, %zu slots of glue, %zu witness bits, array of %d, front of %d elements, blocks",
               k.name, c.calls.size(), c.slots.size(), 128 * c.word.size(), front.entries, front.messages());
        for (int l = LAYERS; l--;) printf(" %d", front.products(l));
        const Opening &o = f.s.opening;
        printf("\n  n = 2^%d, k1 = %d, k2 = %d, q = %d, %d samples, %d rows: accepted %d/%d, mean size %.0f bytes\n",
               o.s.lg_columns, o.s.k1, o.s.k2, o.s.q, o.s.samples, o.rows, good, runs, bytes / runs);
        if (k.side)
            tests(f, tape), forgeries(f);
        else {
            Statement x = st;
            x.anchor[1] ^= 1;
            printf("  accepted with another anchor: %d\n",
                   f.verify(x, f.prove(payment(x, &p.w, p.table, p.levels), x)));
        }
    }
    Word2 sk, b[2];
    tape.fill(&sk, 32);
    tape.fill(&b[1], 32);
    b[0] = h(&sk, 32, {'a'});
    Word2 x = b[1], y = h(b, 64, {'r'});
    Bytes message((u8 *)&x, (u8 *)(&x + 1)); // x, y and then the signed message
    message.insert(message.end(), (u8 *)&y, (u8 *)(&y + 1));
    message.resize(264, 7);
    Shape shape{24, 4, 16, 16, false, 5, 12, 20, 14};
    const char *name = "Device's signature on SHAKE128, n = 2^14";
    System s(device(x, y, nullptr), true, shape, Proof::label(name, shape, {}));
    vector<double> tp, tc, tv;
    double bytes = 0;
    int good = 0;
    Bytes proof;
    for (int i = 0; i < runs; i++) {
        double t0 = now();
        proof = s.prove(device(x, y, &sk), message, tag_key("test key", i));
        double t1 = now();
        good += s.verify(device(x, y, nullptr), message, proof, true);
        double t2 = now();
        good -= !s.verify(device(x, y, nullptr), message, proof);
        tp.push_back(t1 - t0);
        tc.push_back(t2 - t1);
        tv.push_back(now() - t2);
        bytes += proof.size();
    }
    if (timing) {
        printf("%-34s prove %5.1f ms, checks %5.1f ms, verify %5.2f ms\n", name, median(tp), median(tc), median(tv));
        return 0;
    }
    Circuit blank = device(x, y, nullptr);
    Front front(blank, true);
    printf(
        "%s\n  2 calls, array of %d, front of %d elements\n  n = 2^14, k1 = %d, k2 = %d, q = %d, %d samples, %d rows: accepted %d/%d, mean size %.0f bytes\n",
        name, front.entries, front.messages(), shape.k1, shape.k2, shape.q, shape.samples, s.opening.rows, good, runs,
        bytes / runs);
    message.back() ^= 1;
    printf("  accepted: %d under another message, ", s.verify(device(x, y, nullptr), message, proof));
    sk[0] ^= 1;
    printf("%d with another signing key\n",
           s.verify(device(x, y, nullptr), message, s.prove(device(x, y, &sk), message, tag_key("test key"))));
    for (bool hash_first : {false, true}) { // the second format sends h and z whole, and checks them last
        shape.hash_first = hash_first;
        System t(blank, true, shape, s.type);
        if (hash_first)
            printf("The same with h and z sent whole\n  accepted: %d with another signing key\n",
                   t.verify(blank, message, t.prove(device(x, y, &sk), message, tag_key("test key"))));
        Word2 right = {sk[0] ^ 1, sk[1]};
        opening_tests(
            t.opening, message.size() + 16 * front.messages(),
            [&](Shape other, int fresh) {
                return System(blank, true, other, s.type)
                    .prove(device(x, y, &right), message, tag_key("test key", fresh));
            },
            [&](const Bytes &p) { return t.verify(blank, message, p); });
        if (!hash_first) continue;
        Transcript::answer = [&](int at, void *c) {
            if (at == 3)
                for (int i = 0; i < shape.q; i++) ((u16 *)c)[i] = 2 * i + 1;
        };
        proof = t.prove(device(x, y, &right), message,
                        tag_key("test key")); // with the points held fixed, only the last check sees z
        int at = proof.size() - 4 - 4 * t.opening.d;
        proof[at] ^= 1;
        t.opening.s.grind_points = 0;
        int ok = t.verify(blank, message, proof);
        proof[at] ^= 1;
        printf("  with the points held fixed, accepted: %d with another response, %d with the true one\n", ok,
               t.verify(blank, message, proof));
        Transcript::answer = nullptr;
    }
}
