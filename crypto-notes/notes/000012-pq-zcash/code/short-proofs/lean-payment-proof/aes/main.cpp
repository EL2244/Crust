// Tests and sizes of the proofs on AES and Groestl's P. With the argument "time", median times instead.
#include <malloc.h>
#include <chrono>
#include <cstdio>
#include <string>
#include "../lib/opening_tests.h"
#include "payment.h"
#include "proof.h"
using namespace lp;
using namespace lp::aes;

static std::string hex(const Bytes &b) {
    std::string s;
    char t[3];
    for (u8 x : b) snprintf(t, 3, "%02x", x), s += t;
    return s;
}
static double now() {
    return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
static double median(vector<double> v) {
    std::sort(v.begin(), v.end());
    return v[v.size() / 2];
}
static const Digest SECRET = tag_key("test key");

static void vectors() {
    Bytes key(32), pt(16);
    for (int i = 0; i < 32; i++) key[i] = i;
    for (int i = 0; i < 16; i++) pt[i] = 0x11 * i;
    const char *want[2] = {"69c4e0d86a7b0430d8cdb78070b4c55a",
                           "8ea2b7ca516745bfeafc49904b496089"}; // FIPS 197, Appendix C
    for (int w = 1; w <= 2; w++) {
        Function f;
        Nodes k = f.c.free(16 * w), x = f.c.free(16);
        f.out = f.c.encrypt(f.c.expand_key(k), x);
        f.c.finish(f.out);
        printf("AES-%d test vector: circuit %d, AES-NI %d\n", 128 * w,
               hex(f(cat({part(key, 0, 16 * w), pt}))) == want[w - 1],
               hex(encrypt(part(key, 0, 16 * w), pt)) == want[w - 1]);
    }
    Function g; // Groestl-256 of the empty string: one compression, then Omega
    Nodes h = g.c.free(64), m = g.c.free(64);
    g.out = g.c.sum(g.c.sum(g.c.groestl(g.c.sum(h, m)), g.c.groestl(m, true)), h);
    g.c.finish(g.out);
    Bytes in(128);
    in[62] = 1;
    in[64] = 0x80;
    in[127] = 1;
    printf("Groestl-256 test vector: %d\n",
           hex(omega(g(in))) == "1a52d11d550039be16107f9c58db9ebcc417f16f736adb2502567119f0083467");
    int bad = 0;
    const Byte &b = bytes();
    for (int x = 0; x < 256; x++)
        for (int y = 0; y < 256; y++) bad += (b.left[x] * b.image[y] == b.image[x] + b.right[y]) != (y == b.inv[x]);
    printf("Lemma (gate), pairs (x, y) on which the packed equation is wrong: %d of 65536\n", bad);
}

struct Case {
    const System &s;
    const Table &f;
    Bytes statement, witness, message;
};
static void measure(const char *name, const Case &k, bool timing, int runs) {
    const System &s = k.s;
    Layout y(s.c);
    vector<double> tp, tc, tv;
    double bytes = 0;
    int good = 0;
    for (int i = 0; i < runs; i++) {
        double t0 = now();
        Bytes w = k.witness, v = s.c.evaluate(w, k.statement, true);
        Bytes proof = s.prove(k.f, k.statement, k.message, w, v, SECRET, i);
        double t1 = now();
        good += !violations(s.c, k.f, w, v) && s.verify(k.f, k.statement, k.message, proof, true);
        double t2 = now();
        good -= !s.verify(k.f, k.statement, k.message, proof);
        tp.push_back(t1 - t0);
        tc.push_back(t2 - t1);
        tv.push_back(now() - t2);
        bytes += proof.size();
    }
    if (timing) {
        printf("%-34s prove %5.1f ms, checks %5.1f ms, verify %5.2f ms\n", name, median(tp), median(tc), median(tv));
        return;
    }
    printf("%s\n  %zu S-boxes, %d slots, m = %d, %d witness bits, array of %d, front of %d elements\n", name,
           s.c.boxes.size(), s.c.box_slot(s.c.boxes.size()) + 1, y.m, 8 * s.c.committed, y.size, y.messages());
    printf("  n = 2^%d, k1 = %d, k2 = %d, q = %d, %d samples, %d rows: accepted %d/%d, mean size %.0f bytes\n",
           s.o.s.lg_columns, s.o.s.k1, s.o.s.k2, s.o.s.q, s.o.s.samples, s.o.rows, good, runs, bytes / runs);
}
// Proves with a changed witness, without the prover's check, and prints the false equations and the verdict.
static void cheat(const char *name, const System &s, const Table &f, const Bytes &st, Bytes w, int except = 0) {
    Bytes v = s.c.evaluate(w, st, true, except);
    printf("  %-58s false equations %d, accepted %d\n", name, violations(s.c, f, w, v),
           s.verify(f, st, {}, s.prove(f, st, {}, w, v, SECRET, 0)));
}
static void altered(const Case &k, Tape &tape) {
    Bytes w = k.witness, v = k.s.c.evaluate(w, k.statement, true),
          proof = k.s.prove(k.f, k.statement, k.message, w, v, SECRET, 0);
    int a = 0, b = 0;
    u32 r[2];
    for (int i = 0; i < 300; i++) {
        Bytes p = proof;
        tape.fill(r, 8);
        p[r[0] % p.size()] ^= 1 << r[1] % 8;
        a += k.s.verify(k.f, k.statement, k.message, p);
    }
    for (size_t i = 0; i < k.statement.size(); i += 5) {
        Bytes s = k.statement;
        s[i] ^= 1 << i % 8;
        b += k.s.verify(k.f, s, k.message, proof);
    }
    Bytes shorter(proof.begin(), proof.end() - 1), longer = cat({proof, {0}});
    printf(
        "  accepted: %d of 300 proofs with a flipped bit, %d of %zu changed statements, %d shortened, %d lengthened, %d under another message\n",
        a, b, (k.statement.size() + 4) / 5, k.s.verify(k.f, k.statement, k.message, shorter),
        k.s.verify(k.f, k.statement, k.message, longer), k.s.verify(k.f, k.statement, cat({k.message, {1}}), proof));
    int seen[2] = {};
    for (int search = 0; search < 4; search++) {
        Transcript::skip = search;
        proof = k.s.prove(k.f, k.statement, k.message, w, v, SECRET, 0);
        for (int rescan = 0; rescan < 2; rescan++)
            seen[rescan] += k.s.verify(k.f, k.statement, k.message, proof, rescan);
    }
    printf("  4 proofs with a skipped nonce: the verifier accepts %d, the rescan %d\n", seen[0], seen[1]);
}
static void cheats(const System &s, const Payment &p, Tape &tape) {
    auto with = [&](const char *name, const std::function<void(Payment &)> &change) {
        Payment q = p;
        change(q);
        cheat(name, s, p.table, q.statement(), q.witness());
    };
    with("honest", [](Payment &) {});
    with("honest, second input a dummy", [&](Payment &q) { q.make_dummy(tape); });
    with("honest, fee moved up to the cap", [](Payment &q) {
        q.fee = q.cap;
        q.split();
    });
    with("fee above the cap", [](Payment &q) {
        q.fee = q.cap + 1;
        q.split();
    });
    with("one more unit to the payee", [](Payment &q) { q.v_p++; });
    with("outputs of 2^56 - 1 each", [](Payment &q) { q.v_p = q.v_c = (1ull << 56) - 1; });
    with("v_bal raised by 2^57, out of range", [](Payment &q) { q.v_bal += 1ull << 57; });
    with("v_bal below 0, out of range", [](Payment &q) {
        q.v_bal = -5;
        q.split();
    });
    with("input with a larger value", [](Payment &q) {
        q.in[0].v++;
        q.split();
    });
    with("dummy with a value", [&](Payment &q) {
        q.make_dummy(tape);
        q.in[1].v = 5;
        q.split();
    });
    with("first input marked as a dummy", [&](Payment &q) {
        q.in[0].dummy = true;
        q.in[0].v = 0;
        q.split();
    });
    with("another nullifier key", [](Payment &q) { q.in[0].nk[0] ^= 1; });
    with("another authorizing key", [](Payment &q) { q.ak[0] ^= 1; });
    with("another position in the tree", [](Payment &q) { q.in[0].leaf ^= 1; });
    with("another row of the table", [](Payment &q) { q.in[0].row ^= 1; });
    with("another sibling", [](Payment &q) { q.in[1].sibling[7][0] ^= 1; });
    if (p.cipher) with("another salt for the chunk", [](Payment &q) { q.in[0].salts[0][20] ^= 1; });
    if (p.cipher) with("another salt for the group", [](Payment &q) { q.in[0].salts[1][3] ^= 1; });
    Bytes st = p.statement(), w = p.witness();
    auto &l = s.c.lookups[0];
    for (int e : {l.e1, l.e2}) { // three entries, or none, with the index unchanged
        Bytes x = w;
        int i = e == l.e1 ? p.in[0].row % p.side : p.in[0].row / p.side;
        for (int j : {i, i ^ 1, i ^ 2, i ^ 3}) x[(e + j) / 8] ^= 1 << j % 8;
        cheat("selector with three entries", s, p.table, st, x);
        x = w;
        x[(e + i) / 8] ^= 1 << i % 8;
        cheat("selector with no entry", s, p.table, st, x);
    }
    Bytes solved = w, v = s.c.evaluate(solved, st, true);
    for (int zero = 0; zero < 2; zero++) { // one wrong S-box in the last hashes, whose public outputs are then adjusted
        int n = 0;
        for (int b : s.c.boxes)
            if ((v[b] == 0) == zero) n = b;
        Bytes x = solved, t = st;
        x[s.c.nodes[n].index] = zero;
        Bytes u = s.c.evaluate(x, t, true, n);
        for (auto &f : s.c.linear)
            if (f.size() == 32 && s.c.nodes[f[16].node].op == Circuit::PUBLIC)
                for (int i = 0; i < 16; i++) t[s.c.nodes[f[16 + i].node].index] = u[f[i].node];
        cheat(zero ? "S-box with input 0 and result 1" : "S-box with a nonzero input and result 0", s, p.table, t, x,
              n);
    }
    int accepted = 0, unread = 0;
    for (int i = 0; i < 40; i++) {
        Bytes x = solved;
        u32 r;
        tape.fill(&r, 4);
        r %= 8 * (i < 20 ? w.size() : s.c.committed);
        x[r / 8] ^= 1 << r % 8;
        Bytes u = s.c.evaluate(x, st, false);
        bool ok = s.verify(p.table, st, {}, s.prove(p.table, st, {}, x, u, SECRET, 0)),
             still = !violations(s.c, p.table, x, u);
        accepted += ok && !still;
        unread += still;
    }
    printf("  40 flipped witness bits: %d leave a witness, and %d of the others are accepted\n", unread, accepted);
    Table other = p.table;
    other.words[5] += ONE;
    System t = s;
    t.start = hash(s.start, "other", 5);
    Bytes proof = s.prove(p.table, st, {}, solved, v, SECRET, 0);
    printf("  accepted against another table: %d with its label, %d with the old label\n",
           t.verify(other, st, {}, proof), s.verify(other, st, {}, proof));
}

// Witnesses that break one rule and keep all others, as a forger would build them.
static void forgeries(const System &s, const Payment &p) {
    Tape tape{tag_key("test forgeries")};
    const Bytes st = p.statement(), w = p.witness();
    const int TAIL = 156, position = 16 + 32 + 24,
              value = position + p.depth / 8 + 1; // the outputs and sums end the witness
    Payment q = p;
    q.in[0].v++;
    q.split();
    Bytes x = w, y = q.witness();
    int accepted = 0, count = 0;
    for (int level = 0; level < p.depth; level++) { // the path of a larger value, joined to the true path
        memcpy(x.data(), y.data(), value + 7 + (p.cipher ? 32 * (level + 1 + (level >= CHUNK)) : 64 * level));
        memcpy(&x[x.size() - TAIL], &y[y.size() - TAIL], TAIL);
        Bytes z = x, t = q.statement(), v = s.c.evaluate(z, t, true);
        count += violations(s.c, p.table, z, v);
        accepted += s.verify(p.table, t, {}, s.prove(p.table, t, {}, z, v, SECRET, 0));
    }
    printf("  a larger value joined to the true path at each of %d levels: %d false equations, %d accepted\n", p.depth,
           count, accepted);
    for (int k = 0; k < p.table.width; k++) {
        Table t = p.table;
        t.at(p.in[0].row, k) += ONE;
        cheat("another word in the row", s, t, st, w);
    }
    for (int level : {0, p.cipher ? CHUNK : p.depth - 1}) {
        q = p;
        q.in[0].leaf ^= 1ull << level;
        x = w;
        x[position + level / 8] ^= 1 << level % 8;
        cheat("another direction under the true path", s, p.table, q.statement(), x);
    }
    q = p;
    q.make_dummy(tape);
    q.in[1].v = 5;
    q.split();
    x = q.witness();
    q.in[1].dummy = false;
    int second = 16 + (w.size() - 16 - TAIL - (p.cipher ? 16 : 32)) / 2;
    x[second + 56 + p.depth / 8] ^= 1 << p.depth % 8;
    cheat("a root off the table with the flag unset", s, p.table, q.statement(), x);
    for (int half = 0; half < 2; half++) {
        int step = half ? p.side : 1, row = p.in[0].row, e = half ? s.c.lookups[0].e2 : s.c.lookups[0].e1;
        Table t = p.table;
        for (int k = 0; k < t.width; k++)
            t.at(row ^ 3 * step, k) = t.at(row, k) + t.at(row ^ step, k) + t.at(row ^ 2 * step, k), t.at(row, k) = L();
        x = w;
        for (int j = 0; j < 4; j++) {
            int i = e + (row / step % p.side ^ j);
            x[i / 8] ^= 1 << i % 8;
        }
        cheat("three rows that add up to the root", s, t, st, x);
        if (p.cipher) continue;
        q = p;
        q.in[1].row = 0;
        q.make_dummy(tape);
        for (int k = 0; k < q.table.width; k++) q.table.at(0, k) = L();
        x = q.witness();
        x[(half ? s.c.lookups[1].e2 : s.c.lookups[1].e1) / 8] ^= 1;
        cheat("a dummy that selects no row", s, q.table, q.statement(), x);
    }
    q = p;
    q.v_p++;
    for (int sum = 0; sum < 2; sum++) {
        x = q.witness();
        memcpy(&x[x.size() - 16 + 8 * sum], number(sum ? p.v_p + p.v_c : p.in[0].v + p.in[1].v + 1, 8).data(), 8);
        cheat(sum ? "a wrong sum of the outputs" : "a carry into the sum of the inputs", s, p.table, q.statement(), x);
    }
    q = p;
    q.make_dummy(tape);
    q.v_bal = q.in[0].v;
    q.v_p = (1ull << 56) - 1;
    q.v_c = (1ull << 57) - q.fee - q.v_p;
    cheat("a balance that holds modulo 2^57", s, p.table, q.statement(), q.witness());
    accepted = count = 0;
    for (int i = 0; i < 192; i += 16, count++) {
        Bytes t = st, z = w, v;
        t[i] ^= 1;
        v = s.c.evaluate(z, t, true);
        accepted += s.verify(p.table, t, {}, s.prove(p.table, t, {}, z, v, SECRET, 0));
    }
    printf("  %d public words changed before proving: %d accepted\n", count, accepted);
    System t = s;
    int one = t.c.constant(0, 1);
    t.c.place.push_back(t.c.scratch++);
    x = w;
    y = t.c.evaluate(x, st, true);
    accepted = 0;
    for (size_t e = 0; e < t.c.linear.size(); e++) {
        t.c.linear[e].push_back({one, 1, int(37 * e % 128)});
        accepted += t.verify(p.table, st, {}, t.prove(p.table, st, {}, x, y, SECRET, 0));
        t.c.linear[e].pop_back();
    }
    printf("  %zu equations made false one at a time, by a constant: %d accepted, and with none false %d\n",
           t.c.linear.size(), accepted, t.verify(p.table, st, {}, t.prove(p.table, st, {}, x, y, SECRET, 0)));
    Bytes longer = cat({st, {0}});
    printf("  accepted with a byte after the statement: %d\n",
           s.verify(p.table, longer, {}, s.prove(p.table, longer, {}, x, y, SECRET, 0)));
}

int main(int argc, char **argv) {
    mallopt(M_MMAP_THRESHOLD, 1 << 30);
    mallopt(M_TRIM_THRESHOLD, 1 << 30); // keep freed memory between proofs
    bool timing = argc > 1;
    int runs = timing ? 41 : 100;
    Tape tape{tag_key("test ledger")};
    if (!timing) vectors();
    struct {
        const char *name;
        Tree tree;
        Shape shape;
        bool test;
    } payments[] = {
        {"Omega nodes", {false, 6, 512}, {16, 13, 14, 33, false}, true},
        {"Cipher nodes", {true, 6, 512}, {16, 8, 13, 23, false}, true},
        {"Cipher nodes, table of 2^14 rows", {true, 10, 128}, {16, 8, 13, 23, false}, false},
        {"Cipher nodes, no table", {true, 24, 0}, {16, 13, 14, 33, false}, false},
    };
    for (auto &v : payments) {
        Payment p(v.tree, tape);
        System s(v.name, payment_circuit(v.tree), v.shape);
        s.set_table(p.table);
        s.in_range = payment_in_range;
        Case k{s, p.table, p.statement(), p.witness()};
        measure(v.name, k, timing, runs);
        if (v.test && !timing) cheats(s, p, tape), altered(k, tape), forgeries(s, p);
        if (v.tree.side || timing) continue;
        for (int w = 0; w < 3; w++) {
            Bytes t = k.statement;
            t[t.size() - 1 - 16 * w] ^= 1;
            cheat("another word of the anchor", s, p.table, t, k.witness);
        }
    }
    struct {
        const char *name;
        Shape shape;
    } devices[] = {
        {"Device's signature, n = 2^12", {32, 4, 24, 15, false, 6, 12, 20, 12}},
        {"Device's signature, n = 2^14", {24, 4, 16, 16, false, 5, 12, 20, 14}},
    };
    for (auto &v : devices) {
        System s(v.name, device_circuit(), v.shape, 16);
        Table none;
        Bytes sk(16), x(16);
        tape.fill(sk.data(), 16);
        tape.fill(x.data(), 16);
        Case k{s, none, cat({x, encrypt(encrypt(sk, Bytes(16)), x)}), sk, Bytes(200, 7)};
        measure(v.name, k, timing, runs);
        if (timing) continue;
        altered(k, tape);
        Bytes w = sk, values = s.c.evaluate(w, k.statement, true);
        opening_tests(
            s.o, k.statement.size() + k.message.size() + 16 * Layout(s.c).messages(),
            [&](Shape other, int fresh) {
                System t = s;
                t.o.s = other;
                return t.prove(none, k.statement, k.message, w, values, SECRET, fresh);
            },
            [&](const Bytes &p) { return s.verify(none, k.statement, k.message, p); });
        sk[0] ^= 1;
        cheat("another signing key", s, none, k.statement, sk);
    }
}
