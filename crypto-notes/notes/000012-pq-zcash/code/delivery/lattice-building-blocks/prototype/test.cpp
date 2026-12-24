// Honest runs of the three cores, and planted faults that must be refused.
#include <cmath>
#include <cstdio>
#include "clue.h"

static int failures = 0;
static Stream rng = Oracle(DOMAIN("tests")).stream();
static void expect(bool ok, const char *what, const char *note = nullptr) {
    printf("  %s %s%s%s%s\n", ok ? "ok  " : "FAIL", what, note ? " (" : "", note ? note : "", note ? ")" : "");
    failures += !ok;
}
static void refused(const char *why, const char *what) { expect(why, what, why); }
static void refused(const char *why, const char *what, const char *by) { expect(why && !strcmp(why, by), what, why); }
template <class T> T draw() { T x; rng.read(&x, sizeof x); return x; }
static Seed seed() { Seed k = draw<Seed>(); for (u8 &x : k) x &= 127; return k; }
static void bump(u32 &x, int by) { x = add(x, lift(by)); }
typedef std::function<void(Argument &, Batch &)> Tamper;

static void arithmetic() {
    puts("Arithmetic");
    Poly a, b, c, d[4]; rng.uniform(a.data(), D); rng.uniform(b.data(), D);
    ring_mul(c.data(), a.data(), multiplier(b.data()));
    bool ok = true;
    for (int m = 0; m < D; m += 31) { u32 s = 0; for (int i = 0; i < D; i++) s = add(s, mul(a[i], coefficient(b.data(), m - i))); ok &= s == c[m]; }
    expect(ok, "ring products agree with the schoolbook product");
    for (const Split *s : {&SPLIT2, &SPLIT3}) {
        u32 *out[4] = {d[0].data(), d[1].data(), d[2].data(), d[3].data()}, stop = sub(Q - 1, s->offset);
        for (int m = 0; m < 64; m++) a[m] = add(stop, lift(m < 32 ? m + 1 : 31 - m));
        ok = s->apply(a.data(), out);
        for (int m = 0; m < D; m++) {
            u32 v = 0;
            for (int t = 0; t <= s->l; t++) { int x = centered(d[t][m]); ok &= x >= -(int)s->beta[t] / 2 && x < (int)s->beta[t] / 2; v = add(v, mul(d[t][m], s->g[t])); }
            ok &= v == a[m];
        }
        a[7] = stop;
        expect(ok && !s->apply(a.data(), out), s == &SPLIT2 ? "a split in two recombines, stays in range and reports its stop word" : "so does a split in three");
    }
    for (const Shape *S : {&FLOW_SHAPE, &CLUE_SHAPE}) {   // the first packing identity, from the formula for z_i
        int N = S->N, l = S->l; std::vector<int> k(N, 1);
        for (int j = 1; j < N; j++) while (k[j] * (1 + 2 * S->C) % (2 * D) != k[j - 1]) k[j] += 2;
        Buf<u32> v(N * D), zero(N * D), x(4 * N * D); u32 *dg[4] = {x.p, x.p + N * D, x.p + 2 * N * D, x.p + 3 * N * D};
        Poly U, one = {1}, t, z, sum, inner;
        rng.uniform(v.p, v.n); zero.zero();
        ok = S->pack(v.p, multiplier(one.data()), zero.p, dg, U.data());
        for (int i : {0, 1, N / 2 + 3, N - 1}) {
            rotate(sum.data(), U.data(), -i); inner.fill(0);
            for (int s = 0; s <= l; s++) {
                z.fill(0);
                for (int j = 1; j < N; j++) { rotate(t.data(), dg[s] + j * D, -i * k[j - 1] % (2 * D)); padd(z.data(), z.data(), t.data()); }
                if (s) { ring_mul(t.data(), z.data(), multiplier(S->w[s - 1].data())); padd(sum.data(), sum.data(), t.data()); }
                pscale(z.data(), z.data(), toM(S->split.g[s])); padd(inner.data(), inner.data(), z.data());
            }
            automorphism(t.data(), inner.data(), k[1]); padd(sum.data(), sum.data(), t.data());
            ok &= !memcmp(sum.data(), v.p + i * D, 4 * D);
        }
        expect(ok, S == &FLOW_SHAPE ? "Pack meets the first packing identity on the flow's shape" : "and on the clue's shape");
    }
    auto after = [](std::function<void(Channel &)> f) { Channel c; f(c); return c.round().element(); };
    auto counts = [&](int x) { return after([&](Channel &c) { std::vector<u32> w(64, toM(x)); w[0] = toM(1 - x); Range r{w.data(), 6, 0, 2}; r.send_histogram(c); }); };
    expect(counts(0) != counts(1), "a histogram moves the next challenge");
    expect(after([](Channel &c) { E e = ONE; c.send(e); }) != after([](Channel &c) { E e = ZERO; c.send(e); })
           && after([](Channel &c) { Digest e = {1}; c.send(e); }) != after([](Channel &c) { Digest e = {}; c.send(e); }), "so do a field element and a root");
    auto later = [](E e) { Channel c; c.send(e); c.round(); return c.round().element(); };
    expect(later(ONE) != later(ZERO), "and they move the challenges of later rounds");
    TreeKeys k0(Digest{}), k1(Digest{1});
    expect(k0.leaf != k1.leaf && k0.node != k1.node && k0.leaf != k0.node, "the keys of a tree depend on the state");
    auto start = [](Scheme s, int n, int m) { Params p(s, n, m); Argument a(p, Bytes{}); Batch b; try { a.commit_tickets(b); } catch (Reject) {} return a.ch.state; };
    expect(start(FINISH_SIGN, 2048, 1) != start(SIGN_FINISH, 2048, 1) && start(CLUE, 2048, 1) != start(CLUE, 4096, 1) && start(CLUE, 2048, 1) != start(CLUE, 2048, 2),
           "the first state depends on the scheme, the number of slots and the number of colors");
    auto reading = [](std::function<void(Channel &)> write, std::function<void(Channel &)> read) -> const char * {
        Channel w; write(w); w.finish(); Channel r(w.buf);
        try { read(r); } catch (Reject x) { return x.why; }
        return nullptr;
    };
    refused(reading([](Channel &c) { c.raw(Q, 31); }, [](Channel &c) { c.raw_word(0); }), "a word of the argument is not canonical");
    refused(reading([](Channel &c) { c.raw(31, 27); c.raw(2, 5); c.raw(0, 2); c.raw(3, 2); }, [](Channel &c) { Range r{nullptr, 6, 0, 2}; r.send_histogram(c); }),
            "a histogram does not add up to the size of its table");
    double sum = 0; int n = 200000;
    for (int i = 0; i < n; i++) { double x = wide_gaussian(rng); sum += x * x; }
    printf("  deviation of %d draws of the finish noise: %.0f\n", n, sqrt(sum / n));
}

// The product of slot i < 64 again, from the prover's z_i and a second key, with all that depends on it.
static void remake(Argument &a, Batch &b, int i, const u32 *key) {
    u32 *P = &a.product[32 * i], *H = &a.high[32 * i]; Poly zeta = a.salted->zeta(0);
    memset(P, 0, 128); memset(H, 0, 128);
    a.S.bracket(a.ticket[1].p + i * D, a.z[0].p + i * D, P, H); a.S.bracket(key, a.z[1].p + i * D, P, H);
    for (int m = 32 * i; m < 32 * i + 32; m++) {
        u32 v = add(a.product[m], zeta[m]); a.bar[m] = v / STEP;
        a.table[3][m] = lift((int)(v / STEP) - 512); a.table[4][m] = lift((int)(v % 1536) - 768); a.table[5][m] = lift((int)(v % STEP / 1536) - 640);
    }
    a.fingerprints(a.salted->forms, b.f, {});
}

static void finish_then_sign() {
    puts("Finish-then-sign, 256 slots");
    using namespace fts;
    int n = 256, real = 48;
    std::vector<Wallet> w; for (int j = 0; j < 2; j++) w.emplace_back(draw<Digest>());
    std::vector<Sender> s(n); std::vector<Ticket> t;
    for (int i = 0; i < n; i++) {
        s[i].ad = draw<Digest>();
        if (i % 5 == 0 && real-- > 0) { s[i].a = w[i & 1].address(draw<Half>()); s[i].k = seed(); s[i].value = i; s[i].start(w[i & 1].entry[s[i].a.dv[0] & 7]); }
        else s[i].start_filler(rng);
        t.push_back(s[i].x.T);
    }
    // Slot 1 has a seed out of range. Slot 2 uses the key of group 0 for an address of group 3.
    for (int i : {1, 2}) {
        Half dv = draw<Half>(); dv[0] = 3;
        s[i].filler = false; s[i].a = w[0].address(dv); s[i].k = seed(); s[i].value = i;
        if (i == 1) s[i].k[0] = 130;
        rebuild(w[0].entry[i == 1 ? 3 : 0], w[0].bm[i == 1 ? 3 : 0], s[i].a, s[i].k, s[i].ad, s[i].x); t[i] = s[i].x.T;
    }
    std::vector<u32> bar, other;
    Batch b = aggregate(t, bar);
    Record r(n, b);
    expect(!r.refused, "the honest record passes the record test");
    Decoder d0(w[0], *r.s), d1(w[1], *r.s);
    int paid = 0, found = 0, wrong = 0, disclosed = 0; double sq = 0;
    std::vector<Output> out(n);
    for (int i = 0; i < n; i++) {
        Words x; memcpy(x.data(), &bar[32 * i], 128);
        out[i] = *s[i].finish(r, x);
        RecordView v = r.view(i);
        if (i % 64 == 0) { d0.record(v); d1.record(v); }
        auto a = dec(d0, r, v, out[i]), c = dec(d1, r, v, out[i]);
        if (s[i].filler || i == 1 || i == 2) { wrong += a || c; continue; }
        paid++; found += (i & 1 ? c : a) == s[i].k; wrong += (i & 1 ? a : c).has_value();
        disclosed += disclosure(s[i].a.fp, s[i].a, w[i & 1].entry[s[i].a.dv[0] & 7], s[i].k, r, out[i]);
        Decoder &d = i & 1 ? d1 : d0; int g = s[i].a.dv[0] & 7;
        for (int c = 0; c < 32; c++) {
            double e = centered(sub(sub(add(out[i].y[c] * STEP, v.zeta[32 * (i % 64) + c]), add(sub(d.sU[g][64 * c + i % 64], d.eta[8 * (i % 64) + g][c]), v.dither[32 * (i % 64) + c])), DELTA * s[i].k[c]));
            sq += e * e;
        }
    }
    expect(found == paid && disclosed == paid && !wrong, "every payment is read by its payee alone, and its disclosure passes");
    printf("  deviation of the decoding error, with both roundings: %.0f (margin %u)\n", sqrt(sq / (32 * paid)), 4 * STEP);
    const Sender &p = s[10]; const Entry &en = w[0].entry[p.a.dv[0] & 7];
    RecordView v = r.view(10); d0.record(v);
    auto remade = [&](int by) { Output o = out[10]; o.y[3] += by; o.note = Note::make(note_key(p.k, o, p.a), p.value, p.a.pk, p.ad); return o; };
    Output o = remade(out[10].y[3] ? -1 : 1);
    expect(d0.decode(v, 10, o.y, p.a.dv[0] & 7) == p.k && !dec(d0, r, v, o), "a finish moved one step still decodes, and is refused");
    expect(!disclosure(p.a.fp, p.a, en, p.k, r, o), "D5: so is its disclosure");
    o = remade(1024);
    expect(!dec(d0, r, v, o) && !disclosure(p.a.fp, p.a, en, p.k, r, o), "D5: a finish with an entry of 1024 or more is refused");
    o = out[10]; o.dx[5] ^= 1;
    expect(!disclosure(p.a.fp, p.a, en, p.k, r, o), "D5: a disclosure whose dx masks another diversifier is refused");
    expect(!disclosure(s[20].a.fp, p.a, en, p.k, r, out[10]), "D5: a disclosure under a fingerprint that was not shown is refused");
    expect(!disclosure(s[1].a.fp, s[1].a, w[0].entry[3], s[1].k, r, out[1]), "D5: a disclosure of a seed out of range is refused");
    expect(!disclosure(s[2].a.fp, s[2].a, w[0].entry[0], s[2].k, r, out[2]), "D5: a disclosure with the entry of another group is refused");
    o = out[10]; o.id[0] ^= 1; o.note = Note::make(note_key(p.k, o, p.a), p.value, p.a.pk, p.ad);
    expect(!dec(d0, r, v, o), "an output that names another record is refused");
    o = out[10]; o.note.cm[0] ^= 1;
    expect(!disclosure(p.a.fp, p.a, en, p.k, r, o), "D5: a disclosure whose note does not open is refused");
    o.note = Note::make(note_key(p.k, o, p.a), 1ull << 51, p.a.pk, p.ad);
    expect(!disclosure(p.a.fp, p.a, en, p.k, r, o), "D5: so is a value of 2^51");
    {   // Move the dither so that omega has its stop word.
        RecordView u = r.view(10); Words om; omega(p.x, u, 10, p.k, nullptr, om);
        u.dither[320] = add(u.dither[320], sub(Q - 1, om[0])); om[0] = Q - 1;
        o = out[10]; o.y = high_less(om, &bar[320]); o.note = Note::make(note_key(p.k, o, p.a), p.value, p.a.pk, p.ad);
        expect(!check(p.a, en, multiplier(en.b.data()), p.k, r, u, o), "Check refuses a stop word in omega");
    }
    Sender x = p; x.a.fp[0] ^= 1;
    expect(!x.start(en), "D4: an address with a false fingerprint is refused");
    x = p; Entry bad = w[1].entry[0];
    expect(!x.start(bad), "D4: a false entry is refused");
    bool none = true;
    for (int e = 0; e < 3; e++) { bad = en; (e ? bad.K[e - 1] : bad.b)[0] += Q; x.a.hs = bad.hash(); x.a.fp = x.a.fingerprint(); none &= !x.start(bad); }
    expect(none, "D4: an entry with a word that is not canonical is refused");
    Words false_bar; memcpy(false_bar.data(), &bar[320], 128); false_bar[0] ^= 1;
    expect(!p.finish(r, false_bar), "the host refuses a false product");
    false_bar[0] = bar[320] + Q;
    expect(!p.finish(r, false_bar), "and the true product with q added");
    std::vector<Ticket> twice = t; twice[77] = t[10];
    Batch b2 = aggregate(twice, other);
    refused(Record(n, b2).refused, "a ticket in two slots");
    b2 = aggregate(twice, other, [](Argument &, Batch &b) { b.f[20 * 77] += Q; });
    refused(Record(n, b2).refused, "the same, with q added to one fingerprint");

    puts("The argument for this record, with a prover that follows a false witness");
    Params pr(FINISH_SIGN, n);
    std::pair<const char *, Tamper> faults[] = {
        {"a word of U is off by one step", [](Argument &, Batch &b) { b.top[100] ^= 1; }},
        {"the same, made up by low bits out of range", [](Argument &a, Batch &b) { b.top[100]--; a.table[6][4 * D + 100] += 64; }},
        {"a fingerprint is false", [](Argument &, Batch &b) { bump(b.f[20 * 9 + 7], 1); }},
        {"a rounded product is false, with its fingerprint and digits", [](Argument &a, Batch &b) {
            int by = a.bar[300] ? -1 : 1; a.bar[300] += by; bump(a.table[3][300], by); bump(a.product[300], by * (int)STEP); a.fingerprints(a.salted->forms, b.f, {}); }},
        {"a rounded product is false, made up by a low digit out of range", [](Argument &a, Batch &b) {
            int by = a.bar[300] ? -1 : 1; a.bar[300] += by; bump(a.table[3][300], by); bump(a.table[5][300], -1280 * by); a.fingerprints(a.salted->forms, b.f, {}); }},
        {"another split of the same word, out of range", [](Argument &a, Batch &) { bump(a.table[4][300], 1536); bump(a.table[5][300], -1); }},
        {"the same, with products that fit the histograms at the top", [](Argument &a, Batch &) { bump(a.table[4][300], 1536); bump(a.table[5][300], -1); a.ch.bend = true; }},
        {"a digit of the packing is changed within its range", [](Argument &a, Batch &) { u32 &x = a.table[4][5 * D + 9]; x = x ? 0 : 1; }},
        {"a remainder is changed within its range", [](Argument &a, Batch &) { u32 &x = a.table[3][63 * D + 9]; x = x ? 0 : 1; }},
        {"a rounded product is false, with its fingerprint and digits, but its sum is true", [](Argument &a, Batch &b) {
            int by = a.bar[300] ? -1 : 1; a.bar[300] += by; bump(a.table[3][300], by); a.fingerprints(a.salted->forms, b.f, {}); }},
        {"a fingerprint reads another rounded product", [](Argument &a, Batch &b) { a.bar[300] ^= 1; a.fingerprints(a.salted->forms, b.f, {}); }},
        {"a product is taken with another z", [](Argument &a, Batch &b) { bump(a.z[1][9 * D + 70], 1); remake(a, b, 9, a.ticket[2].p + 9 * D); }},
        {"a product is taken with another key", [](Argument &a, Batch &b) {
            Poly key; memcpy(key.data(), a.ticket[2].p + 9 * D, 4 * D); bump(key[70], 1); remake(a, b, 9, key.data());
            a.probe = [&a](Argument::Stage s) { u32 &x = a.table[2][9 * D + 70]; x = s == Argument::SUMMING ? add(x, MONT1) : sub(x, MONT1); }; }},
        {"no proof of work is done", [](Argument &a, Batch &) { a.ch.lazy = true; }},
        {"a false row is committed at level 2", [](Argument &a, Batch &) { a.spoil = 0; }},
        {"at level 3", [](Argument &a, Batch &) { a.spoil = 1; }},
        {"at level 4", [](Argument &a, Batch &) { a.spoil = 2; }},
    };
    for (auto &f : faults) refused(verify_argument(pr, aggregate(t, other, f.second)), f.first);
    // Another split of a word is committed, in which only one digit is out of range. The ranges are proved with that digit put back.
    struct Carry { int low, at, radix, high, where; const char *what; };
    for (Carry c : {Carry{4, 300, 1536, 5, 300, "the ranges are proved on other digits, and a digit of radix 1536 is out of range"},
                    Carry{5, 300, 1280, 3, 300, "or of radix 1280"}, Carry{6, 9, 128, 6, 4 * D + 9, "or a low digit of B_0"}, Carry{6, 4 * D + 9, 64, -1, 9, "or the next"}})
        refused(verify_argument(pr, aggregate(t, other, [c](Argument &a, Batch &b) {
            int m = 0, least = c.high == 3 ? -512 : c.high == 5 ? -640 : 0;
            while (c.high >= 0 ? centered(a.table[c.high][c.where + m]) == least : !b.top[c.where + m]) m++;
            auto move = [&a, c, m](u32 unit, int by) { u32 &x = a.table[c.low][c.at + m]; x = add(x, mul(unit, lift(by * c.radix))); };
            move(1, 1);
            if (c.high < 0) b.top[c.where + m]--; else bump(a.table[c.high][c.where + m], -1);
            if (c.high == 3) { a.bar[c.where + m]--; a.fingerprints(a.salted->forms, b.f, {}); }
            a.probe = [move](Argument::Stage s) { move(MONT1, s == Argument::SUMMING ? -1 : 1); };
        })), c.what);
    refused(verify_argument(pr, aggregate(t, other, [](Argument &a, Batch &b) {     // the digits of the word plus q
        int m = 300; while (a.table[4][m] == 767) m++;
        auto move = [&a, m](u32 unit, int by) { u32 &x = a.table[3][m]; x = add(x, mul(unit, lift(1024 * by))); };
        move(1, 1); bump(a.table[4][m], 1); a.bar[m] += 1024; a.fingerprints(a.salted->forms, b.f, {});
        a.probe = [move](Argument::Stage s) { move(MONT1, s == Argument::SUMMING ? -1 : 1); };
    })), "or the top digit of a product");
    {
        Batch c; Argument a(pr, gather(t));
        a.probe = [&a](Argument::Stage s) { if (s == Argument::PINNING) a.pins[1] += ONE; };
        a.commit_tickets(c);
        for (c.fields.assign(4, 0); !a.pack(c);) step_counter(c.fields);
        a.commit_digits(c); a.finish(c);
        refused(verify_argument(pr, c), "a pin is false");
    }
    {   // A small word w of B_0 is also 8192 h + w + 1 modulo q, for h one past the last value.
        Batch c; Argument a(pr, gather(t)); int at = -1;
        a.commit_tickets(c);
        for (c.fields.assign(4, 0); at < 0; step_counter(c.fields))
            if (a.pack(c)) for (int m = 0; m < 4 * D; m++) if (!c.top[m] && a.table[6][m] < 127) at = m;
        c.fields[0]--; c.top[at] = TOPS; a.table[6][at]++;
        a.commit_digits(c); a.finish(c);
        refused(verify_argument(pr, c), "a high part of B_0 is out of range");
    }
    Batch c = b; c.salt[0] ^= 1;
    refused(verify_argument(pr, c), "the stated salt is not the transcript's");
    c = b; c.S0[0] ^= 1;
    refused(verify_argument(pr, c), "nor is the stated state before it");
    c = b; c.argument.push_back(0);
    refused(verify_argument(pr, c), "a byte is added to the argument");
    c = b; c.argument.pop_back();
    refused(verify_argument(pr, c), "a byte is taken away");
    refused(verify_argument(Params(FINISH_SIGN, 128), b), "a batch of 128 slots", "batch size");
    c = b; c.top[0] ^= 1;
    refused(verify_argument(pr, c), "a later change of U moves the challenges", "products");
    c = b; bump(c.f[0], 1);
    refused(verify_argument(pr, c), "so does a change of a fingerprint", "products");
    c = b; step_counter(c.fields); c.salt = Argument::salt_of(c.S0, c.fields);
    refused(verify_argument(pr, c), "and of the salt", "products");
    for (int e = 0; e < 2; e++) {
        Batch c; Argument a(pr, gather(t));
        a.commit_tickets(c);
        if (!e) { bump(a.ticket[0][999], 1); bump(a.table[0][999], MONT1); }
        else a.tamper = [](Argument &a, Batch &) { bump(a.table[4][999], 5000); };
        for (c.fields.assign(4, 0); !a.pack(c);) step_counter(c.fields);
        a.commit_digits(c);
        if (e) bump(a.table[4][999], -(int)toM(5000));
        a.finish(c);
        refused(verify_argument(pr, c), e ? "the sums are run on true digits, but others are committed" : "a ticket is changed after its commitment");
    }
    int caught = 0, tries = 400;
    for (int i = 0; i < tries; i++) { Batch c = b; size_t at = i < 100 ? rng.word32() % 30000 : rng.word32() % c.argument.size(); c.argument[at] ^= 1 << rng.word32() % 8; caught += verify_argument(pr, c) != nullptr; }
    expect(caught == tries, "400 single-bit changes of the argument are all refused");
    std::vector<Ticket> more = t;
    while (more.size() < 512) { Sender f; f.start_filler(rng); more.push_back(f.x.T); }
    Params big(FINISH_SIGN, 512); caught = 0;
    for (int tb = 3; tb <= 6; tb++) for (int rec : {3, 7}) caught += verify_argument(big, aggregate(more, other, [=](Argument &a, Batch &) {
        u32 &x = a.table[tb][tb < 6 ? (64 * rec + 64) * D - 1 : (2 * rec + 2) * D - 1]; x = x ? 0 : 1; })) != nullptr;
    expect(!verify_argument(big, aggregate(more, other)) && caught == 8, "at 512 slots, a change in the last word of a record's digits is refused in each table");
}

static void sign_then_finish() {
    puts("Sign-then-finish, 256 slots");
    using namespace stf;
    int n = 256;
    std::vector<Wallet> w; for (int j = 0; j < 2; j++) w.emplace_back(draw<Digest>());
    std::vector<Sender> s(n);
    for (int i = 0; i < n; i++) {
        s[i].ad = draw<Digest>(); s[i].value = i;
        if (i % 5 == 0) { s[i].a = w[i & 1].address(draw<Half>()); s[i].k = seed(); s[i].start(w[i & 1].entry[s[i].a.dv[0] & 7], draw<Digest>()); }
        else s[i].start_filler(rng);
    }
    for (int i : {1, 2}) {                           // as in finish-then-sign: a seed out of range, and the key of another group
        Half dv = draw<Half>(); dv[0] = 3;
        s[i].filler = false; s[i].a = w[0].address(dv); s[i].k = seed(); s[i].value = 1000 + i;
        if (i == 1) s[i].k[0] = 130;
        s[i].start(w[0].entry[3], Digest{});
        if (i == 2) rebuild(w[0].entry[0], w[0].bm[0], s[i].a, s[i].k, s[i].ad, s[i].x);
    }
    std::sort(s.begin(), s.end(), [](const Sender &a, const Sender &b) { return a.key() < b.key(); });
    std::vector<Ticket> t; std::vector<Digest> keys;
    for (auto &x : s) { t.push_back(x.x.T); keys.push_back(x.key()); }
    int p = 70; while (s[p].filler || s[p].value & 1 || s[p].value > 1000) p++;
    const Entry &en = w[0].entry[s[p].a.dv[0] & 7];
    // Runs a batch in which slot 3 is not listed. change may alter slot p's finish before it is listed.
    struct Run { std::unique_ptr<Aggregator> g; std::vector<Finish> f, thin; };
    auto run = [&](std::function<void(Finish &)> change, std::function<void(Aggregator &)> early, Tamper tamper) {
        Run r{std::make_unique<Aggregator>(t, keys, tamper)};
        std::vector<Cell> cells; std::vector<Finish> list;
        for (int i = 0; i < n; i++) { if (i % 8 && i != p && (change || early || tamper)) { r.f.emplace_back(); continue; } r.f.push_back(*s[i].finish(r.g->reply(i / 64))); }
        if (change) change(r.f[p]);
        for (int i = 0; i < n; i++) if (i != 3 && r.f[i].salt == r.g->b.salt) { cells.push_back(s[i].cell); list.push_back(r.f[i]); }
        if (early) early(*r.g);
        r.g->prove(cells, list);
        r.thin = list;
        return r;
    };
    Run h = run(nullptr, nullptr, nullptr);
    Mined reader(n, h.g->b, h.thin, false), validator(n, h.g->b, h.thin, true);
    expect(!reader.refused && !validator.refused, "the honest batch verifies with and without the early values");
    Decoder d0(w[0], *reader.s), d1(w[1], *reader.s);
    int paid = 0, found = 0, wrong = 0, valid = 0, disclosed = 0;
    for (int i = 0; i < n; i++) {
        RecordView v = reader.view(i);
        if (i % 64 == 0) { d0.record(v); d1.record(v); }
        if (i == 3) continue;
        valid += validator.valid(s[i].cell, h.f[i]);
        auto a = dec(d0, reader, v, s[i].cell, h.f[i]), c = dec(d1, reader, v, s[i].cell, h.f[i]);
        if (s[i].value > 1000) wrong += disclosure(s[i].a.fp, s[i].a, w[0].entry[s[i].value & 1 ? 3 : 0], s[i].k, reader, s[i].cell, h.f[i]);
        if (s[i].filler || s[i].value > 1000) { wrong += a || c; continue; }
        int j = s[i].value & 1;
        paid++; found += (j ? c : a) == s[i].k; wrong += (j ? a : c).has_value();
        disclosed += disclosure(s[i].a.fp, s[i].a, w[j].entry[s[i].a.dv[0] & 7], s[i].k, reader, s[i].cell, h.f[i]);
    }
    expect(valid == n - 1 && found == paid && disclosed == paid && !wrong, "every listed payment is valid, is read by its payee alone, and its disclosure passes,\n       except with a seed out of range or the entry of another group");
    expect(!reader.tests(s[3].cell, h.f[3]), "a slot that is not listed fails the batch tests");
    std::vector<Finish> twice = h.thin; twice.push_back(h.f[p]);
    expect(!Mined(n, h.g->b, twice, false).tests(s[p].cell, h.f[p]) && !Mined(n, h.g->b, {}, false).tests(s[p].cell, h.f[p]), "so does a slot that is cut, or pointed at twice");
    {
        Run x = run(nullptr, nullptr, [&](Argument &, Batch &b) { b.listed[p] = 0; }); Mined m(n, x.g->b, x.thin, false);
        expect(!m.refused && !m.tests(s[p].cell, x.f[p]), "so does one that has its digest, but is left off the map");
        Cell c = s[p].cell; c.note.hdr ^= 1;
        expect(!reader.tests(c, h.f[p]), "so does a cell that differs from its digest");
        Finish f[3] = {h.f[p], h.f[p], h.f[p]}; f[0].salt[0] ^= 1; f[1].HU[0] ^= 1; f[2].early[0] ^= 1;
        expect(!validator.valid(s[p].cell, f[0]) && !validator.valid(s[p].cell, f[1]) && !validator.valid(s[p].cell, f[2]), "validators refuse a finish message for another salt, U or early value");
    }
    auto resealed = [&](std::function<void(Reply &)> change) {     // a reply whose tree is rebuilt over the change
        Reply r = h.g->reply(p / 64); change(r);
        Digest at = leaf(r.record, r.keys.data(), r.u.p);
        for (const Step &e : r.path) at = keys[p] < e.pivot ? node(e.pivot, at, e.other) : node(e.pivot, e.other, at);
        memcpy(&r.fields[37], at.data(), 32);
        return s[p].finish(r).has_value();
    };
    expect(resealed([&](Reply &r) { bump(r.u[(p + 1) % 64 * D], 1); }), "the host accepts any tree that leads to its ticket");
    expect(!resealed([&](Reply &r) { bump(r.u[p % 64 * D], 1); }), "but not another element under its key");
    expect(!resealed([&](Reply &r) { r.u[(p + 1) % 64 * D] += Q; }), "nor a word that is not canonical");
    expect(!resealed([&](Reply &r) { r.record = 4; }), "nor a record beyond the batch");
    expect(!resealed([&](Reply &r) { r.fields[0]++; }), "nor a depth that does not fit the size in the root");
    {
        Aggregator g(t, keys); g.b.fields[0]++;
        while (!g.a->pack(g.b)) step_counter(g.b.fields);
        g.prove({}, {});
        refused(Mined(n, g.b, {}, false).refused, "the root names another size");
    }
    {   // About five million salts hold one with a stop word in alpha.
        Aggregator g(t, keys); u32 alpha[384];
        for (;; step_counter(g.b.fields)) {
            Oracle(DOMAIN("salt stream")).put(Argument::salt_of(g.b.S0, g.b.fields)).put(0).put(0).stream().uniform(alpha, 384);
            if (std::count(alpha, alpha + 384, Q - 1)) break;
        }
        g.a->press_on = true; g.a->pack(g.b); g.prove({}, {});
        expect(!s[p].finish(g.reply(p / 64)), "the host stops at a stop word in alpha");
        refused(verify_argument(g.p, g.b), "and Ver refuses that salt");
    }
    Reply r = h.g->reply(p / 64); bump(r.u[5], 1);
    expect(!s[p].finish(r), "the host refuses a leaf with another element");
    r = h.g->reply(p / 64); r.path.pop_back();
    expect(!s[p].finish(r), "the host refuses a path of the wrong depth");
    {
        std::vector<Ticket> t2 = t; std::vector<Digest> k2 = keys;
        for (int rec = 0; rec < 4; rec++) { t2[64 * rec + 9] = t[p]; k2[64 * rec + 9] = keys[p]; }
        Aggregator g(t2, k2); int accepted = 0;
        for (int rec = 0; rec < 4; rec++) accepted += s[p].finish(g.reply(rec)).has_value();
        expect(accepted == 1, "with its ticket in every leaf, the host accepts one reply for the salt");
    }
    auto moved = [&](int by) { return [&, by](Finish &f) { f.y[3] += by ? by : f.y[3] ? -1 : 1; f.tg = tag(s[p].a.hs, s[p].k, s[p].ad, f); }; };
    for (int by : {0, 1024}) {
        Run x = run(moved(by), nullptr, nullptr); Mined m(n, x.g->b, x.thin, false), v(n, x.g->b, x.thin, true); Decoder d(w[0], *m.s); RecordView view = m.view(p); d.record(view);
        bool decodes = d.decode(view, p, x.f[p].y, s[p].a.dv[0] & 7) == s[p].k;
        expect(decodes && !dec(d, m, view, s[p].cell, x.f[p]) && !disclosure(s[p].a.fp, s[p].a, en, s[p].k, m, s[p].cell, x.f[p]),
               by ? "D6: a finish with an entry of 1024 or more is refused" : "D6: a finish moved one step still decodes, and reader and disclosure refuse it");
        if (by) expect(!v.valid(s[p].cell, x.f[p]), "D6: validators refuse it too");
    }
    auto disclosed_after = [&](std::function<void(Finish &)> change, std::function<void(Cell &)> alter) {
        Cell kept = s[p].cell; if (alter) alter(s[p].cell);
        Run x = run(change ? change : [](Finish &) {}, nullptr, nullptr); Mined m(n, x.g->b, x.thin, false);
        bool ok = disclosure(s[p].a.fp, s[p].a, en, s[p].k, m, s[p].cell, x.f[p]);
        s[p].cell = kept;
        return ok;
    };
    expect(!disclosed_after([](Finish &f) { f.tg[0] ^= 1; }, nullptr), "D6: a disclosure with a false tag is refused");
    expect(!disclosed_after([&](Finish &f) { f.HU[0] ^= 1; f.tg = tag(s[p].a.hs, s[p].k, s[p].ad, f); }, nullptr), "D6: so is a tag on another H(U)");
    expect(!disclosed_after(nullptr, [](Cell &c) { c.note.cm[0] ^= 1; }), "D6: and a note that does not open");
    expect(!disclosed_after(nullptr, [](Cell &c) { c.dx[5] ^= 1; }), "D6: and a dx that masks another diversifier");
    expect(!disclosure(keys[0], s[p].a, en, s[p].k, reader, s[p].cell, h.f[p]), "D6: and a fingerprint that was not shown");
    expect(!disclosure(s[p].a.fp, s[p].a, en, s[p].k, Mined(n, h.g->b, {}, false), s[p].cell, h.f[p]), "D6: and a slot that is cut");
    {
        Finish f = h.f[p]; f.salt[0] ^= 1; f.tg = tag(s[p].a.hs, s[p].k, s[p].ad, f);
        Run x = run(nullptr, nullptr, [&](Argument &, Batch &b) { b.ld[p] = listing(s[p].cell, f); });
        expect(!disclosure(s[p].a.fp, s[p].a, en, s[p].k, Mined(n, x.g->b, x.thin, false), s[p].cell, f), "D6: and a tag on another salt");
        RecordView u = reader.view(p); Words om, bar; f = h.f[p];
        Stream g = noise(s[p].a, s[p].k, s[p].ad, f.salt, p); omega(s[p].x, u, p, s[p].k, &g, om); bar = high_less(om, f.y.data());
        u32 &d = u.dither[32 * (p % 64)]; d = add(d, sub(Q - 1, om[0])); om[0] = Q - 1;
        f.y = high_less(om, bar.data()); f.tg = tag(s[p].a.hs, s[p].k, s[p].ad, f);
        expect(!chk(s[p].a, en, multiplier(en.b.data()), s[p].k, reader, u, s[p].cell, f), "D6: Chk refuses a stop word in omega");
    }
    Address a2 = w[0].address(s[p].a.dv ^ Half{8});
    expect(!disclosure(a2.fp, a2, en, s[p].k, reader, s[p].cell, h.f[p]), "D6: a disclosure for another address of the group is refused");
    {
        Run x = run([](Finish &f) { bump(f.early[2], 1); }, nullptr, nullptr);
        refused(verify_argument(x.g->p, x.g->b, false), "a false early value, with the sum that matches it, as readers verify");
        Batch c = h.g->b; bump(c.early[5 * p], 1);
        refused(verify_argument(x.g->p, c, true), "an early value changed afterwards, as validators verify");
        expect(!verify_argument(x.g->p, c, false), "readers, who drop these values, still accept that batch");
        c = h.g->b; bump(c.early[5 * 3], 1);
        refused(verify_argument(x.g->p, c, true), "an early value changed where it has no weight");
        std::vector<u32> lie;
        Run y = run(nullptr, nullptr, [&](Argument &, Batch &b) { lie = b.early; bump(lie[5 * p], 1); b.early_hash = Oracle(DOMAIN("early values")).put(lie).digest(); });
        y.g->b.early = lie;
        refused(verify_argument(y.g->p, y.g->b, true), "a false early value under the hash, with the true sum");
        c = h.g->b; c.ld[p][0] ^= 1;
        refused(verify_argument(x.g->p, c), "a later change of a digest ld moves the challenges");
        c = h.g->b; c.early_hash[0] ^= 1;
        refused(verify_argument(x.g->p, c), "so does a change of the hash of the early values");
        c = h.g->b; c.listed[p] = 2;
        refused(verify_argument(x.g->p, c), "and of the map");
    }
    {   // The search tree shows the host its own u, but the commitment holds another key in its slot.
        std::vector<Ticket> t2 = t; bump(t2[p].e[1][0], 1);
        Aggregator g(t2, keys); Finish f = *s[p].finish(g.reply(p / 64));
        g.prove({s[p].cell}, {f});
        refused(verify_argument(g.p, g.b, true), "the committed ticket is not the host's");
    }
    {   // The late values cannot be known before the digits are committed, so the fault goes in by a second pass.
        Run x = run(nullptr, [&](Aggregator &g) { g.b.f.assign(5 * n, 1); }, nullptr);
        refused(verify_argument(x.g->p, x.g->b, false), "false late values");
    }
    Run x = run(nullptr, nullptr, [](Argument &, Batch &b) { b.top[100] ^= 1; });
    refused(verify_argument(x.g->p, x.g->b, false), "a word of U is off by one step");
}

static void clues(int m) {
    using namespace clue;
    int n = N * m;
    printf("The clue, %d slots, colors %d\n", n, m);
    clue::Wallet w(draw<Digest>()), stranger(draw<Digest>());
    std::vector<clue::Sender> s(n); std::vector<clue::Ticket> t; std::vector<Digest> h;
    for (int i = 0; i < n; i++) {
        s[i].ad = draw<Digest>(); s[i].color = i / N % m; s[i].m = m;
        if (i % 16 == 5) { s[i].a = w.a; s[i].k = draw<Digest>(); s[i].start(*w.open(s[i].color)); } else s[i].start_filler(rng);
        t.push_back(s[i].x->T); h.push_back(t[i].h);
    }
    for (int i : {0, 7}) {                           // real tickets in slot 0, and in a record of another color
        s[i].filler = false; s[i].a = w.a; s[i].k = draw<Digest>(); s[i].color = i ? m - 1 : 0;
        s[i].start(*w.open(s[i].color)); t[i] = s[i].x->T; h[i] = t[i].h;
    }
    Digest context = draw<Digest>(), tags = draw<Digest>();
    Batch b = aggregate(t, m, context);
    Record r(n, m, b, h, context, tags);
    expect(!r.refused, "the honest record verifies");
    Scanner mine(w, *r.z), theirs(stranger, *r.z);
    int paid = 0, hits = 0, checks = 0, strays = 0; double sq = 0;
    for (int i = 0; i < n; i++) {
        if (i % N == 0) { mine.record(r.element(i), i / N); theirs.record(r.element(i), i / N); }
        if (s[i].filler && i % 16 != 6 || i == 0 || i == 7) continue;
        Pair y = *s[i].finish(r.reply(i), *r.z, r.id, r.chi[i]);
        if (s[i].filler) { strays += mine.near(i, y); continue; }
        paid++; hits += mine.near(i, y); strays += theirs.near(i, y);
        checks += check(w.a, *w.open(s[i].color), s[i].ad, s[i].k, r, i, y);
        for (int c = 0; c < 2; c++) { double e = mine.offset(i % N, c, y[c]); sq += e * e; }
    }
    expect(hits == paid && checks == paid && !strays, "every released tag hits its payee and passes Check");
    printf("  deviation of the distance to the pad, with the rounding: %.0f (radius %u)\n", sqrt(sq / (2 * paid)), NEAR);
    int p = n - N + 5, pass = 0, worst = 0;
    for (int i = 1; i < N; i++) { pass = 0; for (u32 y = 0; y < 1024; y++) pass += abs(mine.offset(i, 0, y)) <= (int)NEAR; worst = std::max(worst, pass); }
    expect(worst == 5, "at most five values of a coordinate pass Near");
    Reply bad = r.reply(p); rng.uniform(bad.top.data(), D); for (u32 &x : bad.top) x >>= 13;
    expect(!s[p].finish(bad, *r.z, r.id, r.chi[p]), "D1: a reply with a false U is refused");
    auto y = s[p].finish(bad, *r.z, r.id, r.chi[p], false);
    expect(y && !mine.near(p, *y), "without that test, the tag is released and misses");
    bad = r.reply(p); bump(bad.P[0], 1);
    expect(!s[p].finish(bad, *r.z, r.id, r.chi[p]), "D1: a reply with a false product is refused");
    expect(!s[0].finish(r.reply(0), *r.z, r.id, r.chi[0]), "slot 0 is never finished");
    Pair made; tag(*s[0].x, *r.z, r.element(0), 0, r.reply(0).P, r.z->zeta(0), made);
    expect(!check(w.a, *w.open(0), s[0].ad, s[0].k, r, 0, made), "and Check refuses it");
    if (m > 1) expect(!s[7].finish(r.reply(7), *r.z, r.id, r.chi[7]), "D1: a slot of another color is not finished");
    tag(*s[p].x, *r.z, r.element(p + 1), p + 1, r.reply(p + 1).P, r.z->zeta(p / N), made);
    expect(!check(w.a, *w.open(s[p].color), s[p].ad, s[p].k, r, p + 1, made), "Check refuses a tag for a slot that holds another ticket");
    {   // The least step of P that lowers the tag shows the word, and so the P that gives the stop word.
        Pair P = r.reply(p).P, y0, y1; Poly U = r.element(p), zeta = r.z->zeta(p / N); u32 lo = 0, hi = STEP, f[6];
        tag(*s[p].x, *r.z, U, p, P, zeta, y0);
        while (hi - lo > 1) { u32 mid = (lo + hi) / 2; tag(*s[p].x, *r.z, U, p, {add(P[0], mid), P[1]}, zeta, y1); (y1[0] == y0[0] ? lo : hi) = mid; }
        bad = r.reply(p); bad.P[0] = add(P[0], y0[0] * STEP + lo + 1); fingerprint(t[p], *r.z, f);
        expect(!s[p].finish(bad, *r.z, r.id, check_value(r.id, p, h[p], f, bad.P)), "the sender stops at a stop word");
    }
    Pair good = *s[p].finish(r.reply(p), *r.z, r.id, r.chi[p]); good[0] ^= 1;
    expect(!check(w.a, *w.open(s[p].color), s[p].ad, s[p].k, r, p, good), "Check refuses a tag moved one step");
    auto o = w.open(s[p].color); o->base = stranger.e->base;
    expect(!pay(w.a, *o, s[p].color, m), "D4: a false base key is refused");
    if (m > 1) { o = w.open(s[p].color ^ 1); expect(!pay(w.a, *o, s[p].color, m), "D4: the keys of another color are refused"); }
    if (m > 2) { o = w.open(s[p].color); o->two = w.e->two[s[p].color ^ 2]; expect(!pay(w.a, *o, s[p].color, m), "D4: so is another key at level 2 alone"); }
    expect(!pay(w.a, *stranger.open(s[p].color), s[p].color, m), "D4: and a whole entry under another root");
    clue::Address moved = w.a; moved.pk[0] ^= 1;
    expect(!pay(moved, *w.open(s[p].color), s[p].color, m), "D4: and an address with a false fingerprint");
    bool none = true;
    for (int e = 0; e < 2 + log2i(m); e++) {
        o = w.open(0); (e == 0 ? o->base.quotient[0] : e == 1 ? o->base.K[2][0] : e == 2 ? o->one.w[3][0] : o->two.w[3][0]) += Q;
        o->leaves[0] = leaf(o->base); o->leaves[1] = leaf(1, 0, o->one); o->leaves[3] = leaf(2, 0, o->two);
        moved = w.a; moved.root = root_of(o->leaves); moved.fp = moved.fingerprint(); none &= !pay(moved, *o, 0, m);
    }
    expect(none, "D4: and an entry with a word out of range");
    refused(Record(n, m, b, h, tags, tags).refused, "a record in another context");
    Params pr(CLUE, n, m);
    if (m == 1) {
        std::vector<clue::Ticket> twice = t; twice[9] = t[p];
        std::vector<Digest> h2 = h; h2[9] = h[p];
        refused(Record(n, m, aggregate(twice, m, context), h2, context, tags).refused, "a ticket in two slots");
        refused(verify_argument(pr, aggregate(t, m, context, [](Argument &, Batch &b) { b.P[3] += Q; })), "q is added to a product");
        refused(verify_argument(pr, aggregate(t, m, context, [](Argument &, Batch &b) { b.B0[3] += Q; b.top[3] = b.B0[3] >> 13; })), "or to a word of B_0");
        Batch c = b; c.B0[3] ^= 1;
        refused(verify_argument(pr, c), "a later change of B_0 moves the challenges", "products");
        auto state = [&](int by) {                   // the state in which Ver refuses a changed product
            Batch c = b; bump(c.P[3], by); Argument a(pr, c.argument);
            try { a.commit_tickets(c); a.pack(c); a.commit_digits(c); a.finish(c); } catch (Reject) {}
            return a.ch.state;
        };
        expect(state(1) != state(2), "so does a change of a product");
    }
    if (m == 2) { Batch c = b; c.B0[3] = sub(Q - 1, SPLIT2.offset); refused(verify_argument(pr, c), "a stop word in the joining of colors", "stop word"); }
    refused(verify_argument(pr, aggregate(t, m, context, [&](Argument &a, Batch &b) { bump(b.P[2 * p + 1], 1); bump(a.product[2 * p + 1], 1); })), "a product is false");
    if (m != 2) return;
    refused(verify_argument(pr, aggregate(t, m, context, [&](Argument &a, Batch &b) {
        Poly e = {}; e[70] = 1; a.S.bracket(e.data(), a.color_factor(p, 1).data(), &a.product[2 * p], &a.high[2 * p]); b.P = a.product;
        a.probe = [&a, p](Argument::Stage s) { u32 &x = a.table[5][(size_t)p * D + 70]; x = s == Argument::SUMMING ? add(x, MONT1) : sub(x, MONT1); }; })), "a product is taken with another color key");
    refused(verify_argument(pr, aggregate(t, m, context, [&](Argument &, Batch &b) { bump(b.f[6 * p], 1); })), "a fingerprint is false");
    refused(verify_argument(pr, aggregate(t, m, context, [&](Argument &, Batch &b) { b.top[9] ^= 1; })), "a word of U is off by one step");
    refused(verify_argument(pr, aggregate(t, m, context, [&](Argument &a, Batch &b) {
        bump(b.B0[9], 1); a.joined = std::make_unique<Joined>(a.p, *a.salted, b.B0.data()); memcpy(b.top.data(), a.joined->top[0].data(), 4 * D); })), "an element B_0 is false, with the U that it gives");
    refused(verify_argument(pr, aggregate(t, m, context, [&](Argument &a, Batch &) { u32 &x = a.table[a.p.elements + 2][700 * D + 1]; x = x ? 0 : 1; })), "a digit is changed within its range");
}

int main(int argc, char **argv) {                    // one argument, out of a f s 1 2 4, selects a part
    auto wanted = [&](int c) { return argc < 2 || argv[1][0] == c; };
    if (wanted('a')) arithmetic();
    if (wanted('f')) finish_then_sign();
    if (wanted('s')) sign_then_finish();
    for (int m : {1, 2, 4}) if (wanted('0' + m)) clues(m);
    printf("%d failures\n", failures);
    return failures;
}
