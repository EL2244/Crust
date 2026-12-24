// ./pcp test       checks the primitives, and plants faults at toy sizes
// ./pcp run NAME   runs one period with the named parameters. Times go to standard error.
#include <chrono>
#include <cstdio>
#include <memory>
#include "pcp.h"

static double now() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

enum Fault {
    NONE,
    FALSE_STATEMENT,
    WRONG_WIRE,
    EARLY_CHALLENGE,
    BAD_SHARE,
    BAD_SEED,
    BAD_EARLY_KEY,
    BAD_LATE_KEY,
    BAD_PACKER
};

// One period, in the five steps of "Opening a proof in public".
struct Period {
    const Params &s;
    u64 number;
    Field F;
    Matrices A;
    std::unique_ptr<Query> q;
    std::unique_ptr<Secret> opened;
    Bytes early, late, header;
    struct Slot {
        u32 statement;
        Digest key, id, salt1, salt2;
        Bytes answer;
        bool opens = false;
    };
    Vec<Slot> slots;
    Vec<Digest> seeds, shares, to_seeds, to_shares, leaves1, leaves2;
    Digest root1, root2;
    struct {
        double early, late, header, read, answer, open, pack, products;
    } time{};

    Period(const Params &s, u64 number, Fault fault = NONE)
        : s(s), number(number), F(s.d), A(s, Hash("matrices").add(std::string(s.name)).out()) {
        Rng g(Hash("test randomness").add(number).out());

        // 1. The verifiers commit, and release the early part of the key.
        seeds.resize(s.V), shares.resize(s.V);
        for (auto &x : seeds) x = g.get<Digest>();
        for (auto &x : shares) x = g.get<Digest>();
        to_seeds = commit_all("seed", seeds), to_shares = commit_all("share", shares);
        Digest R0 = commitments(to_seeds, to_shares);
        if (fault == BAD_SEED) seeds[0][0] ^= 1; // a well-formed key from a seed chosen late
        Key sum(s);
        Vec<Vec<u32>> t;
        for (auto &seed : seeds) {
            double t0 = now();
            Secret v(s, key_seed(s, number, R0, seed));
            Key k(s, A, v);
            time.early = now() - t0;
            sum.add_in(k), t.push_back(v.t);
        }
        if (fault == BAD_EARLY_KEY) sum.b2[7] += 1; // too small for the norm test to notice
        early = sum.encode(s, false);
        Key B(s);
        B.decode(s, false, early);

        // 2. The provers post statements and the header.
        Digest coin = challenge(R0, shares);
        Vec<Prover> provers;
        Vec<Vec<u16>> bits;
        for (int i = 0; i < s.N; i++) {
            Vec<u32> v = run_circuit(s, g.below(P), g.below(P));
            if (i == 0 && fault == WRONG_WIRE) v[5] = add(v[5], 1);
            if (i == 0 && (fault == FALSE_STATEMENT || fault == EARLY_CHALLENGE))
                v.back() = mul(v.back(), 3); // not a square
            Slot slot{v.back(), g.get<Digest>()};
            double t0 = now();
            slot.id = Hash("id").add(std::string(s.name)).add(number).add(R0).add(v).out();
            Rng mine(Hash("prover").add(slot.key).add(slot.id).out());
            Vec<u32> pi = proof_vector(s, v, mine);
            if (i == 0 && fault == EARLY_CHALLENGE) forge(pi, slot.statement, Query(s, F, coin));
            provers.emplace_back(s, A, pi, mine);
            double t1 = now();
            provers[i].read_early(B);
            time.header = t1 - t0, time.read = now() - t1;
            bits.push_back(provers[i].bits), slots.push_back(slot);
        }
        double t0 = now();
        header = pack_header(s, A, bits);
        double t1 = now();
        Vec<u32> a3 = pack_products(s, B, bits);
        time.pack = t1 - t0, time.products = now() - t1;
        if (fault == BAD_PACKER) a3[0] += 1u << (s.l3 - 1);
        Digest view = Hash("view").add(early).add(header).out();
        for (int i = 0; i < s.N; i++) {
            Slot &x = slots[i];
            x.salt1 = Hash("salt 1").add(x.key).add(x.id).add(i).add(view).out();
            leaves1.push_back(header_leaf(x.salt1, x.statement, header));
        }
        root1 = header_root(R0, leaves1);

        // 3. The verifiers open their shares, and release the rest of the key.
        for (auto &tv : t) {
            t0 = now();
            q = std::make_unique<Query>(s, F, coin);
            sum.add_query(s, tv, *q);
            time.late = now() - t0;
        }
        if (fault == BAD_LATE_KEY) { // a change that vanishes on a guess of the first two wires
            sum.hi[0] = add(sum.hi[0], provers[0].res[1]), sum.hi[1] = sub(sum.hi[1], provers[0].res[0]);
        }
        late = sum.encode(s, true);
        if (fault == BAD_SHARE) shares[0][0] ^= 1;

        // 4. The provers answer, if the shares open R0.
        if (commit_all("share", shares) != to_shares) return;
        view = Hash("view").add(view).add(root1).add(shares).add(late).add(a3).out();
        for (int i = 0; i < s.N; i++) {
            t0 = now();
            Query mine(s, F, coin);
            B.decode(s, true, late);
            Slot &x = slots[i];
            x.answer = provers[i].answer(B, mine, i, &a3[i * s.W()]);
            x.salt2 = Hash("salt 2").add(x.key).add(x.id).add(i).add(view).out();
            leaves2.push_back(answer_leaf(x.salt2, number, i, x.answer));
            time.answer = now() - t0;
        }
        root2 = root(leaves2);

        // 5. The verifiers open their seeds. The provers recompute the key, which is the same work for all of them.
        if (commit_all("seed", seeds) != to_seeds) return;
        t0 = now();
        opened = std::make_unique<Secret>(s, key_seed(s, number, R0, seeds[0]));
        for (int i = 1; i < s.V; i++) opened->add_in(Secret(s, key_seed(s, number, R0, seeds[i])));
        Key again(s, A, *opened);
        again.add_query(s, opened->t, *q);
        bool good = again.encode(s, false) == early && again.encode(s, true) == late && opened->noise_ok(s);
        for (int i = 0; i < s.N; i++) slots[i].opens = good && passes(s, norm(i));
        time.open = now() - t0;
    }

    // A prover that knows tau can mend the second answer through d coefficients of the quotient.
    void forge(Vec<u32> &pi, u32 statement, const Query &q) {
        Ext fix;
        F.expand(F.minus(q.required(q.first(pi), statement), q.second(pi)), q.Z, q.tau, fix);
        for (int m = 0; m < s.d; m++) pi[s.gates() + 1 + s.d + m] = add(pi[s.gates() + 1 + s.d + m], fix[m]);
    }
    u128 norm(int i) const { return noise(s, *opened, *q, i, slots[i].statement, header, slots[i].answer); }
    // What an outsider checks once in a period, before it derives the challenge from the shares and the secrets from
    // the seeds
    bool consistent() const {
        return commit_all("seed", seeds) == to_seeds && commit_all("share", shares) == to_shares &&
               (int)leaves1.size() == s.N && header_root(commitments(to_seeds, to_shares), leaves1) == root1 &&
               (int)leaves2.size() == s.N && root(leaves2) == root2;
    }
    // What it then checks about an opening in slot i
    bool accepts(int i, const Slot &x, const Bytes &h) const {
        return header_leaf(x.salt1, x.statement, h) == leaves1[i] &&
               answer_leaf(x.salt2, number, i, x.answer) == leaves2[i] &&
               passes(s, noise(s, *opened, *q, i, x.statement, h, x.answer));
    }
};

static int failures;
static void expect(const char *what, bool ok) { printf("%-4s %s\n", ok ? "ok" : "FAIL", what), failures += !ok; }
static std::string hex(const u8 *p, int n) {
    std::string out;
    char b[3];
    for (int i = 0; i < n; i++) snprintf(b, 3, "%02x", p[i]), out += b;
    return out;
}
static void flip(Bytes &b, int bit) { b[bit / 8] ^= 1 << bit % 8; }

static void test_primitives() {
    expect("SHAKE256 of the empty string",
           hex(Hash().out().data(), 32) == "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f");
    Digest k;
    for (int i = 0; i < 32; i++) k[i] = i;
    u8 out[256];
    Aes(k).fill(out, 256, 0xffeeddccbbaa9988, 0x77665544, 0x33221100);
    expect("AES-256 on the example of FIPS 197", hex(out, 16) == "8ea2b7ca516745bfeafc49904b496089");
    Rng g(k);
    Gauss gauss(RHO0);
    for (u64 num : {0, 3, 9}) {
        const int n = 4000000;
        double rho = 5.9 + num / 100., sum = 0, chi = 0;
        Vec<int> count(41);
        for (int i = 0; i < n; i++) count[std::clamp<i64>(gauss.near(g, num, 10, rho), -20, 20) + 20]++;
        for (int i = -20; i <= 20; i++) sum += exp(-M_PI * pow((i - num / 10.) / rho, 2));
        for (int i = -9; i <= 9; i++) {
            double e = n * exp(-M_PI * pow((i - num / 10.) / rho, 2)) / sum;
            chi += pow(count[i + 20] - e, 2) / e;
        }
        expect(("Gaussian sampler, center 0." + std::to_string(num) + ": chi-square below 50 over 19 cells").c_str(),
               chi < 50);
    }
    Field F(10);
    Ext x{1, 2, 3, 4, 5, 6, 7, 8, 9, 10};
    expect("extension field: inverse and Frobenius", F.times(x, F.inverse(x)) == F.of(1) && F.frobenius(x, 10) == x &&
                                                         !F.in_subfield(x) &&
                                                         F.in_subfield(F.times(x, F.frobenius(x, 5))));
}

static void test_protocol(const Params &s) {
    printf("parameters %s\n", s.name);
    const int periods = 100;
    double worst = 0;
    bool all = true;
    for (int n = 0; n < periods; n++) {
        Period p(s, n);
        all &= p.consistent();
        for (int i = 0; i < s.N; i++) {
            all &= p.slots[i].opens && p.accepts(i, p.slots[i], p.header);
            worst = std::max(worst, sqrt((double)p.norm(i)) / s.beta);
        }
    }
    expect("honest proofs are opened and accepted in 100 periods", all);
    printf("     largest |z| / beta: %.2f\n", worst);
    auto refused = [&](Fault f) {
        for (int n = 0; n < 20; n++)
            if (Period p(s, n, f); p.accepts(0, p.slots[0], p.header)) return false;
        return true;
    };
    expect("a false statement is refused", refused(FALSE_STATEMENT));
    expect("a wrong wire is refused", refused(WRONG_WIRE));
    expect("a prover that sees the challenge before its header proves a false statement",
           passes(s, Period(s, 0, EARLY_CHALLENGE).norm(0)));
    expect("no answer if a share does not open", Period(s, 0, BAD_SHARE).leaves2.empty());
    expect("no opening if a seed does not open", !Period(s, 0, BAD_SEED).slots[0].opens);
    auto withheld = [&](const Period &p) { return passes(p.s, p.norm(0)) && !p.slots[0].opens; };
    expect("no opening if the early key does not recompute, though the proof verifies",
           withheld(Period(s, 0, BAD_EARLY_KEY)));
    expect("no opening if the late key does not recompute, though the proof verifies",
           withheld(Period(s, 0, BAD_LATE_KEY)));
    Params tight = s;
    tight.betaE2 = 1;
    expect("no opening if the noise exceeds beta_E, though the proof verifies", withheld(Period(tight, 0)));
    expect("no opening if the packer's products are wrong", !Period(s, 0, BAD_PACKER).slots[0].opens);

    Period p(s, 0);
    auto check = [&](int slot, u32 st, const Bytes &h, const Bytes &a) {
        return passes(s, noise(s, *p.opened, *p.q, slot, st, h, a));
    };
    auto &x = p.slots[0];
    bool y = true, U = true, h = true;
    for (int i = 0; i < 31 * s.d; i++) {
        Bytes a = x.answer;
        flip(a, i), y &= !check(0, x.statement, p.header, a);
    }
    for (int c = 0; c < s.W(); c++) {
        Bytes a = x.answer;
        flip(a, 31 * s.d + (c + 1) * s.u - 1), U &= !check(0, x.statement, p.header, a);
    }
    for (int i = 0; i < s.n3; i++) {
        Bytes b = p.header;
        flip(b, (i + 1) * (s.l3 - s.c3) - 1), h &= !check(0, x.statement, b, x.answer);
    }
    expect("every changed bit of y is refused", y);
    expect("every U moved by half a turn is refused", U);
    expect("every header entry moved by half a turn is refused", h);
    expect("another statement is refused", !check(0, add(x.statement, 1), p.header, x.answer));
    expect("the header leaf does not open to it", header_leaf(x.salt1, add(x.statement, 1), p.header) != p.leaves1[0]);
    Bytes a = x.answer;
    flip(a, 31 * s.d);
    auto mauled = x;
    mauled.answer = a;
    expect("a small change to U passes the norm test, and its leaf refuses it",
           check(0, x.statement, p.header, a) && !p.accepts(0, mauled, p.header));
    Bytes b = p.header;
    flip(b, 0);
    expect("a small change to the header passes the norm test, and its leaf refuses it",
           check(0, x.statement, b, x.answer) && !p.accepts(0, x, b));
    a = x.answer, a.push_back(0), b = p.header, b.push_back(0);
    expect("a longer encoding is refused", !check(0, x.statement, p.header, a) && !check(0, x.statement, b, x.answer));
    a.resize(a.size() - 2), b.resize(b.size() - 2);
    expect("a shorter encoding is refused", !check(0, x.statement, p.header, a) && !check(0, x.statement, b, x.answer));
    a = x.answer, flip(a, 8 * a.size() - 1);
    expect("a set padding bit is refused", !check(0, x.statement, p.header, a));
    expect("the statement plus p is refused", !check(0, x.statement + P, p.header, x.answer));
    for (int n = 0, found = 0; !found; n++) { // a period in which a coordinate of y has a second encoding in 31 bits
        Period o(s, n);
        BitReader in(o.slots[0].answer);
        BitWriter out;
        for (int i = 0; i < s.d; i++) {
            u64 c = in.get(31);
            if (c + P < 1u << 31) c += P, found = 1;
            out.put(c, 31);
        }
        for (int c = 0; c < s.W(); c++) out.put(in.get(s.u), s.u);
        o.slots[0].answer = out.done();
        if (found) expect("a coordinate of y plus p is refused", !passes(s, o.norm(0)));
    }
    for (auto [what, part] : {std::pair{"seed", &p.seeds},
                              {"share", &p.shares},
                              {"header leaf", &p.leaves1},
                              {"answer leaf", &p.leaves2}}) {
        (*part)[0][0] ^= 1;
        expect(("an outsider refuses a changed " + std::string(what)).c_str(), !p.consistent());
        (*part)[0][0] ^= 1;
    }
    Vec<Digest> seeds = p.seeds, to_seeds = p.to_seeds;
    p.seeds[0][0] ^= 1, p.to_seeds = commit_all("seed", p.seeds);
    expect("an outsider refuses a seed committed after the headers", !p.consistent());
    p.seeds = seeds, p.seeds[1] = seeds[0], p.to_seeds = to_seeds;
    expect("a copy of another verifier's commitment does not open", commit_all("seed", p.seeds)[1] != to_seeds[0]);
    p.seeds = seeds;
    if (s.N > 1) {
        p.leaves1[1] = p.leaves1[0], p.leaves2[1] = p.leaves2[0];
        expect("leaves and opening copied to another slot are refused", !p.accepts(1, x, p.header));
        expect("the copied answer leaf does not open there",
               answer_leaf(x.salt2, p.number, 1, x.answer) != p.leaves2[1]);
    }
    Secret big = *p.opened;
    for (int r = 0; r < s.rows1(); r++) big.e1[r] *= 3;
    expect("noise of three times the size fails the bound beta_E", p.opened->noise_ok(s) && !big.noise_ok(s));

    Key one(s), two(s); // the same mask in both, which cancels in the difference
    Query other(s, p.F, Digest{1});
    one.add_query(s, p.opened->t, *p.q), two.add_query(s, p.opened->t, other);
    Vec<Vec<u32>> cols(s.d, Vec<u32>(s.d));
    Vec<u32> rhs(s.d), t;
    for (int m = 0; m < s.d; m++) {
        for (int j = 0; j < s.d; j++) cols[j][m] = mul(power(2, s.a), sub(p.q->Zpow[m][j], other.Zpow[m][j]));
        rhs[m] = sub(one.hi[s.gates() + 1 + m], two.hi[s.gates() + 1 + m]);
    }
    expect("a key released at two challenges gives away t",
           solve(cols, rhs, t) && std::equal(t.begin(), t.end(), p.opened->t.begin()));
}

int main(int argc, char **argv) {
    std::string mode = argc > 1 ? argv[1] : "";
    if (mode == "test") {
        test_primitives();
        for (auto &s : SETS)
            if (s.lg < 16) test_protocol(s);
        return failures != 0;
    }
    for (auto &s : SETS) {
        if (mode != "run" || argc < 3 || std::string(argv[2]) != s.name) continue;
        Period p(s, 1);
        bool all = p.consistent();
        double worst = 0, t0 = now();
        for (int i = 0; i < s.N; i++) all &= p.slots[i].opens && p.accepts(i, p.slots[i], p.header);
        double check = (now() - t0) / s.N;
        for (int i = 0; i < s.N; i++) worst = std::max(worst, sqrt((double)p.norm(i)) / s.beta);
        size_t ans = p.slots[0].answer.size();
        printf("%s: 2^%d gates, %d verifiers, %d slot(s), field X^%d - X - %u\n", s.name, s.lg, s.V, s.N, s.d, p.F.c);
        printf("  all proofs accepted: %s; largest |z| / beta %.2f\n", all ? "yes" : "NO", worst);
        printf("  header %zu bytes, y and U %zu bytes, per proof %.0f bytes\n", p.header.size(), ans,
               ans + p.header.size() / (double)s.N);
        printf("  key %zu bytes: %zu before the challenge, %zu after\n", p.early.size() + p.late.size(), p.early.size(),
               p.late.size());
        printf("  sent to the packer %zu bytes; leaves and salts %zu bytes\n", p.s.rows3() / (size_t)8,
               4 * sizeof(Digest));
        auto &t = p.time;
        fprintf(
            stderr,
            "%s seconds: verifier early %.2f late %.3f; prover header %.2f early products %.3f answer %.3f opening %.2f;"
            " packer header %.3f products %.3f; check %.6f\n",
            s.name, t.early, t.late, t.header, t.read, t.answer, t.open, t.pack, t.products, check);
        return !all;
    }
    return fprintf(stderr, "usage: pcp test | pcp run NAME\n"), 2;
}
