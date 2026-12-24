// verifiers.cpp: tests of the verifier's list of operations, which the circuit holds for each child.
// usage: verifiers folder runs. Writes strings for plain_verifier to the folder.
#include <string>
#include "step.h"

static const Prog &V = PT;
static VK v;
static u32 run(const VK &proof, std::function<bool(const K *, u32, int, K *)> hash = nullptr) {
    v.assign(V.nv, 0);
    v[1] = IVK[0], v[2] = IVK[1];
    Io io;
    io.s[0] = proof.data(), io.n[0] = proof.size(), io.psi = psiq, io.F = feval, io.H = hash;
    return V.run(io, v.data());
}
static void save(const char *folder, const char *name, int i, const VK &proof) {
    std::string path = std::string(folder) + "/" + name + std::to_string(i) + ".bin";
    FILE *f = fopen(path.c_str(), "wb");
    if (!f || fwrite(proof.data(), 16, proof.size(), f) != proof.size() || fclose(f))
        DIE("cannot write %s", path.c_str());
}

int main(int argc, char **argv) {
    if (argc != 3) DIE("usage: verifiers folder runs");
    P.nl = 11;
    setup(1, 0);
    world(30, 25, 40);
    // where each word that the verifier reads lies in the proof
    vector<int> at(V.nv, -1), counters;
    int length = 0;
    for (auto &o : V.ops) {
        if (o.t == IN) {
            if (o.fam) counters.push_back(length);
            at[o.v] = length++;
        }
        if (o.t == PLACE) length += 8;
    }

    // 1. Every word of an honest proof and every digest is used. Grinding refuses by chance, so it is not counted.
    const u32 others = ~(1u << F_GR);
    VK honest = merge(mkleaf(1, 2), mkleaf(3, 3), 4).pf;
    printf("honest proof of %d words: result %x\n", length, run(honest));
    int refused = 0;
    for (int i = 0; i < length; i++) {
        VK p = honest;
        p[i] ^= rk();
        refused += (run(p) & others) != 0;
    }
    printf("one word of the proof changed: %d of %d refused by a test other than grinding\n", refused, length);
    int passed = 0;
    for (int i = 0; i < 800; i++) {
        VK p = honest;
        p[counters.back()] ^= rk();
        passed += run(p) == 0;
    }
    printf("the last counter changed: accepted about once in %.0f\n", 800. / passed);
    refused = 0;
    int calls = V.calls.size();
    for (int i = 0; i < 2 * calls; i++) {
        int n = 0;
        refused += run(honest,
                       [&](const K *x, u32 type, int J, K *y) {
                           hash1(x, type, J, y);
                           if (n++ == i / 2) y[i % 2] ^= rk();
                           return true;
                       }) & others
                       ? 1
                       : 0;
    }
    printf("one word of a digest changed: %d of %d refused by a test other than grinding\n", refused, 2 * calls);

    // 2. Random strings on which the three algebraic tests are made to pass. The values v and p are set to f(Z) and
    // Psi(T), the counters are searched until the addresses are in range, and one word of an opened column, which no
    // challenge depends on, is solved for so that the last equation holds. Paths and grinding fail.
    auto source = [&](u32 copy) {
        for (auto &o : V.ops)
            if (o.t == DEF && o.v == copy) return V.en[o.e0].a;
        return NO;
    };
    const Op *last = 0;
    for (auto &o : V.ops)
        if (o.t == CHK && o.fam == F_FIN) last = &o;
    int column = 0; // the first word of the first column that is opened at level 1
    for (auto &c : V.calls)
        if (c.tag == P.sh[3].tag(0, 0)) column = at[c.x[0]];
    for (int r = 0; r < atoi(argv[2]); r++) {
        VK p(length);
        for (auto &w : p) w = rk();
        run(p);
        K Z[1312], y[8], T[64];
        V.getz(0, v.data(), Z), feval(Z, y);
        for (int j = 0; j < 8; j++) p[at[source(V.Y[0][j])]] = y[j];
        for (int i = 0; i < P.NT; i++) T[i] = v[V.T[0][i]];
        p[at[V.val[0]]] = psi1(T);
        for (int level = 0; level < 2; level++) {
            int round = level ? 20 : 15; // the rounds that draw places, counted among those with challenges
            const Call *c = 0;
            for (int n = 0; auto &a : V.calls)
                if (a.J == 8 && n++ == round) c = &a;
            run(p);
            K x[10], a[8];
            u32 ix[64];
            for (int j = 0; j < 10; j++) x[j] = v[c->x[j]];
            do x[7] = rk(), hash1(x, c->tag, 8, a);
            while (!getpos(a + 2, P.sh[3 * level], ix));
            p[counters[round]] = x[7];
        }
        run(p);
        save(argv[1], "unsolved", r, p);
        K a = V.ev(*last, v.data()), w = p[column];
        p[column] = w ^ 1;
        run(p);
        p[column] = w ^ mul(a, inv(a ^ V.ev(*last, v.data())));
        u32 f = run(p);
        printf("string %d fails:", r);
        for (int i = 1; i <= F_GAP; i++)
            if (f >> i & 1) printf(" %s", FN[i]);
        puts("");
        save(argv[1], "solved", r, p);
    }
}
