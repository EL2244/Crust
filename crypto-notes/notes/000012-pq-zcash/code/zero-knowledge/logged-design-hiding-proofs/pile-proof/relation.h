// relation.h: a mechanical check that the constraint tables express the relation, for all statements and witnesses of
// one size.
//
// Every bit is a term over named atoms: bits of the statement, the port and the witness. A term is a sum of atoms, of
// products and of output bits of calls, and we hold it as a 64-bit fingerprint, so that a sum of terms is the XOR of
// their fingerprints. A product or a call gets a fresh fingerprint, hashed from those of its inputs.
//
// 1. Each call must have the 75 lane equations that chain its four rows into twelve rounds of Keccak.
// 2. Starting from the witness atoms, an equation with one unknown bit defines that bit. Every bit that is read must
// get defined.
//    The equations that are left are the tests that the tables make.
// 3. The relation is written out again below (spec), by its hash calls and switches and with no reference to the
// equations.
//    Each of its tests must be among those of step 2 (soundness), and every other test must read the statement alone
//    (completeness).
#include <bitset>
#include <unordered_map>
#include <sys/wait.h>
#include <unistd.h>
namespace rel {
typedef u64 F;
typedef std::array<F, 512> Word;
static const F UNK = ~0ULL, ONE = 0x6a09e667f3bcc908ULL;
static u64 mix(u64 x) {
    x ^= x >> 30, x *= 0xbf58476d1ce4e5b9ULL, x ^= x >> 27, x *= 0x94d049bb133111ebULL;
    return x ^ x >> 31;
}
static F hash3(u64 a, u64 b, u64 c) { return mix(mix(mix(a + 0x9e3779b97f4a7c15ULL) + b) + c); }
enum { aPUB = 1, aPORT, aY0, aY1, aK, aIN, aOUT, aNONCE, aSA, aY1C, aRT, aCR, aSIB, aPSI, aBIT, aCARRY, aAND, aCALL };
static F atom(int kind, u64 i, u64 z) { return hash3(kind, i, z); }
static F And(F s, F x) { return !s || !x ? 0 : s == ONE ? x : x == ONE ? s : hash3(aAND, s, x); }
static void perm(const F *in, F *out) { // Keccak-p with twelve rounds, as a free function of its 1,600 input terms
    u64 h0 = 1, h1 = 2;
    for (int z = 0; z < 1600; z++) h0 = mix(h0 + in[z]), h1 = mix((h1 ^ in[z]) * 3 + z);
    for (int z = 0; z < 1600; z++) out[z] = hash3(h0, h1, aCALL + z);
}
struct Call {
    F in[1600], out[1600], s1 = UNK, s2 = UNK, d[512]; // d: In_a + In_b, for a step of a climb
    int known = 0, climb = 0, lanes = 0, line = -1; // line: the next call absorbs the free words Y1 and rt of this line
    Call() { std::fill(in, in + 1600, UNK), std::fill(out, out + 1600, UNK); }
};
static std::vector<F *> ROW;
static std::vector<Call *> CA;
static int node(int h, int a, int i, int s) { return GR(h, i, s) * 64 + a; }
static F *row(int h, int a, int i, int s) {
    F *&r = ROW[node(h, a, i, s)];
    if (!r) r = new F[1600], std::fill(r, r + 1600, UNK);
    return r;
}
static F *row(Cell c, int lane = 0) { return row(c.h, c.a, c.i, c.s) + 64 * lane; }
static Call *call(int h, int a, int i) {
    Call *&c = CA[node(h, a, i, 0)];
    return c ? c : c = new Call;
}
struct Group { // the 512 equations on bits at one place and plane of a strip, or the 128 of a cross equation
    int h, a, to, pl, e, left;
    std::bitset<512> done;
    char queued;
};
static std::vector<Group> GS;
static std::vector<std::vector<int>> READS;
static std::vector<int> TODO, TT[8][32][16], LT[8][32][16], CT[8][32][16];
static std::unordered_multimap<F, int> TESTS;
static std::set<int> TESTFAM;
static long faults;
static int quiet;
#define FAULT(...) (quiet ? _exit(1), 0 : faults++ < 10 ? printf("  fault: " __VA_ARGS__), puts("") : 0)
static void touch(int n) {
    for (int g : READS[n])
        if (!GS[g].queued && GS[g].left) GS[g].queued = 1, TODO.push_back(g);
}
static void setin(int h, int a, int i, int z, F v) {
    Call *c = call(h, a, i);
    if (c->in[z] != UNK) return (void)FAULT("input defined twice");
    c->in[z] = v;
    if (++c->known == 1600) {
        perm(c->in, c->out);
        touch(node(h, a, i, 3));
        if (c->line >= 0)
            for (int y = 0; y < 1024; y++)
                setin(h, a, i + 1, y, c->out[y] ^ atom(y < 512 ? aY1C : aRT, c->line, y & 511));
    }
    if (c->climb && z < 512) setin(h, a, i, z + 512, v ^ c->d[z]);
}
struct Item {
    F *p;
    int n, i; // n: node to wake if the bit gets defined, or -1 if it is a product or an output; i: the call whose input
              // it is, or -1
};
static void pieces(const Pat &P, F *r, int n, std::vector<Item> *it, int width) {
    for (auto &p : P) {
        if (p.mode != pCOPY && p.mode != pBC || p.dst + p.len > width || p.src + (p.mode == pBC ? 1 : p.len) > 1600) {
            FAULT("piece");
            continue;
        }
        for (int j = 0; j < p.len; j++) it[p.dst + j].push_back({r + p.src + (p.mode == pBC ? 0 : j), n, -1});
    }
}
static void examine(int id) {
    Group &g = GS[id];
    static std::vector<Item> it[512];
    static F k[512], tmp[8][512];
    static int fam[8];
    int w = g.e < 0 ? 512 : 128, nt = 0;
    for (int j = 0; j < w; j++) it[j].clear(), k[j] = 0;
    if (g.e >= 0) {
        fam[0] = fam[1] = CI.efam[g.e];
        for (u32 q = e0[g.e]; q < e1[g.e]; q++) {
            End &x = CI.E[q];
            pieces(CI.xp[x.pat], row(x.h, x.a, x.i, x.s), node(x.h, x.a, x.i, x.s), it, 128);
        }
        for (u32 q = r0[g.e]; q < r1[g.e]; q++) {
            Rhs &x = CI.R[q];
            for (int j = 0; j < 128; j++)
                k[j] ^= x.kind == rCONST ? (x.w[j >> 6] >> (j & 63) & 1 ? ONE : 0)
                                         : atom(x.kind == rPUB ? aPUB : aPORT, x.idx, j);
        }
    } else {
        int c = CI.cls[g.h][g.a];
        for (int u = 0; u < 8; u++) fam[u] = FT[c][g.to][g.pl][u];
        for (int q : TT[c][g.to][g.pl]) {
            Term &t = CI.T[q];
            if (t.y < yIa) continue; // the junctions, step 1
            int n = node(g.h, g.a, t.i, t.s);
            auto lanes = [&](F *p, int lo, int hi, int wake, int i) { // lanes lo..hi of the symbol, starting at p
                for (int j = 64 * lo; j < 64 * hi + 64; j++) it[j + 64 * t.sh].push_back({p + j - 64 * lo, wake, i});
            };
            if (t.y == yAN) {
                F *x = row(g.h, g.a, t.i, t.s), *o = tmp[nt++];
                for (int j = 0; j < 512; j++) {
                    F s = SW1 ? x[1536] : x[j], y = x[512 + j];
                    o[j] = s == UNK || y == UNK || x[j] == UNK ? UNK : And(s, SW1 ? x[j] ^ y : y);
                }
                lanes(o, 0, 7, -1, -1);
                continue;
            }
            Call *c = call(g.h, g.a, t.i);
            if (t.y <= yI24 && t.s == 0)
                lanes(c->in + 512 * (t.y - yIa), 0, t.y == yI24 ? 0 : 7, n, t.i);
            else if (t.y >= yOa && t.y <= yOg && t.s == 3) {
                static const int lo[7] = {0, 2, 4, 8, 16, 17, 24}, hi[7] = {1, 3, 7, 15, 16, 23, 24};
                int y = t.y - yOa;
                lanes(c->out + 64 * lo[y], lo[y] & 7, hi[y] & 7, -1, -1);
            } else if (t.y == yMX && t.s == 0 && c->climb) {
                F *o = tmp[nt++];
                for (int j = 0; j < 512; j++) o[j] = c->s1 == UNK ? UNK : And(c->s1, c->d[j]);
                lanes(o, 0, 7, -1, -1);
            } else if (t.y == ySL && t.s == 0) {
                F *o = tmp[nt++];
                *o = c->s1 == UNK || c->s2 == UNK ? UNK : And(c->s1, c->s2);
                for (int j = 0; j < 64; j++) {
                    it[64 * t.sh + j].push_back({o, -1, -1});
                    it[64 * t.sh + 64 + j].push_back({&c->s2, n, -1});
                    it[64 * t.sh + 128 + j].push_back({&c->s1, n, -1});
                }
            } else
                FAULT("symbol %d in phase %d", t.y, t.s);
        }
        for (int q : LT[c][g.to][g.pl]) {
            Loc &l = CI.L[q];
            pieces(CI.lp[l.pat], row(g.h, g.a, l.i, l.s), node(g.h, g.a, l.i, l.s), it, 512);
        }
        for (int q : CT[c][g.to][g.pl])
            for (int j = 0; j < 512; j++) k[j] ^= CI.C[q].w[j >> 6] >> (j & 63) & 1 ? ONE : 0;
    }
    std::set<int> wake;
    for (int j = 0; j < w; j++) {
        if (g.done[j]) continue;
        F v = k[j];
        Item *u = 0;
        int unknown = 0;
        auto &x = it[j];
        for (size_t q = 0; q < x.size(); q++) {
            if (*x[q].p != UNK) {
                v ^= *x[q].p;
                continue;
            }
            int m = 0, first = 1;
            for (size_t r = 0; r < x.size(); r++)
                if (x[r].p == x[q].p) m++, first &= r >= q;
            if (m & 1 && first) unknown++, u = &x[q];
        }
        int f = fam[j >> 6];
        if (unknown > 1 || unknown && (u->n < 0 || TESTFAM.count(f))) continue;
        g.done[j] = 1, g.left--;
        if (!unknown) {
            if (v) TESTS.insert({v, f});
            continue;
        }
        if (u->i >= 0)
            setin(g.h, g.a, u->i, u->p - call(g.h, g.a, u->i)->in, v);
        else
            *u->p = v;
        wake.insert(u->n);
    }
    for (int n : wake) touch(n);
}
static void junctions() { // step 1
    for (int c = 0; c < 8; c++) {
        std::map<std::array<int, 3>, std::vector<std::array<int, 4>>> at; // lane address -> (kind, place, phase, lane)
        for (int to = 0; to < 32; to++)
            for (int pl = 0; pl < 16; pl++) {
                for (int q : TT[c][to][pl]) {
                    Term &t = CI.T[q];
                    for (int u = 0; u < 8; u++)
                        if (UM[t.y] >> u & 1)
                            at[{to, pl, u + t.sh}].push_back(
                                {t.y < yIa ? t.y >> 2 : 2, t.i, t.s, t.y < yIa ? 8 * (t.y & 3) + u : 0});
                }
                for (int q : LT[c][to][pl])
                    for (auto &p : CI.lp[CI.L[q].pat])
                        for (int u = p.dst >> 6; u <= (p.dst + p.len - 1) >> 6; u++) at[{to, pl, u}].push_back({2});
                for (int q : CT[c][to][pl])
                    for (int u = 0; u < 8; u++)
                        if (CI.C[q].w[u]) at[{to, pl, u}].push_back({2});
            }
        std::set<std::array<int, 3>> seen;
        for (auto &[ad, v] : at) {
            std::sort(v.begin(), v.end());
            if (v[0][0] == 2) continue;
            if (v.size() != 2 || v[0][0] != 0 || v[1][0] != 1 || v[0][1] != v[1][1] || v[0][2] + 1 != v[1][2] ||
                v[0][3] != v[1][3])
                FAULT("junction at class %d place %d plane %d lane %d", c, ad[0], ad[1], ad[2]);
            else
                seen.insert({v[0][1], v[0][2], v[0][3]});
        }
        int n[32] = {};
        for (auto &s : seen) n[s[0]]++;
        for (int to = 0; to < 32; to++)
            for (int pl = 0; pl < 16; pl++) {
                for (int q : TT[c][to][pl])
                    if ((CI.T[q].y == yAN) != (n[CI.T[q].i] == 0) || n[CI.T[q].i] % 75)
                        FAULT("class %d place %d: %d junction lanes", c, CI.T[q].i, n[CI.T[q].i]);
                for (int q : LT[c][to][pl])
                    if (n[CI.L[q].i]) FAULT("linear read of a call");
            }
        for (auto &x : CI.E)
            if (CI.cls[x.h][x.a] == c && n[x.i] || x.byp) FAULT("cross read of a call");
    }
    u64 A[25], B[25], D[25]; // the symbols that go back one round invert chi and the linear layer
    for (int z = 0; z < 1600; z++) {
        memset(A, 0, 200);
        A[z >> 6] = 1ULL << (z & 63);
        lin(A, B), linv(B, D);
        if (memcmp(A, D, 200)) FAULT("linv");
    }
    for (int l = 0; l < 25; l++)
        for (int x = A[l] = 0; x < 32; x++) A[l] |= (u64)(x >> l % 5 & 1) << x;
    chi(A, B), chv(B, D);
    for (int l = 0; l < 25; l++)
        if ((A[l] ^ D[l]) & 0xffffffff) FAULT("chv");
    for (int h = 0; h < BETA; h++)
        for (int i = 0; i < 32; i++)
            for (int r = 0; r < 12; r++)
                if (rcix(h, i, r / 3, r % 3) != 12 + r) FAULT("round constant");
}
static void words(F *p, int kind, u64 i, int n = 512) {
    for (int z = 0; z < n; z++) p[z] = atom(kind, i, z);
}
static void solve() { // step 2
    READS.assign(NGR * 64, {});
    auto add = [](int h, int a, int to, int pl, int e, std::set<int> r) {
        for (int n : r) READS[n].push_back(GS.size());
        TODO.push_back(GS.size());
        GS.push_back({h, a, to, pl, e, e < 0 ? 512 : 128, {}, 1});
    };
    for (int h = 0; h < BETA; h++)
        for (int a = 0; a < 64; a++)
            for (int to = 0; to < 32; to++)
                for (int pl = 0; pl < 16; pl++) {
                    int c = CI.cls[h][a];
                    std::set<int> r;
                    for (int q : TT[c][to][pl])
                        if (CI.T[q].y >= yIa) r.insert(node(h, a, CI.T[q].i, CI.T[q].s));
                    for (int q : LT[c][to][pl]) r.insert(node(h, a, CI.L[q].i, CI.L[q].s));
                    if (r.size() || CT[c][to][pl].size()) add(h, a, to, pl, -1, r);
                }
    for (u32 e = 0; e < CI.ne; e++)
        if (CI.efam[e] != DELF) {
            std::set<int> r;
            for (u32 q = e0[e]; q < e1[e]; q++) r.insert(node(CI.E[q].h, CI.E[q].a, CI.E[q].i, CI.E[q].s));
            add(0, 0, 0, 0, e, r);
        }
    // where the witness lies
    for (int i = 0; i < GN; i++) {
        Cell g = S(i, 0), r = S(i, 1);
        words(row(g, 0), aY0, i), words(row(g, 8), aY1, i), words(row(g, 16), aK, i);
        words(row(r, 0), aIN, i), words(row(r, 8), aOUT, i), words(row(r, 24), aNONCE, i, 32);
        for (int z = 0; z < 512; z++)
            setin(g.h, g.a, g.i + 1, z, atom(aSA, i, z)), setin(g.h, g.a, g.i + 5, z, atom(aCR, i, z));
        call(g.h, g.a, g.i + 3)->line = i;
        for (int j = 0; j < 3; j++) { // the sibling is the word climbed so far plus d
            Call *c = call(g.h, g.a, g.i + 6 + j);
            c->climb = 1, words(c->d, aSIB, 3 * i + j);
        }
        words(row(Kc(i, 1), 0), aPSI, i);
    }
    for (int z = 0; z < 512; z++) row(S(0, 2), 8)[z] = atom(aCARRY, 0, z) ^ (SW1 ? 0 : atom(aIN, 0, z));
    for (int n = 0; n < 2; n++)
        for (size_t q = 0; q < SW_[n].size(); q++) {
            *row(SW_[n][q].a, SW1 ? 24 : 0) = atom(aBIT, n, q);
        }
    while (TODO.size()) {
        int g = TODO.back();
        TODO.pop_back();
        GS[g].queued = 0;
        examine(g);
    }
    long open = 0;
    for (auto &g : GS) open += g.left;
    if (open) FAULT("%ld equations on bits read a bit that nothing defines", open);
}
// ---- step 3: the relation
static long matched;
static void test(F v, const char *what, int i) {
    auto t = TESTS.find(v);
    if (t == TESTS.end()) return (void)FAULT("the tables lack the test '%s' at %d", what, i);
    TESTS.erase(t), matched++;
}
static Word W(int kind, u64 i) {
    Word w;
    return words(w.data(), kind, i), w;
}
static Word pubw(int first) {
    Word w;
    for (int z = 0; z < 512; z++) w[z] = atom(aPUB, first + z / 128, z % 128);
    return w;
}
static Word operator^(Word a, const Word &b) {
    for (int z = 0; z < 512; z++) a[z] ^= b[z];
    return a;
}
static Word times(F s, Word a) {
    for (F &x : a) x = And(s, x);
    return a;
}
// TurboSHAKE256 with domain byte 0x1F on pairs of words, eight zero bytes after each pair but the last, then a number
// of 51 bits and a tag of 5
static Word H(std::vector<Word> w, u64 tag, u64 number, const F *low = 0, int nlow = 0) {
    static F A[1600], B[1600];
    std::fill(A, A + 1600, 0);
    for (size_t p = 0; p < w.size(); p += 2) {
        for (int z = 0; z < 512; z++) A[z] ^= w[p][z], A[512 + z] ^= w[p + 1][z];
        if (p + 2 == w.size())
            for (int z = 0; z < 64; z++)
                A[1024 + z] ^=
                    ((number | tag << 51 | (0x1FULL ^ 0x80) << 56) >> z & 1 ? ONE : 0) ^ (z < nlow ? low[z] : 0);
        perm(A, B);
        memcpy(A, B, sizeof A);
    }
    Word o;
    return memcpy(o.data(), A, sizeof o), o;
}
static Word at(F *p) {
    Word w;
    return memcpy(w.data(), p, sizeof w), w;
}
static void spec() {
    Word zero{}, c = W(aCARRY, 0);
    std::multiset<Word> wires[2];
    for (int i = 0; i < GN; i++) {
        F num[34], nonce[32]; // n, g, e in bits 0 to 32, with g from bit 12; bit 33 marks the first line of a ring
        for (int z = 0; z < 34; z++) num[z] = atom(aPUB, uN + i, z);
        words(nonce, aNONCE, i, 32);
        Word pt = H({W(aSA, i), W(aY0, i), W(aY1, i), W(aK, i), W(aIN, i), W(aOUT, i), W(aY1C, i), W(aRT, i)}, 31,
                    9ULL << 40, num, 33);
        Word x = H({W(aCR, i), pt}, 31, 10ULL << 40);
        for (int j = 0; j < 3; j++) { // bit j of g puts x on the left or the right
            Word d = W(aSIB, 3 * i + j), left = x ^ times(num[12 + j], d);
            x = H({left, left ^ d}, 31, 11ULL << 40 | (u64)(j + 1) << 32, nonce, j == 2 ? 32 : 0);
        }
        Word d1 = x ^ pubw(uD + 4 * i);
        for (int z = 0; z < 496; z++) test(d1[z], "d1", i);
        // c is the word in of the latest first line before i. The line before i ends its ring if i is a first line
        Word turn = times(num[33], W(aIN, i) ^ c), link = W(aOUT, (i + GN - 1) % GN) ^ W(aIN, i) ^ turn;
        for (F v : link) test(v, "link", i);
        c = c ^ turn;
        wires[0].insert(W(aY0, i)), wires[0].insert(W(aY1, i)), wires[1].insert(W(aK, i));
    }
    for (F v : c ^ W(aCARRY, 0)) test(v, "the last ring closes", 0);
    auto take = [&](int n, const Word &w, int i) {
        auto f = wires[n].find(w);
        if (f == wires[n].end()) return (void)FAULT("network %d: no such wire at %d", n, i);
        wires[n].erase(f);
    };
    for (int n = 0; n < 2; n++) // each switch takes two wires and gives two. The cells only say which two
        for (size_t q = 0; q < SW_[n].size(); q++) {
            Sw &s = SW_[n][q];
            Word a = at(SW1 ? row(s.a, 0) : row(s.s, 8 * s.a.s)), b = at(row(s.a, 8));
            if (!SW1) b = b ^ a;
            take(n, a, q), take(n, b, q);
            Word z = times(atom(aBIT, n, q), a ^ b);
            wires[n].insert(a ^ z), wires[n].insert(b ^ z);
        }
    Word port = zero;
    std::vector<Word> six;
    for (int t = 0; t < GN; t++) {
        for (int j = 0; j < 3; j++) {
            Word y = j < 2 ? at(row(Kc(t, 0), 8 * j)) : W(aPSI, t);
            if (j < 2) take(0, y, 2 * t + j);
            Word name = H({y, zero}, 12, j == 2);
            name[0] = name[1] ^ ONE; // bit 0 of a name is the complement of bit 1
            name = name ^ pubw(j < 2 ? uF + 4 * t + 2 * j : uS + 2 * t);
            for (int z = 0; z < 256; z++) test(name[z], j < 2 ? "nf" : "psi", t);
            six.push_back(y);
        }
        Word k = at(row(Kc(t, 0), 16));
        take(1, k, t);
        for (F v : H({W(aPSI, t), pubw(uO + 4 * t)}, 31, 12ULL << 40) ^ k) test(v, "pair", t);
        if (t & 1) port = H({port, H(six, 31, 13ULL << 40)}, 31, 14ULL << 40), six.clear();
    }
    if (wires[0].size() + wires[1].size()) FAULT("wires left over");
    for (int z = 0; z < 512; z++) test(port[z] ^ atom(aPORT, tB + z / 128, z % 128), "port", 0);
}
// dropT, dropL, dropC: a term, a linear read or a constant left out of the tables, for the controls
static long run(int dropT = -1, int dropL = -1, int dropC = -1) {
    ROW.assign(NGR * 64, 0), CA.assign(NGR * 64, 0);
    for (int q = 0; q < CI.T.size(); q++)
        if (q != dropT && CI.T[q].fam != DELF) TT[CI.T[q].cl][CI.T[q].to][CI.T[q].pl].push_back(q);
    for (int q = 0; q < CI.L.size(); q++)
        if (q != dropL && CI.L[q].fam != DELF) LT[CI.L[q].cl][CI.L[q].to][CI.L[q].pl].push_back(q);
    for (int q = 0; q < CI.C.size(); q++)
        if (q != dropC && CI.C[q].fam != DELF) CT[CI.C[q].cl][CI.C[q].to][CI.C[q].pl].push_back(q);
    for (auto f : {"d1", "link", "nf", "psi", "pair out", "port"}) TESTFAM.insert(fam(f));
    if (CI.P.size() + CI.O.size()) FAULT("tables of another kind");
    junctions();
    solve();
    long made = TESTS.size();
    spec();
    std::set<F> zeros; // bits of the statement that its format leaves 0
    for (int i = 0; i < GN; i++) {
        for (int z = 112; z < 128; z++) zeros.insert(atom(aPUB, uD + 4 * i + 3, z));
        for (int z = 34; z < 128; z++) zeros.insert(atom(aPUB, uN + i, z));
    }
    long format = 0;
    for (auto &t : TESTS)
        if (zeros.count(t.first))
            format++;
        else
            FAULT("a further test, in [%s]", CI.fam[t.second]);
    long bits = 0, calls = 0;
    for (auto &g : GS) bits += g.e < 0 ? 512 : 128;
    for (Call *c : CA) calls += !!c;
    if (!quiet)
        printf(
            "tables against the relation: %ld calls; %ld tests on bits, of which %ld are the relation's and %ld fix unused bits of the statement; faults %ld\n",
            calls, made, matched, format, faults);
    return faults;
}
// each control changes the tables in one place, in a process of its own
template <class T> static int caught(int n, T change, int jobs) {
    int hit = 0, busy = 0, st;
    std::map<int, int> who;
    auto reap = [&] {
        int p = wait(&st);
        busy--;
        if (WIFEXITED(st) && WEXITSTATUS(st) == 1)
            hit++;
        else
            printf("  not caught: %d\n", who[p]);
    };
    for (int q = 0; q < n; q++) {
        if (busy == jobs) reap();
        fflush(stdout);
        int p = fork();
        if (!p) quiet = 1, _exit(change(q) > 0);
        who[p] = q, busy++;
    }
    while (busy) reap();
    return hit;
}
}
int p_relation(int controls, int jobs) {
    using namespace rel;
    if (controls) {
        int n;
        printf("controls caught: family left out %d",
               caught(n = CI.fam.size(), [](int q) { return DELF = q, run(); }, jobs));
        printf(" of %d, term left out %d", n, caught(CI.T.size(), [](int q) { return run(q); }, jobs));
        printf(" of %zu, linear read left out %d", CI.T.size(),
               caught(CI.L.size(), [](int q) { return run(-1, q); }, jobs));
        printf(" of %zu, constant left out %d", CI.L.size(),
               caught(CI.C.size(), [](int q) { return run(-1, -1, q); }, jobs));
        printf(" of %zu, constant with a bit changed %d", CI.C.size(),
               caught(CI.C.size(), [](int q) { return CI.C[q].w[0] ^= 1ULL << mix(q) % 64, run(); }, jobs));
        auto shorter = [](std::vector<Pat> &v, int q) { // piece q of all patterns loses its last bit
            for (auto &p : v)
                for (auto &x : p)
                    if (!q--) x.len--;
            return run();
        };
        int a = 0, b = 0;
        for (auto &p : CI.lp) a += p.size();
        for (auto &p : CI.xp) b += p.size();
        printf(" of %zu, local piece shortened %d", CI.C.size(),
               caught(a, [&](int q) { return shorter(CI.lp, q); }, jobs));
        printf(" of %d, cross piece shortened %d", a, caught(b, [&](int q) { return shorter(CI.xp, q); }, jobs));
        printf(" of %d, end of a cross equation moved to another strip %d", b,
               caught(controls, [](int q) { return CI.E[mix(q + 1) % CI.E.size()].a ^= 1 << q % 6, run(); }, jobs));
        auto other = [](int q) { // another public word, or a constant without its bit
            Rhs &x = CI.R[mix(q + 1) % CI.R.size()];
            return x.idx ^= 1, x.w[0] ^= 1, run();
        };
        printf(" of %d, public word or constant changed %d of %d\n", controls, caught(controls, other, jobs), controls);
    }
    return run();
}
