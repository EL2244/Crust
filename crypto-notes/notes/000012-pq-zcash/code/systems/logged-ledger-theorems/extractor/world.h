// world.h: toy world for the merging theorem. h has a trapdoor (first word), so provers open twice at will; G is a lazy
// table; naming of tuples and words is ideal (handles), all else is run
#include <bits/stdc++.h>
using namespace std;
// u: 64-bit word / field element; uu: 128-bit intermediate for products
typedef unsigned long long u;
typedef __uint128_t uu;
// P: Mersenne prime 2^61-1, the field modulus; CUT: mask of the low 40 bits kept by truncated (cut) hashes
const u P = (1ULL << 61) - 1, CUT = (1ULL << 40) - 1;
// red: reduce a 128-bit value mod P using 2^61 = 1
inline u red(uu x) {
    u r = (u)(x & P) + (u)(x >> 61);
    r = (r & P) + (r >> 61);
    return r >= P ? r - P : r;
}
// Field arithmetic mod P: multiply, add, subtract
inline u mul(u a, u b) { return red((uu)a * b); }
inline u add(u a, u b) {
    u r = a + b;
    return r >= P ? r - P : r;
}
inline u sub(u a, u b) { return a >= b ? a - b : a + P - b; }
// inv: field inverse via Fermat, a^(P-2)
u inv(u a) {
    u r = 1, e = P - 2;
    while (e) {
        if (e & 1) r = mul(r, a);
        a = mul(a, a);
        e >>= 1;
    }
    return r;
}
// mix: splitmix64 finalizer, a 64-bit bijective scrambler
inline u mix(u x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ x >> 31;
}
// S_: RNG state; rnd 64-bit draw, rf uniform field element, pr(p) true with probability p
u S_;
inline u rnd() { return mix(S_ += 0x9e3779b97f4a7c15ULL); }
inline u rf() { return rnd() % P; }
inline bool pr(double p) { return (rnd() >> 11) * 0x1p-53 < p; }
// raw: plain (trapdoor-free) hash of tag t and n words into the field
inline u raw(u t, const u *w, int n) {
    u h = mix(t * 0x9e3779b97f4a7c15ULL + n);
    while (n--) h = mix(h ^ *w++) + 0x632be59bd9b4e019ULL;
    return h % P;
}
inline u raw(u t, initializer_list<u> w) { return raw(t, w.begin(), w.size()); }
// HA: multiplier inside H; HI is used by first() as HA's inverse
const u HA = 0x1234567891abcdeULL;
u HI;
// Call: one logged call of H: tag, digest of the full input, output
struct Call {
    int t;
    u in, out;
};
// LOG: when non-null, every H call is appended here
vector<Call> *LOG;
// Hash domain tags; MS, CH, TP, NM, SH each reserve 4 consecutive tags
enum {
    RT = 1,
    C1,
    MS,
    CH = MS + 4,
    TP = CH + 4,
    CL = TP + 4,
    ND,
    AR_,
    A1,
    AM,
    A2,
    AC,
    AN,
    NM,
    SH = NM + 4,
    NC = SH + 4,
    NN,
    Y_,
    PC_,
    SEC,
    CERT,
    NAT,
    KEY,
    HW,
    FIT
};
// iscut: tags whose outputs are compared only on the low 40 bits (round tops TP+1..3, A1, A2)
inline bool iscut(int t) { return (t > TP && t < TP + 4) || t == A1 || t == A2; }
// H: trapdoored hash HA*(w[0] + raw(rest)), logged if LOG is set
inline u H(int t, const u *w, int n) {
    u o = mul(HA, add(w[0], raw(t, w + 1, n - 1)));
    if (LOG) LOG->push_back({t, raw(99, w, n), o});
    return o;
}
inline u H(int t, initializer_list<u> w) { return H(t, w.begin(), w.size()); }
// first: trapdoor; solves for the first word that makes H(t, w) equal target tg
inline u first(int t, const u *w, int n, u tg) { return sub(mul(HI, tg), raw(t, w + 1, n - 1)); }
inline u first(int t, initializer_list<u> w, u tg) { return first(t, w.begin(), w.size(), tg); }
// other: value equal to d on the low 40 bits, with different nonzero bits above
inline u other(u d) { return (d & CUT) | (1 + rnd() % ((1ULL << 20) - 1)) << 40; }
// pairs: compare two call logs; bit 1 = full collision of H, bit 2 = collision on the 40 cut bits
int pairs(const vector<Call> &a, const vector<Call> &b) {
    int r = 0;
    for (auto &x : a)
        for (auto &y : b)
            if (x.t == y.t && x.in != y.in) {
                if (x.out == y.out)
                    r |= 1;
                else if (iscut(x.t) && !((x.out ^ y.out) & CUT))
                    r |= 2;
            }
    return r;
}
// K1 x K2: per-slot word block; BW = K1*K2 words per slot; CB: slots per node
const int K1 = 6, K2 = 9, BW = 54, CB = 3;
// R: number of challenges a round, one of them bad. DL sets the growth in up(). CTL > 0 names the rule deleted
// (laws.py)
int R = 8, DL = 1, CTL;
// The chances of each way to cheat, set on the command line; adversary.h uses them
double pt, pd, pc, pl, pf, ph, pk, pv, ps, pz, phd, pcut, qo;
long long runs;
// up: size s plus ceil(s/DL), the per-level growth of declared sizes
inline int up(int s) { return s + (s + DL - 1) / DL; }
// sec: i-th secret field element derived from seed s
inline u sec(u s, int i) { return raw(SEC, {s, (u)i}); }
// haswit: a pc value with even low bit means a witness exists
inline bool haswit(u pc_) { return !(pc_ & 1); }
// ev3: evaluate f[0] + f[1] z + f[2] z^2
inline u ev3(const u *f, u z) { return add(f[0], mul(z, add(f[1], mul(z, f[2])))); }
// tuple_: six witness words from seed s, with f[0] + f[3] = xh
void tuple_(u s, u xh, u *f) {
    f[0] = sec(s, 0);
    f[1] = sec(s, 1);
    f[2] = sec(s, 2);
    f[3] = sub(xh, f[0]);
    f[4] = sec(s, 3);
    f[5] = sec(s, 4);
}
// rel: toy relation: w0+w1 = x+g, y = hash of w0, p = hash of (w0, w1)
bool rel(u x, int g, u y, u p, u w0, u w1) {
    return add(w0, w1) == add(x, g) && y == raw(Y_, {w0}) && p == raw(PC_, {w0, w1});
}
// Layouts of bodies, by word offset (ga: a guess of the one bad challenge of a round):
// leaf: 0-8 (nonce, sibling, c_i) x 3 | 9 key, y, pad, pc, ga1, 4 tops | 18 pad, seed, xh, ga2 | 22 pad, g0-2 |
//   27 (salt, c0, c1, sib) x 2
// approval: 0 key, rt, ms, c1 | 4 pad, pc, ga1, 2 tops | 9 pad, ga2 | 11 (salt, val, sib) x 2
// node: 0 pad, ga1, 3 tops | 5 pad, ga2, g | 8 pad, ga3 | 10 sib x 3 | 13 (salt, handle, adj, sib) x 2
// LR: leaf proof: statement x, round digests d, links lk, challenge big, bad challenges lam, opened positions pos
struct LR {
    u x, d[3], lk[3], big;
    int s[3], lam[2], pos[2], C, tch;
};
// GR: group: leaf proof f, group index g, flags, two bodies, two heads, columns
struct GR {
    int f, g, ok, vic;
    u b[2][36], hd[2][5], col[8][3];
};
// AP: approval proof: message m, digests, links, challenge, two bodies, held opening, columns
struct AP {
    u m, d[2], lk[2], big, b[2][18], held[9], col[4][2];
    int s[2], lam[2], pos[2], ok, tch;
};
// NR: node: per-slot type/index/size/name/native value, roots, links, point a,b_, evaluation om, words W
struct NR {
    int src, ty[CB], ix[CB], pi[CB], dep[3], j[3], s[3], lam[3], pos[2], ok, tw, cr[CB], val[3][CB];
    u nm[CB], nv[CB], rt[3], lk[3], psi, om, a[K1], b_[CB * K2], b[2][21], hw[3], col[6][3], W[3][CB * BW];
};
struct Item {
    int k, id, c, par, rec, bw;
}; // k 0 group, 1 approval, 2 node slot; par -1 = top or full item, bw = its body
// Occ: one occurrence of a group: group index, pair, parent, body and head indices
struct Occ {
    int gi, pair, par, bw, hd;
};
// View: a block or object: its top node, slot contents, body, full-item and head indices
struct View {
    int top, m3, mc[CB], bw, full, hd;
};
// W0: the world: leaf proofs, groups, approvals, nodes, keys and the ideal name table
struct W0 {
    LR L[4];
    GR G[5];
    AP A[4];
    NR N[4];
    u key[80];
    struct {
        u k, v;
    } nmt[24];
    int nn, n, Q;
    // name: ideal naming; fresh random handle the first time key k is seen
    u name(u k) {
        for (int i = 0; i < nn; i++)
            if (nmt[i].k == k) return nmt[i].v;
        assert(nn < 24);
        nmt[nn] = {k, rf()};
        return nmt[nn++].v;
    }
    // nkey: naming key of a slot content: node from last link and native values, else leaf/approval links
    u nkey(int ty, int ix) {
        if (ty == 3) return raw(KEY, {3, N[ix].lk[2], N[ix].nv[0], N[ix].nv[1], N[ix].nv[2]});
        auto &g = G[ix];
        return raw(KEY, {(u)ty, L[g.f].lk[2], ty == 2 ? A[g.f].lk[1] : 0, (u)g.g});
    }
    // qL, qA, qN: query key of round i of a leaf, approval or node proof (stem plus earlier links)
    u qL(LR &r, int i) {
        return raw(KEY, {10, (u)i, r.x, r.d[0], i > 0 ? r.d[1] : 0, i > 1 ? r.d[2] : 0, i ? r.lk[i - 1] : 0});
    }
    u qA(AP &r, int i) { return raw(KEY, {11, (u)i, r.m, r.d[0], i ? r.d[1] : 0, i ? r.lk[0] : 0}); }
    u qN(NR &r, int i) {
        u h = raw(KEY, {12, (u)i, r.rt[i], (u)r.dep[i], (u)r.j[i], i ? r.lk[i - 1] : 0, i == 2 ? r.om : 0});
        if (!i)
            for (int c = 0; c < CB; c++) h = raw(KEY, {h, (u)r.ty[c], (u)r.pi[c], r.nm[c]});
        return h;
    }
    // top: round-i top hash of a leaf; group parity orders commitment and sibling
    u top(int i, int g, u no, u sib, u c) { return g & 1 ? H(TP + 1 + i, {no, sib, c}) : H(TP + 1 + i, {no, c, sib}); }
    // hashL: recompute round i's commitment in a leaf body and match its cut top against digest d[i]
    bool hashL(int gi, const u *b, int i) {
        auto &r = L[G[gi].f];
        u c = i ? H(CH + i, {b[3 * i - 1], H(MS + i, b + 14 + 4 * i, 4)}) : H(C1, {b[9], r.x, b[10], H(RT, b + 11, 7)});
        return c == b[3 * i + 2] && (top(i, G[gi].g, b[3 * i], b[3 * i + 1], c) & CUT) == r.d[i];
    }
    // path: check one column hash and its sibling step up to the value t
    static bool path(int tc, int tn, const u *c, int n, int p, u t) {
        u l = H(tc, c, n);
        return (p & 1 ? H(tn, {c[n], l}) : H(tn, {l, c[n]})) == t;
    }
    // chkL: Check of a leaf group body: three rounds, two opened columns, then the relation on the tuple
    bool chkL(int gi, const u *b) {
        auto &g = G[gi];
        auto &r = L[g.f];
        for (int i = 0; i < 3; i++)
            if (!hashL(gi, b, i)) return 0;
        for (int q = 0; q < 2; q++) {
            const u *c = b + 27 + 4 * q;
            int p = r.pos[q];
            if (!path(CL, ND, c, 3, p, b[14 + p / 2]) || add(c[1], mul(r.big, c[2])) != ev3(b + 23, p + 1)) return 0;
        }
        if (b[13] == (u)r.lam[0] || b[21] == (u)r.lam[1]) return 1;
        u f[6];
        tuple_(b[19], b[20], f);
        for (int i = 0; i < 3; i++)
            if (add(f[i], mul(r.big, f[3 + i])) != b[23 + i]) return 0;
        return rel(r.x, g.g, b[10], b[12], f[0], f[3]);
    }
    // openH: check a head (5 words) against the leaf's round-0 digest
    bool openH(int gi, const u *h) {
        auto &r = L[G[gi].f];
        return (top(0, G[gi].g, h[3], h[4], H(C1, {h[0], r.x, h[1], h[2]})) & CUT) == r.d[0];
    }
    // hashA / chkA: approval body hashes per round, then two column paths and certificate/challenge test
    bool hashA(int f, const u *b, int i) {
        auto &r = A[f];
        return i ? H(AM, b + 9, 2) == b[2] && (H(A2, {b[2], b[3]}) & CUT) == r.d[1]
                 : H(AR_, b + 4, 5) == b[1] && H(A1, {b[0], r.m, b[1]}) == b[3] && (b[3] & CUT) == r.d[0];
    }
    bool chkA(int f, const u *b) {
        auto &r = A[f];
        if (!hashA(f, b, 0) || !hashA(f, b, 1)) return 0;
        bool t = 1;
        for (int q = 0; q < 2; q++) {
            const u *c = b + 11 + 3 * q;
            if (!path(AC, AN, c, 2, r.pos[q], b[7 + q])) return 0;
            t &= c[1] == r.big || (haswit(b[5]) && c[1] == raw(CERT, {b[5], r.m}));
        }
        return t || b[6] == (u)r.lam[0] || b[10] == (u)r.lam[1];
    }
    // eval: omega = a * W * b_ over all slots of word w
    u eval(const NR &r, const u *w) {
        u s = 0;
        for (int i = 0; i < K1; i++) {
            uu t = 0;
            for (int c = 0; c < CB; c++)
                for (int j = 0; j < K2; j++) t += (uu)w[c * BW + i * K2 + j] * r.b_[c * K2 + j];
            // Fold the 128-bit sum mod P, using 2^64 = 2^3 mod P
            s = add(s, mul(r.a[i], red((uu)red(t >> 64 << 3) + (u)t % P)));
        }
        return s;
    }
    // nat: native value expected for slot c from its name and the node's links
    u nat(NR &r, int c) { return raw(NAT, {r.nm[c], r.lk[1], r.lk[2]}); }
    // hashN: recompute node root rt[i] from body segment i and sibling at depth
    bool hashN(NR &r, const u *b, int i) {
        static const int o[] = {0, 5, 8, 10};
        u h = H(NM + i, b + o[i], o[i + 1] - o[i]);
        return (r.dep[i] ? r.j[i] ? H(SH + i, {b[10 + i], h}) : H(SH + i, {h, b[10 + i]}) : h) == r.rt[i] || CTL == 11;
    }
    static bool fit(u psi, const u *c, u g) { return add(raw(FIT, {c[0]}), mul(psi, c[1])) == g; }
    // chkN: node Check; columns, then find the word by handle in source node and test om = eval
    bool chkN(int ni, const u *b) {
        auto &r = N[ni];
        auto &o = N[r.src];
        for (int i = 0; i < 3; i++)
            if (!hashN(r, b, i)) return 0;
        for (int q = 0; q < 2; q++) {
            const u *c = b + 13 + 4 * q;
            if (!path(NC, NN, c, 3, r.pos[q], b[2 + r.pos[q] / 2]) || !fit(r.psi, c + 1, b[7])) return 0;
        }
        if (b[14] != b[18]) return 0;
        if (b[1] == (u)r.lam[0] || b[9] == (u)r.lam[2]) return 1;
        int w = 0;
        while (w < 3 && o.hw[w] != b[14]) w++;
        if (w == 3) return 0;
        bool cr = 0;
        for (int c = 0; c < CB; c++)
            if (r.ty[c]) {
                if (r.ix[c] < 0 || r.nv[c] != nat(r, c))
                    cr = 1;
                else if (!o.val[w][c] && b[6] != (u)r.lam[1])
                    return 0;
            }
        return (CTL == 3 && cr) || r.om == eval(r, o.W[w]);
    }
    // valid: slice validity by type: 3 node, 1 leaf group, 2 leaf group plus approval with tied word
    bool valid(int ty, int ix, const u *w) {
        return ty == 3 ? chkN(ix, w) : chkL(ix, w) && (ty == 1 || (chkA(G[ix].f, w + 36) && w[12] == w[41]));
    }
};
