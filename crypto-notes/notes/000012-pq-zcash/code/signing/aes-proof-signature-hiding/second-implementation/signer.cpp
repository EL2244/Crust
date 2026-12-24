// Second signer and verifier of suite C. Modes: see run.sh and compare.py
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <string>
#include <set>
#include <map>
#include <array>
#include <chrono>
#include <immintrin.h>
using namespace std;
typedef uint64_t u64;
typedef uint8_t u8;
typedef vector<u64> V;
typedef array<u64, 4> D;
static inline u64 km(u64 a, u64 b) {
    __m128i p = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
    u64 lo = _mm_cvtsi128_si64(p), hi = _mm_extract_epi64(p, 1);
    __m128i q = _mm_clmulepi64_si128(_mm_cvtsi64_si128(hi), _mm_cvtsi64_si128(0x1b), 0);
    u64 l2 = _mm_cvtsi128_si64(q), h2 = _mm_extract_epi64(q, 1);
    return lo ^ l2 ^ h2 ^ (h2 << 1) ^ (h2 << 3) ^ (h2 << 4);
}
struct L {
    u64 a = 0, b = 0;
    L() {}
    L(u64 x, u64 y = 0) : a(x), b(y) {}
    bool z() const { return !(a | b); }
    bool operator==(const L &o) const { return a == o.a && b == o.b; }
};
static inline L operator+(L x, L y) { return L(x.a ^ y.a, x.b ^ y.b); }
static inline L &operator+=(L &x, L y) {
    x = x + y;
    return x;
}
static inline L operator*(L x, L y) {
    u64 bd = km(x.b, y.b);
    return L(km(x.a, y.a) ^ km(bd, 1ULL << 61), km(x.a, y.b) ^ km(x.b, y.a) ^ bd);
}
static inline L mk(L x, u64 k) { return L(km(x.a, k), km(x.b, k)); }
L phi(L x, int j) {
    while (j--) x = x * x;
    return x;
}
u64 kphi(u64 x, int j) {
    while (j--) x = km(x, x);
    return x;
}
L linv(L x) {
    L r(1), s = x;
    for (int i = 1; i < 128; i++) {
        s = s * s;
        r = r * s;
    }
    return r;
}
u8 em(u8 a, u8 b) {
    u8 r = 0;
    while (b) {
        if (b & 1) r ^= a;
        a = (a << 1) ^ ((a >> 7) * 0x1b);
        b >>= 1;
    }
    return r;
}
u8 ep(u8 a, int e) {
    u8 r = 1;
    while (e--) r = em(r, a);
    return r;
}
u64 IM[256], DU[8], BE[32], Wc;
map<u64, u8> UNIM;
u8 SB[256], LI[256];
const u8 LA[8] = {5, 0xfe, 0x7f, 0x5a, 0x78, 0x59, 0xdb, 0x6e};
static L RT[6][16][256];
L rt(int s, L x) {
    L r;
    for (int i = 0; i < 8; i++) {
        r += RT[s][i][(x.a >> 8 * i) & 255];
        r += RT[s][8 + i][(x.b >> 8 * i) & 255];
    }
    return r;
}
u64 Tr(int s, u64 y) {
    u64 r = 0;
    for (int i = 0; i < (64 >> s); i++) {
        r ^= y;
        y = kphi(y, 1 << s);
    }
    return r;
}
u64 pack(const u8 *b) {
    u64 r = 0;
    for (int j = 0; j < 8; j++) r ^= km(IM[b[j]], 1ULL << j);
    return r;
}
void unpack(u64 t, u8 *b) {
    for (int j = 0; j < 8; j++) b[j] = UNIM.at(Tr(3, km(DU[j], t)));
}
bool solve(const u64 *col, u64 tgt, u64 &sol, int from = 0) {
    u64 c[64], t[64];
    int n = 0;
    int pv[64];
    for (int i = from; i < 64; i++) {
        u64 x = col[i], y = 1ULL << i;
        for (int j = 0; j < n; j++)
            if (x >> pv[j] & 1) {
                x ^= c[j];
                y ^= t[j];
            }
        if (x) {
            c[n] = x;
            t[n] = y;
            pv[n] = __builtin_ctzll(x);
            n++;
        }
    }
    sol = 0;
    for (int j = 0; j < n; j++)
        if (tgt >> pv[j] & 1) {
            tgt ^= c[j];
            sol ^= t[j];
        }
    return !tgt;
}
u64 om(u64 p) {
    u64 r = 0;
    for (int i = 0; p >> i; i++)
        if (p >> i & 1) r ^= BE[i];
    return r;
}
void init() {
    u64 g = 0x033ce8beddc8a656ULL, pw[8];
    pw[0] = 1;
    for (int i = 1; i < 8; i++) pw[i] = km(pw[i - 1], g);
    for (int b = 0; b < 256; b++) {
        u64 r = 0;
        for (int i = 0; i < 8; i++)
            if (b >> i & 1) r ^= pw[i];
        IM[b] = r;
        UNIM[r] = b;
    }
    for (int a = 0; a < 256; a++)
        for (int b = 0; b < 256; b++)
            if (km(IM[a], IM[b]) != IM[em(a, b)]) {
                puts("embed bad");
                exit(1);
            }
    u64 col[64];
    for (int i = 0; i < 64; i++) {
        u64 r = 0;
        for (int j = 0; j < 8; j++) r |= (u64)UNIM.at(Tr(3, km(1ULL << i, 1ULL << j))) << 8 * j;
        col[i] = r;
    }
    for (int j = 0; j < 8; j++)
        if (!solve(col, 1ULL << 8 * j, DU[j])) {
            puts("dual bad");
            exit(1);
        }
    for (int i = 0; i < 64; i++) col[i] = km(1ULL << i, 1ULL << i) ^ (1ULL << i);
    BE[0] = 1;
    for (int i = 1; i < 32; i++)
        if (!solve(col, BE[i - 1], BE[i], 1)) {
            puts("cantor bad");
            exit(1);
        }
    Wc = BE[8];
    for (int x = 0; x < 256; x++) {
        u8 i = ep(x, 254), s = i;
        for (int k = 1; k < 5; k++) s ^= (u8)((i << k) | (i >> (8 - k)));
        SB[x] = s ^ 0x63;
        u8 y = 0, v = x;
        for (int j = 0; j < 8; j++) {
            y ^= em(LA[j], v);
            v = em(v, v);
        }
        LI[x] = y;
    }
    for (int x = 0; x < 256; x++)
        if (LI[SB[x] ^ 0x63] != ep(x, 254)) {
            puts("la bad");
            exit(1);
        }
    for (int s = 0; s < 6; s++) {
        L bs[128];
        for (int i = 0; i < 128; i++) bs[i] = phi(i < 64 ? L(1ULL << i, 0) : L(0, 1ULL << (i - 64)), 128 - (1 << s));
        for (int i = 0; i < 16; i++)
            for (int b = 0; b < 256; b++) {
                L r;
                for (int k = 0; k < 8; k++)
                    if (b >> k & 1) r += bs[8 * i + k];
                RT[s][i][b] = r;
            }
    }
}
// BLAKE3 compression
static const uint32_t IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                               0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
static inline uint32_t ro(uint32_t x, int n) { return x >> n | x << (32 - n); }
void comp(const uint32_t *cv, const uint32_t *blk, u64 t, uint32_t len, uint32_t fl, uint32_t *o) {
    uint32_t s[16], m[16], n[16];
    memcpy(s, cv, 32);
    memcpy(s + 8, IV, 16);
    s[12] = t;
    s[13] = t >> 32;
    s[14] = len;
    s[15] = fl;
    memcpy(m, blk, 64);
    static const int PM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
    auto g = [&](int a, int b, int c, int d, uint32_t x, uint32_t y) {
        s[a] += s[b] + x;
        s[d] = ro(s[d] ^ s[a], 16);
        s[c] += s[d];
        s[b] = ro(s[b] ^ s[c], 12);
        s[a] += s[b] + y;
        s[d] = ro(s[d] ^ s[a], 8);
        s[c] += s[d];
        s[b] = ro(s[b] ^ s[c], 7);
    };
    for (int r = 0; r < 7; r++) {
        g(0, 4, 8, 12, m[0], m[1]);
        g(1, 5, 9, 13, m[2], m[3]);
        g(2, 6, 10, 14, m[4], m[5]);
        g(3, 7, 11, 15, m[6], m[7]);
        g(0, 5, 10, 15, m[8], m[9]);
        g(1, 6, 11, 12, m[10], m[11]);
        g(2, 7, 8, 13, m[12], m[13]);
        g(3, 4, 9, 14, m[14], m[15]);
        for (int i = 0; i < 16; i++) n[i] = m[PM[i]];
        memcpy(m, n, 64);
    }
    for (int i = 0; i < 8; i++) {
        o[i] = s[i] ^ s[i + 8];
        o[i + 8] = s[i + 8] ^ cv[i];
    }
}
thread_local long calls = 0;
thread_local u64 FMT = 0;
enum { GID, KEY, SID, KC, RND, LEAF, NODE, ROOT, ABS, COIN };
void H(int tag, u64 e, u64 i, u64 f, const D &k, const u64 *b, u64 *o) {
    calls++;
    if (e > 255 || i > 255 || f >> 24) abort();
    u64 a = (14ULL << 54) + ((u64)tag << 48) + (e << 40) + (i << 32) + (tag == 1 ? 0 : FMT << 24) + f;
    comp((const uint32_t *)k.data(), (const uint32_t *)b, a, 64, 27, (uint32_t *)o);
}
D h(int tag, u64 e, u64 i, u64 f, const D &k, const u64 *b) {
    u64 o[8];
    H(tag, e, i, f, k, b, o);
    return D{o[0], o[1], o[2], o[3]};
}
D ch(int tag, u64 e, u64 f, D st, V w) {
    while (w.size() % 8) w.push_back(0);
    for (size_t i = 0; i < w.size() / 8; i++) st = h(tag, e, i, f, st, &w[8 * i]);
    return st;
}
void app(V &v, const D &d) { v.insert(v.end(), d.begin(), d.end()); }
void app(V &v, L x) {
    v.push_back(x.a);
    v.push_back(x.b);
}
void app(V &v, const V &d) { v.insert(v.end(), d.begin(), d.end()); }
// relation
typedef vector<u8> F; // dense form on v (nw) then q (8np+8)
struct Grp {
    int mu;
    vector<F> f;
}; // mu=-1 ->1, else pub index of pair
struct Rel {
    int id, ng, nw, np, nl;
    vector<F> x;
    vector<vector<pair<int, u8>>> xs;
    vector<vector<Grp>> cl;
    int nv() const { return nw + 8 * np + 8; }
};
F fa(F a, const F &b, u8 c = 1) {
    for (size_t i = 0; i < a.size(); i++)
        if (b[i]) a[i] ^= em(b[i], c);
    return a;
}
int U(int b, int r, int i) {
    if (b) {
        if (r >= 3) return 224 + 16 * (r - 3) + i;
        if (r == 2 && i < 4) return 468 + i;
        if (r == 1 && i == 0) return 472;
    }
    return 16 * (r - 1) + i;
}
int sr(int i) { return (i + 4 * (i % 4)) % 16; }
const u8 MC[4] = {2, 3, 1, 1};
Rel relS() {
    Rel R{1, 480, 496, 4, 1};
    int nv = R.nv(), Q = 496, ONE = Q + 32;
    auto e = [&](int i, u8 c = 1) {
        F f(nv, 0);
        f[i] = c;
        return f;
    };
    auto s = [&](int u) {
        F f = e(u);
        f[ONE] = 0x63;
        return f;
    };
    vector<vector<F>> rk(15, vector<F>(16));
    auto T = [&](int r, int i) {
        if (i >= 4) return rk[r][i - 4];
        F f = s(416 + 4 * (r - 2) + i);
        if (i == 0 && r % 2 == 0) f[ONE] ^= ep(2, r / 2 - 1);
        return f;
    };
    for (int i = 0; i < 16; i++) {
        rk[1][i] = e(480 + i);
        rk[14][i] = fa(e(Q + i), s(U(0, 14, sr(i))));
    }
    for (int r = 3; r < 14; r += 2)
        for (int i = 0; i < 16; i++) rk[r][i] = fa(rk[r - 2][i], T(r,i));
    for (int r = 14; r >= 2; r -= 2)
        for (int i = 0; i < 16; i++) rk[r - 2][i] = fa(rk[r][i], T(r,i));
    R.x.assign(480, F(nv, 0));
    vector<int> done(480, 0);
    for (int b = 0; b < 2; b++)
        for (int r = 1; r <= 14; r++)
            for (int i = 0; i < 16; i++) {
                F f = rk[r - 1][i];
                if (r == 1) {
                    if (b && i == 0) f[ONE] ^= 1;
                } else
                    for (int k = 0; k < 4; k++) f = fa(f, s(U(b, r - 1, sr((i & 12) + (i + k) % 4))), MC[k]);
                int u = U(b, r, i);
                if (done[u] && R.x[u] != f) {
                    puts("shared form differs");
                    exit(1);
                }
                done[u] = 1;
                R.x[u] = f;
            }
    for (int r = 2; r <= 14; r++)
        for (int j = 0; j < 4; j++) R.x[416 + 4 * (r - 2) + j] = rk[r - 1][12 + (r % 2 ? j : (j + 1) % 4)];
    Grp g{-1, {}};
    for (int i = 0; i < 16; i++) g.f.push_back(fa(fa(e(208 + sr(i)), e(400 + sr(i))), fa(e(Q + i), e(Q + 16 + i))));
    R.cl = {{g}};
    for (auto &f : R.x) {
        vector<pair<int, u8>> t;
        for (int i = 0; i < nv; i++)
            if (f[i]) t.push_back({i, f[i]});
        R.xs.push_back(t);
    }
    return R;
}
// forward AES, bad = a gate made false (negative test)
void wiresS(const u8 *z, u8 *v, u8 *q, int bad = -1, u8 dl = 1) {
    memset(v, 0, 496);
    auto bx = [&](int u, u8 x) {
        u8 y = SB[x] ^ (u == bad ? dl : 0);
        v[u] = y ^ 0x63;
        return y;
    };
    u8 w[240];
    memcpy(w, z, 32);
    for (int r = 2; r <= 14; r++) {
        u8 *p = w + 16 * r;
        for (int j = 0; j < 4; j++) p[j] = p[j - 32] ^ bx(416 + 4 * (r - 2) + j, p[-4 + (r % 2 ? j : (j + 1) % 4)]);
        if (r % 2 == 0) p[0] ^= ep(2, r / 2 - 1);
        for (int j = 4; j < 16; j++) p[j] = p[j - 32] ^ p[j - 4];
    }
    for (int b = 0; b < 2; b++) {
        u8 s[16], t[16];
        for (int i = 0; i < 16; i++) s[i] = w[i];
        s[0] ^= b;
        for (int r = 1; r <= 14; r++) {
            for (int i = 0; i < 16; i++) t[i] = bx(U(b, r, i), s[i]);
            u8 c[16];
            for (int i = 0; i < 16; i++) c[i] = t[sr(i)];
            for (int i = 0; i < 16; i++) {
                u8 y = c[i];
                if (r < 14) {
                    y = 0;
                    for (int k = 0; k < 4; k++) y ^= em(MC[k], c[(i & 12) + (i + k) % 4]);
                }
                s[i] = y ^ w[16 * r + i];
            }
        }
        memcpy(q + 16 * b, s, 16);
    }
    if (bad >= 473 && bad < 480) v[bad] = dl;
    memcpy(v + 480, z + 16, 16);
}
int cl2(int x) {
    int r = 0;
    while ((1 << r) < x) r++;
    return r;
}
struct P {
    int N, ht, k, l, eta, g1, g, cap, nz, plain, fmt, ka, hb, d, G, T, nt, n, gt, npp, kr, hz, lr, rows, nr, len, pr;
    vector<array<int, 4>> pad;
    void set(const Rel &R) {
        ka = cl2(k);
        hb = cl2(N);
        d = k + l - 1;
        G = 4 << nz;
        T = (R.ng + G - 1) / G;
        nt = cl2(T);
        n = nz + nt;
        gt = cl2(n);
        npp = T + 9 + 2 * nz;
        kr = (R.nw + 8 * k - 1) / (8 * k);
        hz = (kr * k - R.nw / 8) / 2;
        lr = max(2, (npp - hz + 2 + k - 1) / k);
        rows = 2 * lr + 2 + kr;
        nr = rows + 2 + eta;
        pr = (R.np + 1 + k - 1) / k;
        len = 32 + 8 * eta * (d + 1) + 16 * (npp + 1 + 2 * ka + d) + (plain ? 16 : 3 * (g1 > 0) + 7 + nz + ka) +
              8 * rows * l + 32 * cap;
        pad.clear();
        for (int i = 0; i < lr; i++)
            for (int j = 0; j < k; j++)
                if (!(i < 2 && j == 0)) pad.push_back({2 * i, j, 2 * i + 1, j});
        for (int i = 0; i < hz; i++) {
            int W = R.nw / 8 + 2 * i;
            pad.push_back({2 * lr + 2 + W / k, W % k, 2 * lr + 2 + (W + 1) / k, (W + 1) % k});
        }
        pad.resize(npp);
    }
};
D gidf(const D &net, const P &p, const Rel &R) {
    u64 b[8] = {1,
                (u64)R.id,
                p.N + ((u64)p.k << 16) + ((u64)p.l << 32) + ((u64)p.eta << 48),
                p.g1 + ((u64)p.g << 16) + ((u64)p.cap << 32) + ((u64)p.nz << 48),
                (u64)p.ht,
                (u64)p.plain,
                0,
                0};
    return h(GID, 0, 0, 0, net, b);
}
V basis(int p, int d) {
    V b(d + 1);
    b[0] = 1;
    for (int i = 1; i <= d; i++) {
        int t = 31 - __builtin_clz(i);
        b[i] = km(b[i ^ (1 << t)], om(p >> t));
    }
    return b;
}
vector<L> eqt(const L *c, int n) {
    vector<L> t{L(1)};
    for (int i = 0; i < n; i++) {
        int m = t.size();
        t.resize(2 * m);
        for (int j = 0; j < m; j++) {
            t[m + j] = t[j] * c[i];
            t[j] += t[m + j];
        }
    }
    return t;
}
vector<pair<int, int>> sib(const P &p, const vector<int> &J) {
    vector<pair<int, int>> r;
    set<int> S(J.begin(), J.end());
    for (int s = 0; s < p.ht; s++) {
        set<int> o, n;
        for (int x : S) {
            if (!S.count(x ^ 1)) o.insert(x ^ 1);
            n.insert(x >> 1);
        }
        for (int x : o) r.push_back({s, x});
        S = n;
    }
    for (int x = 0; x < (p.N >> p.ht); x++)
        if (!S.count(x)) r.push_back({p.ht, x});
    return r;
}
struct Opt {
    int skipE = -1;
    int badE = -1;
    int dup = 0;
    int dbg = 0;
}; // skipE: take second good nonce; badE: send a not-good nonce
struct Tx {
    bool sg, plain = false;
    V hs, mu;
    vector<u8> b;
    size_t pos = 0;
    D st;
    int e = 0;
    bool ok = true;
    Opt o;
    long tries = 0;
    void io(u64 *w, int n) {
        if (sg)
            b.insert(b.end(), (u8 *)w, (u8 *)w + 8 * n);
        else
            memcpy(w, &b[pos], 8 * n);
        pos += 8 * n;
    }
    template <class TF> V round(V &M, int nb, int gb, int nc, TF test, bool send = true) {
        if (plain) nb = gb = 0;
        if (send) io(M.data(), M.size());
        V w = M;
        int xp = w.size() % 8;
        w.push_back(0);
        while (w.size() % 8) w.push_back(0);
        V B(w.end()-8,w.end());
        w.resize(w.size() - 8);
        D s = ch(ABS, e, 0, st, w);
        u64 lo = 0, hi = 1ULL << 8 * nb;
        if (!sg) {
            memcpy(&lo, &b[pos], nb);
            hi = lo + 1;
        }
        int sk = o.skipE == e;
        for (u64 x = lo; x < hi; x++) {
            tries++;
            B[xp] = x;
            u64 t[8];
            H(COIN, e, 0, 0, s, B.data(), t);
            bool gd = !(t[3] & ((1ULL << gb) - 1));
            if (o.badE == e) gd = !gd;
            if (!gd) continue;
            V c{t[0], t[1], t[4], t[5], t[6], t[7]};
            for (int f = 1; (int)c.size() < nc; f++) {
                u64 u[8];
                H(COIN, e, 0, f, s, B.data(), u);
                c.insert(c.end(), u, u + 8);
            }
            if (!test(c)) continue;
            if (sk--) continue;
            if (sg) b.insert(b.end(), (u8 *)&x, (u8 *)&x + nb);
            pos += nb;
            st = D{t[0], t[1], t[2], t[3]};
            if (o.dbg) printf("e%d x=%lu st=%016lx\n", e, x, st[0]);
            e++;
            return c;
        }
        ok = false;
        return V(nc + 8, 1);
    }
    vector<L> rl(vector<L> &M, int nb, int gb, int nc, bool nzt = false) {
        V w;
        for (L x : M) app(w, x);
        V c = round(w, nb, gb, 2 * nc, [&](V &c) { return plain || !nzt || c[0] || c[1]; });
        for (size_t i = 0; i < M.size(); i++) M[i] = L(w[2 * i], w[2 * i + 1]);
        vector<L> r;
        for (int i = 0; i < nc; i++) r.push_back(L(c[2 * i], c[2 * i + 1]));
        return r;
    }
};
// one routine for both sides: sg=true signs with (v, zp, kc inputs)
bool run(Tx &X, const Rel &R, const P &p, const D &net, const V &pub, const D &m, const u8 *v, const D &zp,
         const D &bid, const D &req, const D &noise, const V &sec) {
    bool sg = X.sg;
    int d = p.d, l = p.l, k = p.k, rows = p.rows, T = p.T, nz = p.nz, n = p.n, nv = R.nv();
    if (!sg && (int)X.b.size() != p.len) return false;
    FMT = p.fmt;
    X.plain = p.plain;
    V hs = X.hs.empty() ? pub : X.hs;
    D gid = gidf(net, p, R);
    V t = hs;
    app(t, m);
    D sid = ch(SID, 0, 0, gid, t);
    vector<u8> by(nv, 0);
    for (int i = 0; i < R.np; i++) unpack(pub[i], &by[R.nw + 8 * i]);
    by[R.nw + 8 * R.np] = 1;
    vector<V> Pr(p.nr, V(d + 1)), ev;
    vector<vector<D>> nd;
    D root;
    vector<u8> x(R.ng);
    if (sg) {
        memcpy(by.data(), v, R.nw);
        for (int u = 0; u < R.ng; u++) {
            u8 s = 0;
            for (auto &c : R.xs[u]) s ^= em(c.second, by[c.first]);
            x[u] = s;
        }
        t.clear();
        app(t, bid);
        app(t, gid);
        app(t, hs);
        app(t, m);
        app(t, req);
        app(t, noise);
        app(t, sec);
        D kc = ch(KC, 0, 0, zp, t);
        t.clear();
        app(t, kc);
        app(t, sid);
        for (int r = 0; r < p.nr; r++)
            for (int f = 0; 8 * f <= d; f++) {
                u64 o[8];
                H(RND, r, 0, f, zp, t.data(), o);
                for (int i = 0; i < 8 && 8 * f + i <= d; i++) Pr[r][8 * f + i] = o[i];
            }
        for (int W = 0; W < R.nw / 8; W++) Pr[2 * p.lr + 2 + W / k][l + W % k] = pack(v + 8 * W);
        nd.resize(p.ht + 1);
        ev.resize(p.N);
        for (int q = 0; q < p.N; q++) {
            V b = basis(q, d), o(p.nr, 0);
            for (int r = 0; r < p.nr; r++)
                for (int i = 0; i <= d; i++) o[r] ^= km(Pr[r][i], b[i]);
            ev[q] = o;
            nd[0].push_back(ch(LEAF, 0, q, sid, o));
        }
        for (int s = 1; s <= p.ht; s++)
            for (int q = 0; q < (p.N >> s); q++) {
                t.clear();
                app(t, nd[s - 1][2 * q]);
                app(t, nd[s - 1][2 * q + 1]);
                nd[s].push_back(h(NODE, s, 0, q, sid, t.data()));
            }
        t.clear();
        for (auto &a : nd[p.ht]) app(t, a);
        root = ch(ROOT, 0, 0, sid, t);
        if (X.o.dbg) {
            auto pr = [&](const char *s, const D &a) {
                printf("%s ", s);
                for (int i = 0; i < 32; i++) printf("%02x", ((u8 *)a.data())[i]);
                puts("");
            };
            pr("gid", gid);
            pr("sid", sid);
            pr("kc", kc);
            pr("root", root);
            pr("zp", zp);
            pr("leaf0", nd[0][0]);
        }
    }
    X.io(root.data(), 4);
    X.st = root;
    auto tt = [](V &) { return true; };
    auto pad = [&](int i) {
        auto &c = p.pad[i];
        return L(Pr[c[0]][l + c[1]], Pr[c[2]][l + c[3]]);
    };
    auto ze = [&](int i) { return pad(T + 6 + i); };
    t.clear();
    app(t, gid);
    app(t, hs);
    app(t, m);
    V Ga = X.round(t, p.g1 ? 3 : 0, p.g1, rows + p.eta + 1, tt, false);
    if (!X.ok) return false;
    V Rm(p.eta * (d + 1));
    if (sg)
        for (int e = 0; e < p.eta; e++)
            for (int i = 0; i <= d; i++) {
                u64 s = Pr[rows + 2 + e][i];
                for (int r = 0; r < rows + 2; r++) s ^= km(Ga[e + r], Pr[r][i]);
                Rm[e * (d + 1) + i] = s;
            }
    V tw = X.round(Rm, 2, p.gt, 2 * n, tt);
    if (!X.ok) return false;
    vector<L> tau;
    for (int i = 0; i < n; i++) tau.push_back(L(tw[2 * i], tw[2 * i + 1]));
    int NP = 1 << n;
    vector<array<u64, 4>> Ac, Bc, Cc;
    vector<L> M(3), mm, pw, A, B, C;
    if (sg) {
        vector<L> eq = eqt(tau.data(), n);
        L S[7];
        u64 lg[4][4];
        for (int j = 0; j < 4; j++) {
            u64 o = om(j);
            lg[j][0] = j == 0;
            lg[j][1] = km(o, o);
            lg[j][2] = o;
            lg[j][3] = 1;
        }
        for (int q = 0; q < NP; q++) {
            array<u64, 4> a{}, b{}, c{};
            for (int j = 0; j < 4; j++) {
                int u = 4 * q + j;
                if (u >= R.ng) continue;
                u8 y = LI[v[u]];
                u64 av = IM[x[u]], bv = IM[ep(y, 128)] ^ km(Wc, IM[em(y, y)]), cv = IM[ep(x[u], 128)] ^ km(Wc, IM[y]);
                for (int i = 0; i < 4; i++) {
                    a[i] ^= km(av, lg[j][i]);
                    b[i] ^= km(bv, lg[j][i]);
                    c[i] ^= km(cv, lg[j][i]);
                }
            }
            u64 pr[7] = {c[0], c[1], c[2], c[3], 0, 0, 0};
            for (int i = 0; i < 4; i++)
                for (int j = 0; j < 4; j++) pr[i + j] ^= km(a[i], b[j]);
            for (int i = 0; i < 7; i++) S[i] += mk(eq[q], pr[i]);
            Ac.push_back(a);
            Bc.push_back(b);
            Cc.push_back(c);
        }
        if (X.o.dbg) printf("zerocheck rem ok=%d\n", S[0].z() && S[1] == S[4] && S[2] == S[5] && S[3] == S[6]);
        for (int i = 0; i < 3; i++) M[i] = S[4 + i] + ze(i);
    }
    L r = X.rl(M, 2, 3, 1)[0];
    if (!X.ok) return false;
    L r2 = r * r, r3 = r2 * r, z4 = r2 * r2 + r;
    mm = M;
    pw = {z4, z4 * r, z4 * r2};
    if (sg) {
        auto evr = [&](array<u64, 4> &a) { return L(a[0]) + mk(r, a[1]) + mk(r2, a[2]) + mk(r3, a[3]); };
        for (int q = 0; q < NP; q++) {
            A.push_back(evr(Ac[q]));
            B.push_back(evr(Bc[q]));
            C.push_back(evr(Cc[q]));
        }
    }
    vector<L> c;
    for (int i = 0; i < nz; i++) {
        M.assign(2, L());
        int hn = NP >> (i + 1);
        if (sg) {
            vector<L> eq = eqt(tau.data() + i + 1, n - i - 1);
            for (int j = 0; j < hn; j++) {
                L a0 = A[2 * j], a1 = a0 + A[2 * j + 1], b0 = B[2 * j], b1 = b0 + B[2 * j + 1];
                M[0] += eq[j] * (a0 * b1 + a1 * b0 + C[2 * j] + C[2 * j + 1]);
                M[1] += eq[j] * (a1 * b1);
            }
            M[0] += ze(3 + 2 * i);
            M[1] += ze(4 + 2 * i);
        }
        L ci = X.rl(M, 1, 1, 1)[0];
        if (!X.ok) return false;
        c.push_back(ci);
        mm.push_back(M[0]);
        mm.push_back(M[1]);
        pw.push_back(tau[i] + ci);
        pw.push_back(tau[i] + ci * ci);
        if (sg)
            for (auto *W : {&A, &B, &C}) {
                for (int j = 0; j < hn; j++) (*W)[j] = (*W)[2 * j] + ci * ((*W)[2 * j] + (*W)[2 * j + 1]);
                W->resize(hn);
            }
    }
    M.assign(1, L());
    if (sg) {
        for (int i = 0; i < T; i++) M[0] += pad(i) * B[i];
        for (int s = 0; s < 6; s++) M[0] += phi(pad(T + s), 1 << s);
        for (int j = 0; j < k; j++)
            M[0] +=
                mk(L(Pr[2 * p.lr][l + j], Pr[2 * p.lr + 1][l + j]), om(j)) + L(Pr[rows][l + j], Pr[rows + 1][l + j]);
    }
    L chi = X.rl(M, 0, 0, 1)[0];
    L y;
    for (size_t i = 0; i < pw.size(); i++) y += pw[i] * mm[i];
    y = M[0] + chi * y;
    vector<L> ce = eqt(tau.data() + nz, p.nt), epv(T), ec = eqt(c.data(), nz), lam(R.ng), mx(R.ng), de, th;
    for (auto &a : ce) a = a * chi;
    if (sg)
        for (int i = 0; i < T; i++) epv[i] = ce[i] * A[i] + pad(i);
    else
        for (int i = 0; i < T; i++) memcpy(&epv[i], &X.b[X.pos + 16 * i], 16);
    vector<array<L, 8>> nn(R.ng);
    {
        vector<array<L, 8>> co(T);
        for (int t = 0; t < T; t++)
            for (int i = 0; i < 8; i++)
                co[t][i] = mk(epv[t], IM[ep(LA[(i + 1) % 8], 128)] ^ km(Wc, IM[ep(LA[(i + 7) % 8], 2)])) +
                           mk(ce[t], km(Wc, IM[LA[i]]));
        for (int u = 0; u < R.ng; u++) {
            int t = u / p.G, b = u % p.G / 4, j = u % 4;
            u64 o = om(j);
            lam[u] = (r3 + mk(r2, o) + mk(r, km(o, o)) + L(j == 0)) * ec[b];
            for (int i = 0; i < 8; i++) nn[u][i] = lam[u] * co[t][i];
            mx[u] = lam[u] * ce[t];
        }
    }
    auto eph = [&](u8 a, int j) {
        while (j--) a = em(a, a);
        return IM[a];
    };
    for (int s = 0; s < 3; s++) {
        int b = 1 << s;
        L o;
        for (int u = 0; u < R.ng; u++) {
            for (int i = b; i < 8; i += 2 * b) nn[u][i] = rt(s, nn[u][i]);
            mx[u] = rt(s, mx[u]);
        }
        if (sg) {
            o = pad(T + s);
            for (int u = 0; u < R.ng; u++) {
                for (int i = b; i < 8; i += 2 * b) o += mk(nn[u][i], eph(v[u], i - b));
                o += mk(mx[u], eph(x[u], 8 - 2 * b));
            }
        }
        M.clear();
        if (!s) M = epv;
        M.push_back(o);
        vector<L> cs = X.rl(M, 0, 0, s == 2 ? 1 + T + R.nl : 1);
        o = M.back();
        de.push_back(cs[0]);
        if (s == 2) th.assign(cs.begin() + 1, cs.end());
        y += phi(o, b) + cs[0] * o;
        for (int u = 0; u < R.ng; u++) {
            for (int i = b; i < 8; i += 2 * b) nn[u][i - b] += cs[0] * nn[u][i];
            mx[u] = cs[0] * mx[u];
        }
    }
    for (int i = 0; i < T; i++) y += th[i] * epv[i];
    vector<L> ga(nv);
    for (int u = 0; u < R.ng; u++) {
        int t = u / p.G;
        ga[u] += nn[u][0];
        L w = th[t] * ce[t] * lam[u] + mx[u];
        for (auto &q : R.xs[u]) ga[q.first] += mk(w, IM[q.second]);
    }
    for (int ci = 0; ci < R.nl; ci++)
        for (auto &g : R.cl[ci]) {
            L w = th[T + ci];
            if (g.mu >= 0) w = w * L(X.mu[2 * g.mu], X.mu[2 * g.mu + 1]);
            for (int i = 0; i < 16; i++) {
                L wi = w * (i < 8 ? L(1ULL << i) : L(0, 1ULL << (i - 8)));
                for (int j = 0; j < nv; j++)
                    if (g.f[i][j]) ga[j] += mk(wi, IM[g.f[i][j]]);
            }
        }
    V wd(nv / 8);
    for (int W = sg ? 0 : R.nw / 8; W < nv / 8; W++) wd[W] = pack(&by[8 * W]);
    for (int s = 3; s < 6; s++) {
        vector<L> rg(nv);
        for (int u = 0; u < nv; u++) rg[u] = rt(s, ga[u]);
        M.assign(1, L());
        if (sg) {
            M[0] = pad(T + s);
            for (int u = 0; u < nv; u++) M[0] += mk(rg[u], Tr(s + 1, km(DU[u % 8], wd[u / 8])));
        }
        L dd = X.rl(M, 0, 0, 1)[0];
        de.push_back(dd);
        y += phi(M[0], 1 << s) + dd * M[0];
        for (int u = 0; u < nv; u++) ga[u] += dd * rg[u];
    }
    int RR = rows + 1 + p.pr;
    vector<vector<L>> a(RR, vector<L>(k)), tv(RR, vector<L>(k));
    L Z(0,1);
    for (int W = 0; W < nv / 8; W++) {
        L s;
        for (int j = 0; j < 8; j++) s += mk(ga[8 * W + j], DU[j]);
        if (W < R.nw / 8)
            a[2 * p.lr + 2 + W / k][W % k] = s;
        else {
            int i = W - R.nw / 8;
            a[rows + 1 + i / k][i % k] = s;
            tv[rows + 1 + i / k][i % k] = L(wd[W]);
        }
    }
    for (int i = 0; i < p.npp; i++) {
        L w = i < T ? th[i] : i < T + 6 ? de[i - T] : chi * pw[i - T - 6];
        auto &q = p.pad[i];
        a[q[0]][q[1]] = w;
        a[q[2]][q[3]] = w * Z;
    }
    for (int j = 0; j < k; j++) {
        a[2 * p.lr][j] = L(om(j));
        a[2 * p.lr + 1][j] = L(0, om(j));
        a[rows][j] = L(1);
        if (sg) {
            for (int q = 0; q < rows; q++) tv[q][j] = L(Pr[q][l + j]);
            tv[rows][j] = L(Pr[rows][l + j], Pr[rows + 1][l + j]);
        }
    }
    if (sg && X.o.dbg) {
        L s;
        for (int q = 0; q < RR; q++)
            for (int j = 0; j < k; j++) s += a[q][j] * tv[q][j];
        printf("sum a t = y: %d\n", s == y);
    }
    vector<L> rho;
    for (int s = 0; s < p.ka; s++) {
        int hn = k >> (s + 1);
        M.assign(2, L());
        if (sg)
            for (int q = 0; q < RR; q++)
                for (int j = 0; j < hn; j++) {
                    M[0] += a[q][2 * j] * tv[q][2 * j];
                    M[1] += (a[q][2 * j] + a[q][2 * j + 1]) * (tv[q][2 * j] + tv[q][2 * j + 1]);
                }
        L rh = X.rl(M, 1, 1, 1, true)[0];
        if (!X.ok) return false;
        rho.push_back(rh);
        y = M[0] + rh * (y + M[1]) + rh * rh * M[1];
        for (auto *W : {&a, &tv})
            for (auto &w : *W)
                for (int j = 0; j < hn; j++) w[j] = w[2 * j] + rh * (w[2 * j] + w[2 * j + 1]);
    }
    for (int q = rows + 1; q < RR; q++) y += a[q][0] * tv[q][0];
    vector<L> Vv(d + 1);
    if (sg)
        for (int i = 0; i <= d; i++) {
            L s(Pr[rows][i], Pr[rows + 1][i]);
            for (int q = 0; q < rows; q++) s += mk(a[q][0], Pr[q][i]);
            Vv[i] = s;
        }
    t.clear();
    for (int i = 0; i < d + p.plain; i++) app(t, Vv[i]);
    int hb = p.plain ? p.ht : p.hb, f = 64 / hb;
    vector<int> J(l);
    vector<pair<int, int>> sb;
    X.round(t, 3, p.g, (l + f - 1) / f, [&](V &c) {
        set<int> S;
        for (int i = 0; i < l; i++) {
            J[i] = (c[i / f] >> (hb * (i % f)) & ((1 << hb) - 1)) + (p.plain ? i << hb : 0);
            if (J[i] >= p.N || (!S.insert(J[i]).second && X.o.dup != 1)) return false;
        }
        if (X.o.dup == 1 && (int)S.size() == l) return false;
        sb = sib(p, J);
        return ((int)sb.size() <= p.cap) != (X.o.dup == 2);
    });
    if (!X.ok) return false;
    if (sg) {
        for (int j : J) X.io(ev[j].data(), rows);
        for (auto &s : sb) X.io(nd[s.first][s.second].data(), 4);
        if (X.o.dbg) printf("sib %zu used %zu\n", sb.size(), X.b.size());
        if (X.o.dup != 2) X.b.resize(p.len, 0);
        return true;
    }
    for (int i = 0; i < d; i++) Vv[i] = L(t[2 * i], t[2 * i + 1]);
    vector<L> er = eqt(rho.data(), p.ka);
    for (int j = 0; j < k - 1; j++) y += er[j] * Vv[l + j];
    if (p.plain) {
        Vv[d] = L(t[2 * d], t[2 * d + 1]);
        if (!(y == er[k - 1] * Vv[d])) return false;
    } else
        Vv[d] = y * linv(er[k - 1]);
    vector<map<int, D>> tr(p.ht + 1);
    for (int q : J) {
        V o(p.nr, 0);
        X.io(o.data(), rows);
        V b = basis(q, d);
        L m0;
        for (int i = 0; i <= d; i++) m0 += mk(Vv[i], b[i]);
        for (int i = 0; i < rows; i++) m0 += mk(a[i][0], o[i]);
        o[rows] = m0.a;
        o[rows + 1] = m0.b;
        for (int e = 0; e < p.eta; e++) {
            u64 s = 0;
            for (int i = 0; i <= d; i++) s ^= km(Rm[e * (d + 1) + i], b[i]);
            for (int i = 0; i < rows + 2; i++) s ^= km(Ga[e + i], o[i]);
            o[rows + 2 + e] = s;
        }
        tr[0][q] = ch(LEAF, 0, q, sid, o);
    }
    for (auto &s : sb) {
        D w;
        X.io(w.data(), 4);
        tr[s.first][s.second] = w;
    }
    for (int s = 0; s < p.ht; s++)
        for (auto &kv : tr[s])
            if (!(kv.first & 1)) {
                t.clear();
                app(t, kv.second);
                app(t, tr[s].at(kv.first + 1));
                tr[s + 1][kv.first / 2] = h(NODE, s + 1, 0, kv.first / 2, sid, t.data());
            }
    t.clear();
    for (auto &kv : tr[p.ht]) app(t, kv.second);
    if (ch(ROOT, 0, 0, sid, t) != root) return false;
    for (size_t i = X.pos; i < X.b.size(); i++)
        if (X.b[i]) return false;
    return true;
}
Rel RS;
P SETS[4], PS[2];
Rel R5;
vector<int> ORD;
vector<vector<F>> OUT5;
int P4 = 0, NB, NG;
V DD{3, 4};
Rel relP5() {
    Rel R{2, 1536, 1600, 10, 5};
    if (P4) R = Rel{3, 1088, 1136, 10, 4};
    NB = 2 + R.nl;
    NG = R.ng;
    int nv = R.nv(), Q = R.nw, ONE = Q + 80;
    auto e = [&](int i, u8 c = 1) {
        F f(nv, 0);
        f[i] = c;
        return f;
    };
    auto s = [&](int u) {
        F f = e(u);
        f[ONE] = 0x63;
        return f;
    };
    R.x.assign(NG, F(nv, 0));
    vector<vector<F>> rk[2];
    for (int y = 0; y < 2; y++) {
        auto &k = rk[y];
        k.assign(15, vector<F>(16));
        int kb = P4 ? 960 : y ? 1460 : 1408;
        if (P4 && y) {
            for (int i = 0; i < 16; i++) k[0][i] = e(NG + 32 + i);
            for (int r = 1; r < 11; r++)
                for (int i = 0; i < 16; i++) {
                    F t;
                    if (i < 4) {
                        int u = 1012 + 4 * (r - 1) + i;
                        R.x[u] = k[r - 1][12 + (i + 1) % 4];
                        ORD.push_back(u);
                        t = s(u);
                        if (!i) t[ONE] ^= ep(2, r - 1);
                    } else
                        t = k[r][i - 4];
                    k[r][i] = fa(k[r - 1][i], t);
                }
            continue;
        }
        for (int i = 0; i < 32; i++) k[i / 16][i % 16] = e(NG + 32 * y + i);
        for (int r = 2; r < 15; r++)
            for (int i = 0; i < 16; i++) {
                F t;
                if (i < 4) {
                    int u = kb + 4 * (r - 2) + i;
                    R.x[u] = k[r - 1][12 + (r % 2 ? i : (i + 1) % 4)];
                    ORD.push_back(u);
                    t = s(u);
                    if (!i && r % 2 == 0) t[ONE] ^= ep(2, r / 2 - 1);
                } else
                    t = k[r][i - 4];
                k[r][i] = fa(k[r - 2][i], t);
            }
    }
    int nx = P4 ? 1052 : 1512;
    map<F, int> seen;
    OUT5.assign(7, {});
    for (int b = 0; b < NB; b++) {
        auto &k = rk[b >= 2];
        int j = b >= 2 ? b - 2 : b, NR = P4 && b >= 2 ? 10 : 14;
        int uu[15][16];
        for (int r = 1; r <= NR; r++)
            for (int i = 0; i < 16; i++) {
                F f = k[r - 1][i];
                if (r == 1) {
                    if (i % 4 == 0 && i < 12) f[ONE] ^= j >> (i / 4) & 1;
                    if (P4 && b >= 2) f[Q + 64 + i] ^= 1;
                } else
                    for (int q = 0; q < 4; q++) f = fa(f, s(uu[r - 1][sr((i & 12) + (i + q) % 4)]), MC[q]);
                int u;
                if (r >= 3)
                    u = (P4 && b >= 2 ? 128 + 128 * b : 192 * b) + 16 * (r - 3) + i;
                else if (b == 0 || b == 2) {
                    u = (P4 ? 896 : 1344) + 16 * b + 16 * (r - 1) + i;
                    seen[f] = u;
                } else if (seen.count(f)) {
                    uu[r][i] = seen[f];
                    continue;
                } else {
                    u = nx++;
                    seen[f] = u;
                }
                uu[r][i] = u;
                R.x[u] = f;
                ORD.push_back(u);
            }
        for (int i = 0; i < 16; i++) OUT5[b].push_back(fa(s(uu[NR][sr(i)]), k[NR][i]));
    }
    if (nx != (P4 ? 1067 : 1532) || (int)set<int>(ORD.begin(), ORD.end()).size() != nx) {
        puts("p5 count");
        exit(1);
    }
    for (int u = nx; u < NG; u++) ORD.push_back(u);
    for (int j = 0; j < R.nl; j++) {
        Grp g{-1, {}};
        for (int i = 0; i < 16; i++) g.f.push_back(fa(OUT5[2 + j][i], e(Q + 16 * j + i)));
        vector<Grp> c{g};
        if (j < 2)
            c.push_back({-1, OUT5[j]});
        else {
            c.push_back({j - 2, OUT5[0]});
            c.push_back({j - 1, OUT5[1]});
        }
        R.cl.push_back(c);
    }
    for (auto &f : R.x) {
        vector<pair<int, u8>> t;
        for (int i = 0; i < nv; i++)
            if (f[i]) t.push_back({i, f[i]});
        R.xs.push_back(t);
    }
    return R;
}
V wires5(const V &sec, const V &mu, vector<u8> &by, int bad = -1, u8 dl = 1, u8 *outs = 0) {
    by.assign(R5.nv(), 0);
    memcpy(&by[NG], sec.data(), R5.nw - NG);
    by[R5.nw + 80] = 1;
    if (P4) {
        unpack(DD[0], &by[R5.nw + 64]);
        unpack(DD[1], &by[R5.nw + 72]);
    }
    for (int u : ORD) {
        u8 x = 0;
        for (auto &c : R5.xs[u]) x ^= em(c.second, by[c.first]);
        by[u] = SB[x] ^ 0x63 ^ (u == bad ? dl : 0);
    }
    L o[7];
    for (int b = 0; b < NB; b++) {
        u8 t[16];
        for (int i = 0; i < 16; i++) {
            u8 x = 0;
            for (int q = 0; q < R5.nv(); q++)
                if (OUT5[b][i][q]) x ^= em(OUT5[b][i][q], by[q]);
            t[i] = x;
            if (outs) outs[16 * b + i] = x;
        }
        o[b] = L(pack(t), pack(t + 8));
    }
    V pub;
    for (int j = 0; j < NB - 2; j++)
        app(pub, o[2 + j] +
                     (j < 2 ? o[j] : L(mu[2 * j - 4], mu[2 * j - 3]) * o[0] + L(mu[2 * j - 2], mu[2 * j - 1]) * o[1]));
    if (P4) app(pub, DD);
    return pub;
}
V cat(V a, const V &b) {
    app(a, b);
    return a;
}
vector<u8> sign5(const P &p, const D &net, const D &zp, const V &sec, const V &mu, const V &pub, const V &hs,
                 const u8 *v, const D &bid, const D &m, const D &req, const D &noise, int dbg = 0) {
    Tx X;
    X.sg = true;
    X.hs = hs;
    X.mu = mu;
    X.o.dbg = dbg;
    if (!run(X, R5, p, net, pub, m, v, zp, bid, req, noise, sec)) X.b.clear();
    return X.b;
}
bool ver5(const P &p, const D &net, const V &mu, const V &pub, const V &hs, const D &m, const vector<u8> &s) {
    Tx X;
    X.sg = false;
    X.b = s;
    X.hs = hs;
    X.mu = mu;
    D o{};
    return run(X, R5, p, net, pub, m, 0, o, o, o, o, V());
}
void gen(const D &seed, const D &net, u64 idx, D &z, D &zp) {
    u64 b[8] = {net[0], net[1], net[2], net[3], 1, idx, 0, 0};
    z = h(KEY, 0, 0, 0, seed, b);
    zp = h(KEY, 0, 1, 0, seed, b);
}
V packq(const u8 *q) {
    V p;
    for (int i = 0; i < 4; i++) p.push_back(pack(q + 8 * i));
    return p;
}
struct In {
    D seed, net, bid, m, req, noise;
    u64 idx;
};
vector<u8> signw(const P &p, const In &I, const V &pub, const u8 *v, const D &z, const D &zp, Opt o = Opt(),
                 long *tr = 0) {
    Tx X;
    X.sg = true;
    X.o = o;
    if (!run(X, RS, p, I.net, pub, I.m, v, zp, I.bid, I.req, I.noise, V(z.begin(), z.end()))) X.b.clear();
    if (tr) *tr = X.tries;
    return X.b;
}
vector<u8> sign(const P &p, const In &I, V &pub, Opt o = Opt(), long *tr = 0) {
    D z, zp;
    gen(I.seed, I.net, I.idx, z, zp);
    u8 v[496], q[32];
    wiresS((u8 *)z.data(), v, q);
    pub = packq(q);
    if (o.dbg) {
        printf("z ");
        for (int i = 0; i < 32; i++) printf("%02x", ((u8 *)z.data())[i]);
        printf("\nq ");
        for (int i = 0; i < 32; i++) printf("%02x", q[i]);
        printf("\npk ");
        for (int i = 0; i < 32; i++) printf("%02x", ((u8 *)pub.data())[i]);
        puts("");
    }
    return signw(p, I, pub, v, z, zp, o, tr);
}
bool verify(const P &p, const D &net, const V &pub, const D &m, const vector<u8> &s) {
    Tx X;
    X.sg = false;
    X.b = s;
    D o{};
    return run(X, RS, p, net, pub, m, 0, o, o, o, o, V());
}
vector<u8> hx(const char *s) {
    vector<u8> r;
    for (; s[0] && s[1]; s += 2) {
        unsigned x;
        sscanf(s, "%2x", &x);
        r.push_back(x);
    }
    return r;
}
D hd(const char *s) {
    D d{};
    auto b = hx(s);
    memcpy(d.data(), b.data(), 32);
    return d;
}
int main(int c, char **a) {
    init();
    RS = relS();
    SETS[0] = {3328, 7, 8, 15, 5, 10, 6, 107, 5, 0, 1};
    SETS[1] = {1024, 6, 8, 20, 5, 0, 9, 98, 5, 0, 2};
    SETS[2] = {864, 5, 8, 27, 6, 0, 0, 135, 5, 1, 5};
    SETS[3] = {4352, 8, 8, 17, 6, 0, 0, 136, 5, 1, 6};
    for (auto &p : SETS) p.set(RS);
    if (getenv("P4")) {
        P4 = 1;
        auto b = hx(getenv("P4"));
        if (b.size() == 16) memcpy(DD.data(), b.data(), 16);
    }
    R5 = relP5();
    PS[0] = {3072, 7, 16, 17, 6, 10, 2, 113, 7, 0, 3};
    PS[1] = {1536, 6, 16, 20, 6, 0, 1, 110, 7, 0, 4};
    for (auto &p : PS) {
        p.fmt += 4 * P4;
        p.set(R5);
    }
    string md = a[1];
    auto hv = [&](const char *s) {
        auto b = hx(s);
        V w(b.size() / 8);
        memcpy(w.data(), b.data(), b.size());
        return w;
    };
    auto ph = [&](const char *n, const void *q, size_t l) {
        printf("%s ", n);
        for (size_t i = 0; i < l; i++) printf("%02x", ((u8 *)q)[i]);
        puts("");
    };
    if (md == "p") { // set net zp sec mu bid m req noise
        P &p = PS[atoi(a[2])];
        V sec = hv(a[5]), mu = hv(a[6]);
        vector<u8> by;
        u8 ou[112];
        V pub = wires5(sec, mu, by, -1, 1, ou);
        ph("outs", ou, 112);
        ph("pub", pub.data(), 80);
        V hs = cat(pub, mu);
        auto s = sign5(p, hd(a[3]), hd(a[4]), sec, mu, pub, hs, by.data(), hd(a[7]), hd(a[8]), hd(a[9]), hd(a[10]), 1);
        long c1 = calls;
        calls = 0;
        int ok = ver5(p, hd(a[3]), mu, pub, hs, hd(a[8]), s);
        printf("verify %d calls %ld %ld len %zu\n", ok, c1, calls, s.size());
        ph("sig", s.data(), s.size());
        return 0;
    }
    if (md == "k") {
        P &p = SETS[atoi(a[2])];
        D z = hd(a[5]);
        In I{z, hd(a[3]), hd(a[6]), hd(a[7]), hd(a[8]), hd(a[9]), 0};
        u8 v[496], q[32];
        wiresS((u8 *)z.data(), v, q);
        V pub = packq(q);
        ph("pub", pub.data(), 32);
        Opt o;
        o.dbg = 1;
        auto s = signw(p, I, pub, v, z, hd(a[4]), o);
        printf("verify %d\n", verify(p, I.net, pub, I.m, s));
        ph("sig", s.data(), s.size());
        return 0;
    }
    if (md == "h") {
        D k = hd(a[2]);
        V b = hv(a[3]);
        u64 o[8];
        FMT = 7;
        H(9, 200, 17, 12345, k, b.data(), o);
        ph("H", o, 64);
        return 0;
    }
    if (md == "n") {
        for (int si = 0; si < 2; si++) {
            P &p = SETS[si];
            In I{{1, 2, 3, 4}, {5}, {6}, {7}, {8}, {9}, 3};
            D z, zp;
            gen(I.seed, I.net, I.idx, z, zp);
            auto out = [&](string n, const V &pb, const vector<u8> &t) {
                if (t.empty()) return;
                printf("%d %s %d ", p.fmt, n.c_str(), verify(p, I.net, pb, I.m, t));
                for (int i = 0; i < 32; i++) printf("%02x", ((u8 *)pb.data())[i]);
                ph("", t.data(), t.size());
            };
            V pb;
            auto s = sign(p, I, pb);
            out("honest", pb, s);
            for (int e = 0; e < 19; e++) {
                Opt o;
                o.skipE = e;
                out("notleast" + to_string(e), pb, sign(p, I, pb, o));
                Opt o2;
                o2.badE = e;
                out("notgood" + to_string(e), pb, sign(p, I, pb, o2));
            }
            for (int d = 1; d < 3; d++) {
                Opt o;
                o.dup = d;
                auto t = sign(p, I, pb, o);
                out(d == 1 ? "dupJ" : "overcap", pb, t);
                if (d == 2) {
                    t.resize(p.len);
                    out("overcap_cut", pb, t);
                }
            }
            for (int j = 0;; j++) {
                In K = I;
                K.noise[1] = j;
                auto t = sign(p, K, pb);
                if (!memcmp(&t[p.len - 32], vector<u8>(32, 0).data(), 32)) {
                    t.back() = 1;
                    out("padding", pb, t);
                    t.resize(p.len - 32);
                    out("nopad", pb, t);
                    break;
                }
            }
            for (int u : {0, 223, 416, 472, 473, 479}) {
                u8 v[496], q[32];
                wiresS((u8 *)z.data(), v, q, u, 1);
                V p2 = packq(q);
                out("gate" + to_string(u), p2, signw(p, I, p2, v, z, zp));
            }
        }
        return 0;
    }
    if (md == "t5") {
        for (auto &p : PS) {
            printf("fmt %d T %d n %d gt %d lr %d kr %d rows %d nr %d len %d\n", p.fmt, p.T, p.n, p.gt, p.lr, p.kr,
                   p.rows, p.nr, p.len);
            D net{5}, zp{9}, o{7};
            V sec{1, 2, 3, 4, 5, 6, 7, 8}, mu{11, 0x1234567ULL << 30, 13, 14, 15, 16, 17, 18};
            if (P4) {
                sec.resize(6);
                mu.resize(6);
            }
            int ns = 8 * sec.size();
            int good = 0, acc = 0;
            long cs = 0, cv = 0;
#pragma omp parallel for reduction(+ : good, cs, cv)
            for (int i = 0; i < 200; i++) {
                V sc = sec;
                sc[0] = i;
                sc[5] = i * 77;
                vector<u8> by;
                V pub = wires5(sc, mu, by);
                calls = 0;
                auto s = sign5(p, net, zp, sc, mu, pub, cat(pub, mu), by.data(), o, o, o, o);
                cs += calls;
                calls = 0;
                good += ver5(p, net, mu, pub, cat(pub, mu), o, s);
                cv += calls;
            }
            printf("honest %d/200 calls %.0f %.1f\n", good, cs / 200., cv / 200.);
            vector<u8> by;
            V pub = wires5(sec, mu, by), hs = cat(pub, mu);
            auto s = sign5(p, net, zp, sec, mu, pub, hs, by.data(), o, o, o, o);
#pragma omp parallel for reduction(+ : acc) schedule(dynamic, 16)
            for (int i = 0; i < p.len; i++) {
                auto t = s;
                t[i] ^= 1 << i % 8;
                acc += ver5(p, net, mu, pub, hs, o, t);
            }
            printf("flips %d accepted %d\n", p.len, acc);
            acc = 0;
#pragma omp parallel for reduction(+ : acc) schedule(dynamic)
            for (int u = 0; u < NG; u++) {
                vector<u8> b;
                V pb = wires5(sec, mu, b, u, 1 + u % 255), h2 = cat(pb, mu);
                acc += ver5(p, net, mu, pb, h2, o, sign5(p, net, zp, sec, mu, pb, h2, b.data(), o, o, o, o));
            }
            printf("one false gate %d accepted %d\n", NG, acc);
            acc = 0;
#pragma omp parallel for reduction(+ : acc) schedule(dynamic)
            for (int u = 0; u < 2 * ns + 80; u++) {
                vector<u8> b = by;
                V pb = pub, m2 = mu, sc = sec;
                if (u < ns) {
                    ((u8 *)sc.data())[u] ^= 1;
                    wires5(sc, mu, b);
                } else if (u < ns + 80)
                    ((u8 *)pb.data())[u - ns] ^= 1;
                else
                    ((u8 *)m2.data())[u - ns - 80] ^= 1;
                V h2 = cat(pb, m2);
                acc += ver5(p, net, m2, pb, h2, o, sign5(p, net, zp, sc, m2, pb, h2, b.data(), o, o, o, o));
                if (u >= ns) acc += ver5(p, net, m2, pb, hs, o, s);
            }
            printf("wrong sec/pub/mu byte, each signed, and pub/mu swapped under the signed hs, accepted %d\n", acc);
        }
        return 0;
    }
    if (md == "s") {
        In I{hd(a[3]), hd(a[4]), hd(a[6]), hd(a[7]), hd(a[8]), hd(a[9]), strtoull(a[5], 0, 10)};
        P &p = SETS[atoi(a[2])];
        V pub;
        Opt o;
        o.dbg = 1;
        auto s = sign(p, I, pub, o);
        long c1 = calls;
        calls = 0;
        int ok = verify(p, I.net, pub, I.m, s);
        printf("verify %d calls %ld %ld len %zu\nsig ", ok, c1, calls, s.size());
        for (u8 x : s) printf("%02x", x);
        puts("");
        return 0;
    }
    printf("du0 %016lx du7 %016lx be1 %016lx be8 %016lx w_in_E %zu\n", DU[0], DU[7], BE[1], BE[8], UNIM.count(Wc));
    {
        u8 z[32], v[496], q[32];
        memset(z, 0, 32);
        wiresS(z, v, q);
        printf("AES256(0,0) ");
        for (int i = 0; i < 16; i++) printf("%02x", q[i]);
        puts("");
    }
    for (int si = 0; si < 4; si++) {
        P &p = SETS[si];
        printf("set %d T %d n %d lr %d kr %d rows %d nr %d len %d last pad (%d,%d),(%d,%d)\n", si, p.T, p.n, p.lr, p.kr,
               p.rows, p.nr, p.len, p.pad.back()[0], p.pad.back()[1], p.pad.back()[2], p.pad.back()[3]);
        In I{{1, 2, 3, 4}, {5}, {6}, {7}, {8}, {9}, 3};
        V pub;
        int NS = 400, good = 0;
        long cs = 0, cv = 0, cmax = 0;
#pragma omp parallel for reduction(+ : good, cs, cv) reduction(max : cmax)
        for (int i = 0; i < NS; i++) {
            In J = I;
            J.idx = i;
            J.m[1] = i;
            V pb;
            calls = 0;
            auto s = sign(p, J, pb);
            cs += calls;
            calls = 0;
            good += verify(p, J.net, pb, J.m, s);
            cv += calls;
            cmax = max(cmax, calls);
        }
        printf("honest %d/%d mean calls sign %.0f verify %.1f max %ld\n", good, NS, cs / (double)NS, cv / (double)NS,
               cmax);
        auto s = sign(p, I, pub);
        int acc = 0;
#pragma omp parallel for reduction(+ : acc) schedule(dynamic, 16)
        for (int i = 0; i < 2 * p.len; i++) {
            auto t = s;
            t[i / 2] ^= i & 1 ? 0x80 : 1;
            acc += verify(p, I.net, pub, I.m, t);
        }
        printf("byte flips (2 a byte) %d accepted %d\n", 2 * p.len, acc);
        acc = 0;
        {
            auto t = s;
            t.push_back(0);
            acc += verify(p, I.net, pub, I.m, t);
            t = s;
            t.pop_back();
            acc += verify(p, I.net, pub, I.m, t);
            acc += verify(SETS[si ^ 1], I.net, pub, I.m, s);
            t = s;
            t.resize(SETS[si ^ 1].len);
            acc += verify(SETS[si ^ 1], I.net, pub, I.m, t);
            for (int i = 0; i < 32; i++) {
                V q = pub;
                ((u8 *)q.data())[i] ^= 1;
                acc += verify(p, I.net, q, I.m, s);
                D m = I.m;
                ((u8 *)m.data())[i] ^= 1;
                acc += verify(p, I.net, pub, m, s);
                m = I.net;
                ((u8 *)m.data())[i] ^= 1;
                acc += verify(p, m, pub, I.m, s);
            }
        }
        printf("length/set/pk/m/net 100 accepted %d\n", acc);
        D z, zp;
        gen(I.seed, I.net, I.idx, z, zp);
        acc = 0;
#pragma omp parallel for reduction(+ : acc)
        for (int i = 0; i < 32; i++) {
            D y = z;
            ((u8 *)y.data())[i] ^= 1;
            u8 v[496], q[32];
            wiresS((u8 *)y.data(), v, q);
            acc += verify(p, I.net, pub, I.m, signw(p, I, pub, v, y, zp));
        }
        printf("wrong key byte 32 accepted %d\n", acc);
        acc = 0;
        int one = 0;
#pragma omp parallel for reduction(+ : acc, one) schedule(dynamic)
        for (int u = 0; u < 480; u++) {
            u8 v[496], q[32];
            wiresS((u8 *)z.data(), v, q, u, 1 + u % 255);
            V pb = packq(q);
            vector<u8> by(536, 0);
            memcpy(by.data(), v, 496);
            memcpy(&by[496], q, 32);
            by[528] = 1;
            int nb = 0;
            for (int w = 0; w < 480; w++) {
                u8 x = 0;
                for (auto &c : RS.xs[w]) x ^= em(c.second, by[c.first]);
                nb += (SB[x] ^ 0x63) != v[w];
            }
            one += nb == 1;
            acc += verify(p, I.net, pb, I.m, signw(p, I, pb, v, z, zp));
        }
        printf("one false gate 480 (exactly one false: %d) accepted %d\n", one, acc);
        acc = 0;
        for (int i = 0; i < 16; i++) {
            u8 v[496], q[32];
            wiresS((u8 *)z.data(), v, q);
            q[16 + i] ^= 0x40;
            V pb = packq(q);
            acc += verify(p, I.net, pb, I.m, signw(p, I, pb, v, z, zp));
        }
        printf("false claim byte 16 accepted %d\n", acc);
        int E = 3 + p.nz + 1 + 6 + p.ka + 1;
        for (int e = 0; e < E; e++) {
            Opt o;
            o.skipE = e;
            V pb;
            auto t = sign(p, I, pb, o);
            Opt o2;
            o2.badE = e;
            auto t2 = sign(p, I, pb, o2);
            printf("e%d notleast:%s notgood:%s; ", e,
                   t.empty()                      ? "-"
                   : verify(p, I.net, pb, I.m, t) ? "acc"
                                                  : "rej",
                   t2.empty()                      ? "-"
                   : verify(p, I.net, pb, I.m, t2) ? "ACC"
                                                   : "rej");
        }
        puts("");
        // keys with a zero S-box input
        int zk = 0, zo = 0;
        for (int i = 0; i < 40; i++) {
            In J = I;
            J.idx = 1000 + i;
            D z, zp;
            gen(J.seed, J.net, J.idx, z, zp);
            u8 v[496], q[32];
            wiresS((u8 *)z.data(), v, q);
            bool zz = 0;
            for (int u = 0; u < 473; u++) zz |= !v[u];
            if (zz) {
                zk++;
                V pb;
                auto t = sign(p, J, pb);
                zo += verify(p, J.net, pb, J.m, t);
            }
        }
        printf("zero-input keys %d accepted %d\n", zk, zo);
    }
}
