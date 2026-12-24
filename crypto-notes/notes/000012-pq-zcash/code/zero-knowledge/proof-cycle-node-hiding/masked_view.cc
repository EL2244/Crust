// The masked proof of Section 3 at toy size, with K = GF(256) and F = K[y]/(y^3+y+1).
//
//   g++ -O2 -o masked_view masked_view.cc
//   ./masked_view JOB [prefix]      (jobs 0-5: good challenges; jobs 6-10: controls)
//
// At fixed challenges the view is an affine function of the mask bits, once the second message
// of N3 is changed by m' += sum eta^l a'b'/l1^2, which uses only elements that are sent. So its
// distribution is uniform on an affine space over GF(2), and two distributions can be compared
// exactly, by computing ranks.
#include <bits/stdc++.h>
using namespace std;

// E is an element of F, B a word (an element of K), V a vector over F and R a vector of bits.
typedef uint32_t E;
typedef uint8_t B;
typedef vector<E> V;
typedef vector<uint64_t> R;

// Field arithmetic. km is the multiplication table of K; mk multiplies by a word and my by y.
static B km[256][256];
static inline E mk(E a, B k) { return km[a & 255][k] | km[a >> 8 & 255][k] << 8 | km[a >> 16][k] << 16; }
static inline E my(E a) {
    B z = a >> 16;
    return z | ((a & 255) ^ z) << 8 | (a >> 8 & 255) << 16;
}
static inline E mul(E a, E b) { return mk(a, b & 255) ^ my(mk(a, b >> 8 & 255) ^ my(mk(a, b >> 16))); }
E pw(E a, uint64_t n) {
    E r = 1;
    for (; n; n >>= 1, a = mul(a, a))
        if (n & 1) r = mul(r, a);
    return r;
}
E inv(E a) { return pw(a, (1 << 24) - 2); }

// Sizes: 2^NB blocks of 16 words, NV zerocheck variables, 2^NG constraints, ZB blocks of zone,
// K0 positions, RW nonzero rows, T opened columns and NP padded elements. Blocks M0 to M0+3
// mask s'. The "star" word, at row SR and position STAR, plays the part of W_42[96].
const int NB = 6, NV = 10, NG = 7, ZB = 34, K0 = 120, RW = 7, T = 4, M0 = 4, STAR = 16, SR = 5, NP = 50;

// The Cantor basis, and the evaluation point omega(t).
B can[8];
B om(int t) {
    B r = 0;
    for (int i = 0; i < 8; i++)
        if (t >> i & 1) r ^= can[i];
    return r;
}

// The values eq(r, i) for i < 2^n.
V eqt(const E *r, int n) {
    V t(1, 1);
    for (int b = 0; b < n; b++) {
        int h = t.size();
        t.resize(2 * h);
        for (int i = 0; i < h; i++) {
            t[i + h] = mul(t[i], r[b]);
            t[i] ^= t[i + h];
        }
    }
    return t;
}
mt19937_64 g(1);

// The sparse matrices M_s, the bit matrices A, B and C, the Lagrange basis and its vanishing polynomial.
struct Ent {
    int row, col;
    E c;
};
vector<Ent> M[13];      /* 0 1 2 mul, 3 lin, 4 dot c, 5.. a, 9.. b */
vector<int> bm[3][128]; /* bit index i*16+j */
B L[8][8], sg[9];

// The challenges, in the order in which they are drawn.
struct Co {
    E rho, z, y[NV], l1, al, l[4], l2, s[2], th[3], l3;
    int t[T];
};
typedef array<B, 1024> Tb; // W[u*16+j]

// A random circuit that does not read the zone.
void circuit(int seed) {
    mt19937_64 q(seed);
    for (auto &m : M) m.clear();
    auto form = [&](int s, int row, int u) {
        for (int k = 0; k < 3; k++)
            M[s].push_back({row, (int)((ZB + q() % (u - ZB)) * 16 + 4 + q() % 10), (E)(q() & 0xffffff)});
    };
    auto out = [&](int s, int row, int u, int j) {
        for (int k = 0; k < 3; k++) M[s].push_back({row, u * 16 + j + k, (E)1 << 8 * k});
    };
    for (int u = ZB + 1; u < 60; u++) {
        int r = 5 * (u - ZB) % 128;
        form(0, r, u);
        form(1, r, u);
        out(2, r, u, 6);
        if (u & 1) {
            for (int i = 0; i < 8; i++) form(5 + i, r, u);
            out(4, r, u, 9);
        } else {
            form(3, r, u);
            out(3, r, u, 9);
        }
    }
}

// M_s applied to a table; then one row of a bit matrix applied to block u.
V app(int s, const Tb &w) {
    V o(128);
    for (auto &e : M[s]) o[e.row] ^= mk(e.c, w[e.col]);
    return o;
}
int bit(const Tb &w, int k, int u, int r) {
    int s = 0;
    for (int c : bm[k][r]) s ^= w[u * 16 + (c & 15)] >> (c >> 4) & 1;
    return s;
}

// A satisfying table. Its free words are all 0 (kind 0), all 255 (kind 1) or random.
Tb witness(int kind, const B *x) {
    Tb w{};
    for (int u = ZB; u < 60; u++) {
        for (int j = 6; j < 14; j++) w[u * 16 + j] = kind == 0 ? 0 : kind == 1 ? 255 : g();
        if (u == ZB)
            for (int i = 0; i < 4; i++) w[u * 16 + 8 + i] = x[i];
        else {
            int r = 5 * (u - ZB) % 128;
            for (int j = 6; j < 12; j++) w[u * 16 + j] = 0;
            E a = mul(app(0, w)[r], app(1, w)[r]), b = 0;
            if (u & 1)
                for (int i = 0; i < 4; i++) b ^= mul(app(5 + i, w)[r], app(9 + i, w)[r]);
            else
                b = app(3, w)[r];
            for (int k = 0; k < 3; k++) w[u * 16 + 6 + k] = a >> 8 * k, w[u * 16 + 9 + k] = b >> 8 * k;
        }
        for (int j = 0; j < 6; j++)
            for (int i = 0; i < 8; i++) w[u * 16 + j] |= (bit(w, 0, u, i * 16 + j) & bit(w, 1, u, i * 16 + j)) << i;
    }
    return w;
}

// Fix the lowest variable of a multilinear extension to x.
void fold(V &v, E x) {
    for (size_t i = 0; i < v.size() / 2; i++) v[i] = v[2 * i] ^ mul(x, v[2 * i] ^ v[2 * i + 1]);
    v.resize(v.size() / 2);
}

// The index of the word at row nu and position p.
int at(int nu, int p) { return (p >> 1) * 16 + 2 * nu + (p & 1); }

// Switches for the controls: let two elements share a pad; leave the star word out of L2.
int share = 0, nostar = 0;

// The prover, fed fixed challenges. The constructor computes the public weights.
struct P {
    Co c;
    const B *x;
    E r[NV], eta[3], lz[8], s3;
    V key, tv, ev, n, Wt, tt, mm;
    bool div; // tv: true values up to L1, memoised on (w_s, z)
    P(Co c_, const B *x_) : c(c_), x(x_) {
        for (int e = 0; e < 3; e++) {
            E a = 1 << (1 << e);
            r[e] = mul(a, inv(a ^ 1));
        }
        E p = c.rho;
        for (int e = 3; e < NV; e++) r[e] = p, p = mul(p, p);
        eta[0] = 1, eta[1] = p, eta[2] = mul(p, p);
        s3 = 0;
        for (int k = 8; k >= 0; k--) s3 = mul(s3, c.z) ^ sg[k];
        for (int i = 0; i < 8; i++) {
            lz[i] = 0;
            for (int k = 7; k >= 0; k--) lz[i] = mul(lz[i], c.z) ^ L[i][k];
        }
        V ej = eqt(c.l, 4), eu = eqt(c.y + 4, NB), em = eqt(c.y + 4, 2), eg = eqt(c.y + 3, NG), ei = eqt(c.y + 1, 2),
          ri = eqt(r + 1, 2), ex = eqt(c.y, 2);
        mm.assign(1024, 0);
        tt = Wt = mm;
        for (int k = 0; k < 1024; k++) {
            int u = k >> 4;
            if (u >= M0 && u < M0 + 4) mm[k] = mul(em[u - M0], ej[k & 15]);
            tt[k] = (u < ZB ? 0 : mul(eu[u], ej[k & 15])) ^ mul(c.l2, mm[k]);
            for (int n = 0; n < 8; n++) Wt[k] ^= pw(mul(c.s[n / 4], tt[k]), 1 << n);
        }
        auto a = [&](int k) { return pw(c.al, k); };
        E cf[13] = {a(3), a(4), eta[1], a(5), mul(eta[2], mul(ei[0], inv(ri[0])))},
          sc = mul(mul(c.l[0], c.l[1]), mul(c.l[2], c.l[3]));
        for (int i = 0; i < 4; i++) cf[5 + i] = mul(a(6), mul(ei[i], inv(ri[i]))), cf[9 + i] = mul(a(7), ei[i]);
        for (int s = 0; s < 13; s++)
            for (auto &e : M[s]) Wt[e.col] ^= mul(mul(sc, cf[s]), mul(eg[e.row], e.c));
        for (int i = 0; i < 4; i++) Wt[ZB * 16 + 8 + i] ^= mul(sc, mul(a(8), ex[i]));
        if (!nostar) Wt[at(SR, STAR)] ^= c.l2;
    }

    // The true values of N1, N2, N4 and L1.
    void front(const Tb &w) {
        V ws[13], k;
        for (int s = 0; s < 13; s++) ws[s] = app(s, w), k.insert(k.end(), ws[s].begin(), ws[s].end());
        k.insert(k.end(), w.begin() + ZB * 16, w.end());
        if (k == key) return;
        key = k;
        tv.clear();
        V t[3][3], er = eqt(r, NV), ri = eqt(r + 1, 2);
        E po[15] = {};
        for (auto &a : t)
            for (auto &b : a) b.assign(1024, 0);
        for (int y = 0; y < 1024; y++) {
            int u = y >> 4, j = y & 15, i = y >> 1 & 3, q = y >> 3;
            B pl[3][8] = {};
            if (u >= ZB)
                for (int k = 0; k < 3; k++)
                    for (int b = 0; b < 8; b++)
                        if (bit(w, k, u, b * 16 + j)) {
                            t[0][k][y] ^= lz[b];
                            for (int d = 0; d < 8; d++) pl[k][d] ^= L[b][d];
                        }
            for (int k = 0; k < 3; k++) t[1][k][y] = ws[k][q];
            t[2][0][y] = mul(inv(ri[i]), ws[5 + i][q]);
            t[2][1][y] = ws[9 + i][q];
            t[2][2][y] = i ? 0 : mul(inv(ri[0]), ws[4][q]);
            B pr[15] = {};
            for (int a = 0; a < 8; a++) {
                pr[a] ^= pl[2][a];
                for (int b = 0; b < 8; b++) pr[a + b] ^= km[pl[0][a]][pl[1][b]];
            }
            for (int d = 0; d < 15; d++) po[d] ^= mk(er[y], pr[d]);
            for (int l = 1; l < 3; l++) po[0] ^= mul(mul(er[y], eta[l]), mul(t[l][0][y], t[l][1][y]) ^ t[l][2][y]);
        }
        V qo(7);
        for (int d = 14; d >= 8; d--) {
            qo[d - 8] = po[d];
            for (int k = 0; k <= 8; k++) po[d - 8 + k] ^= mk(qo[d - 8], sg[k]);
        }
        div = 1;
        for (int d = 0; d < 8; d++) div &= !po[d];
        tv = qo;
        for (int e = 0; e < NV; e++) {
            V q = eqt(r + e + 1, NV - e - 1);
            E h0 = 0, h1 = 0, h2 = 0;
            for (int l = 0; l < 3; l++)
                for (size_t i = 0; i < q.size(); i++) {
                    E u = mul(q[i], eta[l]), *a = &t[l][0][2 * i], *b = &t[l][1][2 * i], *d = &t[l][2][2 * i];
                    h0 ^= mul(u, mul(a[0], b[0]) ^ d[0]);
                    h1 ^= mul(u, mul(a[1], b[1]) ^ d[1]);
                    h2 ^= mul(u, mul(a[0] ^ a[1], b[0] ^ b[1]));
                }
            tv.push_back(h0 ^ h1 ^ h2);
            tv.push_back(h2);
            for (auto &a : t)
                for (auto &b : a) fold(b, c.y[e]);
        }
        ev.clear();
        for (int l = 0; l < 3; l++) ev.push_back(t[l][0][0]), ev.push_back(t[l][1][0]);
        V N(128), z(128), ej = eqt(c.y, 4), eu = eqt(c.y + 4, NB);
        E cf[3] = {c.al, mul(c.al, c.al), 1};
        for (int k = 0; k < 3; k++)
            for (int q = 0; q < 128; q++)
                for (int y : bm[k][q]) N[y] ^= mul(cf[k], mul(lz[q >> 4], ej[q & 15]));
        for (int u = ZB; u < 64; u++)
            for (int q = 0; q < 128; q++)
                if (w[u * 16 + (q & 15)] >> (q >> 4) & 1) z[q] ^= eu[u];
        for (int e = 0; e < 4; e++) {
            E h0 = 0, h2 = 0;
            for (size_t i = 0; i < N.size(); i += 2) h0 ^= mul(N[i], z[i]), h2 ^= mul(N[i] ^ N[i + 1], z[i] ^ z[i + 1]);
            tv.push_back(h0);
            tv.push_back(h2);
            fold(N, c.l[e]);
            fold(z, c.l[e]);
        }
        n = N;
    }
    // view: 50 padded and 8 s' in order of sending, E0, E2, f1, columns. ok: identity and both equations
    V run(const Tb &w, const V &G, bool &ok) {
        front(w);
        V o, Gw(K0);
        E cc = 0;
        int p = STAR + 8, k = 7;
        auto nx = [&] {
            int q = p++;
            return share && q == 30 ? 29 : q;
        };
        auto pad = [&](E v, int q) {
            o.push_back(v ^ G[q]);
            return o.back();
        };
        E zp = s3;
        for (int i = 0; i < 7; i++) cc ^= mul(zp, pad(tv[i], STAR + 1 + i)), Gw[STAR + 1 + i] ^= zp, zp = mul(zp, c.z);
        for (int e = 0; e < NV; e++)
            for (E f : {r[e] ^ c.y[e], r[e] ^ mul(c.y[e], c.y[e])}) {
                int q = nx();
                cc ^= mul(f, pad(tv[k++], q));
                Gw[q] ^= f;
            }
        int q3[2] = {nx(), nx()}, q4[6];
        for (int &q : q4) q = nx();
        E m1 = 0, m2 = 0;
        for (int l = 0; l < 3; l++)
            m1 ^= mul(eta[l], mul(ev[2 * l], G[q4[2 * l + 1]]) ^ mul(ev[2 * l + 1], G[q4[2 * l]])),
                m2 ^= mul(eta[l], mul(G[q4[2 * l]], G[q4[2 * l + 1]]));
        E l11 = mul(c.l1, c.l1), sq = 0;
        cc ^= mul(c.l1, pad(m1, q3[0]));
        cc ^= mul(l11, pad(m2, q3[1]));
        Gw[q3[0]] ^= c.l1;
        Gw[q3[1]] ^= l11;
        int i2 = o.size() - 1;
        for (int l = 0; l < 3; l++) {
            E a = ev[2 * l] ^ mul(c.l1, G[q4[2 * l]]), b = ev[2 * l + 1] ^ mul(c.l1, G[q4[2 * l + 1]]),
              u = pw(c.al, l ? 3 * l : 1), v = mul(u, c.al);
            o.push_back(a);
            o.push_back(b);
            sq ^= mul(eta[l], mul(a, b));
            cc ^= mul(u, a) ^ mul(v, b);
            Gw[q4[2 * l]] ^= mul(c.l1, u);
            Gw[q4[2 * l + 1]] ^= mul(c.l1, v);
        }
        cc ^= sq;
        V ex = eqt(c.y, 2);
        for (int i = 0; i < 4; i++) cc ^= mul(pw(c.al, 8), mk(ex[i], x[i]));
        if (c.l1)
            o[i2] ^= mul(sq, il);
        else
            o[i2] = 0; // l1 = 0: this word is dropped from the view
        auto sum = [&](E h0, E h2, E y) {
            int a = nx(), b = nx();
            E m = pad(h0, a), n = pad(h2, b);
            cc = m ^ mul(y, cc ^ n) ^ mul(mul(y, y), n);
            for (E &e : Gw)
                if (e) e = mul(e, y);
            Gw[a] ^= 1;
            Gw[b] ^= y ^ mul(y, y);
        };
        for (int e = 0; e < 4; e++) sum(tv[k], tv[k + 1], c.l[e]), k += 2;
        E oo[8] = {}, s[8] = {};
        for (int q = 0; q < 1024; q++)
            if (w[q])
                for (int i = 0; i < 8; i++)
                    if (w[q] >> i & 1) oo[i] ^= mm[q], s[i] ^= tt[q];
        E m3 = nostar ? 0 : w[at(SR, STAR)];
        for (int i = 0; i < 8; i++) m3 ^= mul(n[i], oo[i]);
        {
            int q = nx();
            cc ^= mul(c.l2, pad(m3, q));
            Gw[q] ^= c.l2;
        }
        for (int i = 0; i < 8; i++) {
            o.push_back(s[i]);
            cc ^= mul(n[i], s[i]);
            E a = mul(c.s[0], s[i]), b = mul(c.s[1], s[i]);
            for (int q = 0; q < 8; q++) cc ^= mk(q < 4 ? a : b, 1 << i), a = mul(a, a), b = mul(b, b);
        }
        V a(1024), f(1024);
        for (int q = 0; q < 1024; q++) a[q] = Wt[at(q & 7, q >> 3)], f[q] = w[at(q & 7, q >> 3)];
        for (int e = 0; e < 3; e++) {
            E h0 = 0, h2 = 0;
            for (size_t i = 0; i < a.size(); i += 2)
                if (a[i] | a[i + 1]) h0 ^= mul(a[i], f[i]), h2 ^= mul(a[i] ^ a[i + 1], f[i] ^ f[i + 1]);
            sum(h0, h2, c.th[e]);
            fold(a, c.th[e]);
            fold(f, c.th[e]);
        }
        assert(p == STAR + 1 + NP);
        E e0 = 0, e2 = 0, id = cc, lhs = 0;
        for (int q = 0; q < K0; q++)
            e0 ^= mul(Gw[q], f[q]), e2 ^= mul(a[q], G[q]), id ^= mul(a[q], f[q]) ^ mul(Gw[q], G[q]);
        o.push_back(e0);
        o.push_back(e2);
        for (int q = 0; q < K0; q++) o.push_back(f[q] ^ mul(c.l3, G[q])), lhs ^= mul(o.back(), mul(c.l3, a[q]) ^ Gw[q]);
        ok = !id && lhs == (e0 ^ mul(c.l3, cc ^ mul(c.l3, e2)));
        for (int j = 0; j < T; j++) {
            E u[8] = {};
            for (int q = 0; q < K0; q++) {
                B t = X[j][q];
                for (int v = 0; v < RW; v++) u[v] ^= km[t][w[at(v, q)]];
                u[7] ^= mk(G[q], t);
            }
            o.insert(o.end(), u, u + 8);
            E y = mul(c.l3, u[7]);
            V e = eqt(c.th, 3);
            for (int v = 0; v < RW; v++) y ^= mk(e[v], u[v]);
            for (int q = 0; q < K0; q++) y ^= mk(o[60 + q], X[j][q]);
            ok &= !y;
        }
        return o;
    }
    E il;
    B X[T][K0];
    void prep() {
        il = inv(mul(c.l1, c.l1));
        for (int j = 0; j < T; j++)
            for (int q = 0; q < K0; q++) {
                B t = 1;
                for (int b = 0; b < 7; b++)
                    if (q >> b & 1) t = km[t][om(c.t[j] >> b)];
                X[j][q] = t;
            }
    }
};

// A subspace over GF(2), kept in echelon form.
struct Sp {
    vector<R> b;
    vector<int> at;
    int rk = 0;
    Sp(int n) : at(n, -1) {}
    bool add(R v) {
        for (int w = v.size() - 1; w >= 0; w--)
            while (v[w]) {
                int t = 64 * w + 63 - __builtin_clzll(v[w]);
                if (at[t] < 0) {
                    at[t] = rk++;
                    b.push_back(v);
                    return 1;
                }
                auto &p = b[at[t]];
                for (int i = 0; i <= w; i++) v[i] ^= p[i];
            }
        return 0;
    }
};

// The difference of the first n elements of two views, as a vector of bits.
R pack(const V &a, const V &b, int n) {
    R r(n / 2 + 1);
    for (int i = 0; i < n; i++) r[i / 2] |= (uint64_t)(a[i] ^ b[i]) << 32 * (i & 1);
    return r;
}

// Which masks are drawn. The others stay zero.
typedef function<bool(int, int)> Keep; // (row or 7 for G, position)
struct Res {
    int r0, r1, rj;
    bool ok, aff;
};

// Flip each mask bit in turn, for two tables. r0 and r1 are the dimensions of the two views, and
// rj that of the smallest affine space that holds both, so the distributions are equal exactly
// if all three agree. ok: Lemma 5 and both equations held. aff: a random check of affinity held.
Res cmp(Co c, const B *x, const Tb &w0, const Tb &w1, Keep kp, int n) {
    Res o{0, 0, 0, 1, 1};
    Sp J(64 * (n / 2 + 1));
    V base[2];
    for (int s = 0; s < 2; s++) {
        P p(c, x);
        p.prep();
        Tb w = s ? w1 : w0;
        V G(K0);
        bool ok;
        base[s] = p.run(w, G, ok);
        o.ok &= ok;
        Sp S(J.at.size());
        Tb wr = w;
        V Gr = G;
        R acc(n / 2 + 1);
        for (int q = K0 - 1; q >= 0; q--)
            for (int v = 7; v >= 0; v--)
                if ((v == 7 || q < 2 * ZB) && kp(v, q))
                    for (int i = 0; i < (v == 7 ? 24 : 8); i++) {
                        auto fl = [&](Tb &w, V &G) {
                            if (v == 7)
                                G[q] ^= 1 << i;
                            else
                                w[at(v, q)] ^= 1 << i;
                        };
                        fl(w, G);
                        R d = pack(p.run(w, G, ok), base[s], n);
                        o.ok &= ok;
                        fl(w, G);
                        if (g() & 1) {
                            fl(wr, Gr);
                            for (size_t k = 0; k < d.size(); k++) acc[k] ^= d[k];
                        }
                        if (S.add(d)) J.add(d);
                    }
        o.aff &= pack(p.run(wr, Gr, ok), base[s], n) == acc;
        o.ok &= ok;
        (s ? o.r1 : o.r0) = S.rk;
    }
    J.add(pack(base[0], base[1], n));
    o.rj = J.rk;
    return o;
}

// Whether the challenges pass T3 and T4.
bool good(const Co &c) {
    P p(c, 0);
    Sp a(64), b(64);
    for (int k = 0; k < 1024; k++)
        if ((k & 15) < 14) a.add({p.mm[k]});
    V e = eqt(c.th, 3);
    for (int v = 0; v < 4; v++)
        for (int i = 0; i < 8; i++) b.add({mk(e[v], 1 << i)});
    return c.l1 && c.l2 && c.l3 && a.rk == 24 && b.rk == 24 && e[SR];
}
int main(int ac, char **av) {
    int job = ac > 1 ? atoi(av[1]) : -1;
    if (job < 0 || job > 10) return fputs("usage: masked_view JOB [prefix], with JOB from 0 to 10\n", stderr), 2;
    for (int a = 0; a < 256; a++)
        for (int b = 0; b < 256; b++) {
            int r = 0, u = a;
            for (int i = 0; i < 8; i++, u = u << 1 ^ (u >> 7) * 0x11b)
                if (b >> i & 1) r ^= u;
            km[a][b] = r;
        }
    can[0] = 1;
    for (int i = 1; i < 8; i++)
        for (int a = 0; a < 256; a += 2)
            if ((km[a][a] ^ a) == can[i - 1]) can[i] = a;
    auto pr = [&](int skip, B *o) {
        memset(o, 0, skip < 0 ? 9 : 8);
        o[0] = 1;
        int d = 0;
        B dn = 1;
        for (int i = 0; i < 8; i++)
            if (i != skip) {
                for (int k = ++d; k >= 0; k--) o[k] = (k ? o[k - 1] : 0) ^ km[o[k]][om(i)];
                if (skip >= 0) dn = km[dn][om(i) ^ om(skip)];
            }
        for (int k = 0; k <= d; k++) o[k] = km[o[k]][inv(dn)];
    };
    pr(-1, sg);
    for (int i = 0; i < 8; i++) pr(i, L[i]);
    for (int q = 0; q < 128; q++)
        if ((q & 15) < 6) {
            for (int k = 0; k < 2; k++)
                for (int i = 0; i < 3; i++) bm[k][q].push_back(g() % 8 * 16 + 6 + g() % 8);
            bm[2][q] = {q};
        }
    g.seed(100 + job);
    circuit(job % 3);
    B x[4] = {1, 7, 0, 200};
    Tb w[4];
    for (int k = 0; k < 4; k++) w[k] = witness(k, x);
    auto rc = [&] {
        Co c;
        E *p = &c.rho;
        for (int i = 0; i < 25; i++) p[i] = g() & 0xffffff;
        for (int j = 0; j < T; j++) c.t[j] = 64 * j + g() % 64;
        return c;
    };
    const int ALL = 60 + K0 + 8 * T, FREE = 24 * (K0 + 8 + NP + 1) + 8 * RW * T;
    Keep all = [](int, int) { return true; };
    auto show = [&](const char *s, Co c, int a, int b, Keep k, int n) {
        Res r = cmp(c, x, w[a], w[b], k, n);
        printf("%-46s good %d tables %d,%d ranks %d %d joint %d (free %d) %s; identity %d affine %d\n", s, good(c), a,
               b, r.r0, r.r1, r.rj, n == ALL ? FREE : 24 * n, r.rj == r.r0 && r.rj == r.r1 ? "EQUAL" : "DIFFER", r.ok,
               r.aff);
        fflush(stdout);
    };

    // Good challenges: uniform ones, and ones with many entries forced to 0, to 1 or into K.
    if (job < 6) {
        int n = 0;
        for (int i = 0; n < 14; i++) {
            Co c = rc();
            E *p = &c.rho;
            if (i > 1)
                for (int k = 0; k < 25; k++) {
                    int d = g() % 8;
                    if (d < 2)
                        p[k] = d;
                    else if (d == 2)
                        p[k] &= 255;
                }
            if (i & 1)
                for (int j = 0; j < T; j++) c.t[j] = 64 * j;
            if (!good(c)) continue;
            show(i > 1 ? "corner coins (0, 1, K)" : "uniform coins", c, n % 4, (n + 1 + n / 4 % 3) % 4, all,
                 ac > 2 ? 60 : ALL);
            n++;
        }
    }
    Co c = rc(), d;
    auto rg = [](int v0, int v1, int a, int b) {
        return Keep([=](int v, int q) { return !(v >= v0 && v < v1 && q >= a && q < b); });
    };

    // Jobs 6 and 7: leave out some masks, or reuse a pad.
    if (job == 6) {
        show("drop zone, mask places", c, 2, 3, rg(0, 7, 8, 16), ALL);
        show("drop zone, star place", c, 2, 3, rg(0, 7, 16, 17), ALL);
        d = c;
        d.s[0] = d.s[1] = 0;
        show("  same, sigma = 0", d, 2, 3, rg(0, 7, 16, 17), ALL);
        show("  sigma = 0, only rows < 4 dropped", d, 2, 3, rg(0, 4, 16, 17), ALL);
        show("drop zone, one pad place", c, 2, 3, rg(0, 7, 40, 41), ALL);
        show("drop G, one pad place", c, 2, 3, rg(7, 8, 40, 41), ALL);
        show("drop G, one witness place", c, 2, 3, rg(7, 8, 90, 91), ALL);
    }
    if (job == 7) {
        show("drop zone below 4", c, 2, 3, rg(0, 7, 0, 4), ALL);
        show("drop zone below 8 and 67", c, 2, 3, [](int v, int q) { return v == 7 || q >= 8 && q < 67; }, ALL);
        show(
            "only the named masks", c, 2, 3,
            [](int v, int q) { return v == 7 || q < 4 || q >= 8 && q < 16 || q >= 16 && q < 67 && v < 4; }, ALL);
        show(
            "named masks less place 3", c, 2, 3,
            [](int v, int q) { return v == 7 || q < 3 || q >= 8 && q < 16 || q >= 16 && q < 67 && v < 4; }, ALL);
        show(
            "named, row 6 at mask places and 3 dropped", c, 2, 3,
            [](int v, int q) {
                return v == 7 || q < 3 || v < 6 && (q == 3 || q >= 8 && q < 16) || q >= 16 && q < 67 && v < 4;
            },
            ALL);
        share = 1;
        show("two elements share a pad", c, 2, 3, all, ALL);
        share = 0;
        nostar = 1;
        show("no star term", c, 2, 3, all, ALL);
        d = c;
        d.s[0] = d.s[1] = 0;
        show("no star term, sigma = 0", d, 2, 3, all, ALL);
    }

    // Jobs 8 and 9: challenges at which the prover stops, and prefixes of their views.
    if (job == 8) {
        d = c;
        d.l1 = 0;
        show("l1 = 0", d, 2, 3, all, ALL);
        show("  prefix through N3", d, 2, 3, all, 29);
        d = c;
        d.l2 = 0;
        show("l2 = 0", d, 2, 3, all, ALL);
        show("  prefix through L2", d, 2, 3, all, 44);
        d = c;
        d.l3 = 0;
        show("l3 = 0", d, 2, 3, all, ALL);
        show("  prefix through E2", d, 2, 3, all, 60);
        d = c;
        for (E &e : d.l) e &= 255;
        d.y[4] &= 255;
        d.y[5] &= 255;
        show("mask weights do not span F", d, 2, 3, all, ALL);
        show("  prefix through L2", d, 2, 3, all, 44);
    }
    if (job == 9) {
        d = c;
        for (E &e : d.th) e &= 255;
        show("theta in K", d, 2, 3, all, ALL);
        show("  prefix through L4 rounds", d, 2, 3, all, 58);
        show("  prefix through E2", d, 2, 3, all, 60);
        d = c;
        d.th[0] &= 255;
        show("one theta in K (test fails, other rows span)", d, 2, 3, all, ALL);
        d = c;
        d.th[2] = 0;
        show("eq(theta, star) = 0", d, 2, 3, all, ALL);
        d.s[0] = d.s[1] = 0;
        show("  same, sigma = 0", d, 2, 3, all, ALL);
        show("  prefix through E2", d, 2, 3, all, 60);
        d = c;
        d.z = om(3);
        d.rho = 0;
        show("z a node, rho = 0", d, 2, 3, all, ALL);
    }

    // Tables that do not satisfy the circuit, and circuits that read the zone.
    if (job == 10) {
        for (int k : {ZB * 16 + 9, 40 * 16 + 2, 41 * 16 + 7, 41 * 16 + 10, 42 * 16 + 10}) {
            w[0] = w[3];
            w[0][k] ^= 4;
            show("invalid table", c, 2, 0, all, ALL);
        }
        for (int s : {0, 3}) {
            M[s].push_back({5, at(3, 40), 1});
            show("circuit reads the zone", c, 2, 3, all, ALL);
            M[s].pop_back();
        }
    }
}
