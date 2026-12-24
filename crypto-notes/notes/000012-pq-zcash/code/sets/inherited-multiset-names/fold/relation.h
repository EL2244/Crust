#include "../../../shared/ring-fold/kernels.h"
#include <array>
#include <algorithm>
// columns [z digits 10 | fresh Q] ranged; [pages | 2 lists (4 cols) | helper] unranged; [B]. op 0 Merge 1 Quot(big=in0)
// 2 Quot(big=in1) 3 Part(in0) 4 Concat
static const int AR = 2, FQ = NFQ, KB = NKB, J = 2, WT = 32, E_ = KA * D, N8 = NJ / 8, NN = 4 * NJ, GC = 5 * AR + 1;
static int g1n, g2n, gn, kQ, oP, oS, oH, kL, kk, ck[200], OFFM;
static const u64 OFF = ((1ULL << 36) - 1) / 3;
static u64 *A1;
enum {
    oMONO = 1,
    oONE = 2,
    oRANK = 4,
    oROUTE = 8,
    oORD = 16,
    oRNG = 32,
    oPAD = 64,
    oSEL = 128,
    oERASE = 256,
    oRED = 512
};
static K mult(K w) {
    K r;
    r.a[0] = w.a[3] * NR % Q;
    r.a[1] = w.a[0];
    r.a[2] = w.a[1];
    r.a[3] = w.a[2];
    return r;
}
typedef array<u64, 4> El; // word 0 most significant
struct Set {
    vector<El> x;
    vector<u8> f;
    i8 *col[2] = {0, 0};
    vector<u64> C;
    int nr;
};
struct Sc {
    K v, v2, rhs, dv, vn[2], t[10], rj[LN], rt[14], xi, al[AR * KA], a2[2 * J * KA], eta, a, fe;
    G rho[LN], ys;
    u64 op = 4, tot = 0, sz = 0, ty = 1, st = 0, key[2] = {0, 0};
}; // all scalars of an instance (absorbed whole by the parent)
struct Pub : Sc {
    vector<u64> Dc;
    vector<K> msg;
    vector<G> gm, y;
    G app;
    u64 nonce = 0;
    K vo;
    vector<i8> c;
    u64 h[4] = {0}, hd[4] = {0};
};
struct Obj {
    Pub p;
    vector<i8 *> Gc;
    vector<u64> C;
    vector<K> Vv;
    int16_t *z;
    const Set *hs = 0;
};
static void pack(i8 *const *col, size_t e, const u64 *v, int st) {
    for (int c = 0; c < D; c++) {
        u64 x = v[c * st] + OFF;
        if (x >= Q) x -= Q;
        if ((e & (NJ - 1)) + 18 <= NJ) {
            i8 *o = col[e >> LN] + c * NS + (e & (NJ - 1));
            const u64 m = 0x0303030303030303;
            _mm_storeu_si128((__m128i *)o,
                             _mm_sub_epi8(_mm_set_epi64x(_pdep_u64(x >> 16, m), _pdep_u64(x, m)), _mm_set1_epi8(1)));
            o[16] = (x >> 32 & 3) - 1;
            o[17] = (x >> 34) - 1;
            continue;
        }
        for (int t = 0; t < 18; t++) {
            size_t f = e + t;
            col[f >> LN][c * NS + (f & (NJ - 1))] = (x >> 2 * t & 3) - 1;
        }
    }
}
static constexpr u64 ipw(u64 b, int n) { return n ? b * ipw(b, n - 1) : 1; }
template <int B, int N> struct Dg {
    uint16_t T[B * B];
    Dg() {
        for (int i = 0; i < B * B; i++) T[i] = (u8)(i % B - B / 2) | (u8)(i / B - B / 2) << 8;
    }
    inline void operator()(u64 v, i8 *o) const {
        constexpr u64 of = B / 2 * ((ipw(B, N) - 1) / (B - 1)), h = ipw(B, N / 4 * 2);
        u64 x = v + of - (v > Q / 2 ? Q : 0);
        if (x >= ipw(B, N)) x -= Q;
        u64 a = x % h, b = x / h;
        for (int t = 0; t < N / 4 * 2; t += 2, a /= B * B) memcpy(o + t, &T[a % (B * B)], 2);
        int t = N / 4 * 2;
        for (; t + 1 < N; t += 2, b /= B * B) memcpy(o + t, &T[b % (B * B)], 2);
        if (t < N) o[t] = b - B / 2;
    }
};
template <int B, int N> static void packB(i8 *const *col, size_t e, const u64 *v, int st) {
    static Dg<B, N> g;
    if ((e & (NJ - 1)) + N <= NJ) {
        i8 *o = col[e >> LN] + (e & (NJ - 1));
        for (int c = 0; c < D; c++) g(v[c * st], o + c * NS);
        return;
    }
    for (int c = 0; c < D; c++) {
        i8 o[20];
        g(v[c * st], o);
        for (int t = 0; t < N; t++) {
            size_t f = e + t;
            col[f >> LN][c * NS + (f & (NJ - 1))] = o[t];
        }
    }
}
static K evp(const u64 *v, const K *xp) {
    u128 a[4] = {0};
    for (int c = 0; c < D; c++)
        for (int l = 0; l < 4; l++) a[l] += (u128)v[c] * xp[c].a[l];
    K r;
    for (int l = 0; l < 4; l++) r.a[l] = r128(a[l]);
    return r;
}
static vector<K> pows(K x) {
    vector<K> p(256, K(1));
    for (int i = 1; i < 256; i++) p[i] = p[i - 1] * x;
    return p;
}
struct Term {
    int c0, n;
    vector<K> cf, lam;
};
static void setd(vector<K> &l, size_t e, K w, int B = 4, int N = 18) {
    for (int t = 0; t < N; t++) {
        l[e + t] = w;
        for (int a = 0; a < 4; a++) w.a[a] = r128(w.a[a] * B);
    }
}
static int cls(int i) { return i < 5 * AR || (i >= oS && i < oH) ? 1 : i >= oP && i < oS ? 2 : 0; }
static K cw(const Pub &p, int i, int row) {
    if (i < 5 * AR) return p.al[i / 5 * KA + row] * K(1 << 2 * (i % 5));
    if (i >= oS) return p.a2[(i - oS) * KA + row];
    K e = p.al[row];
    for (int u = oP; u <= i; u++) e = e * p.eta;
    return e;
}
static K terms(Tr &t, const Pub &p, const Pub *const *ch, vector<Term> &T) {
    auto xp = pows(p.xi);
    K ones, phi = xp[162] + xp[81] + K(1), cl = p.rhs;
    for (int c = 0; c < D; c++) ones = ones + xp[c];
    T.push_back({0, oS, xp, vector<K>((size_t)oS * NJ)});
    for (int I = 0; I < AR; I++) {
        auto &L = T[0].lam;
        const Pub &c = *ch[I];
        K be = t.k(), ga = t.k(), g2 = t.k(), de = t.k();
        size_t o1 = (size_t)(oP + I * gn) * NJ, o2 = o1 + (size_t)g1n * NJ,
               oq = (size_t)5 * AR * NJ + I * (KA + 4) * 18;
        for (int i = 0; i < kk; i++) {
            K x;
            for (int u = 0; u < D; u++) {
                if (c.c[i * D + u] > 0) x = x + xp[u];
                if (c.c[i * D + u] < 0) x = x - xp[u];
            }
            for (int r = 0; r < KA; r++) setd(L, o1 + (i * KA + r) * N1, x * p.al[I * KA + r], B1, N1);
            x = x * be;
            for (int a = 0; a < 4; a++, x = mult(x)) setd(L, o2 + (i * 4 + a) * N2, x, B2, N2);
        }
        for (int r = 0; r < 2 * KA; r++) setd(L, o1 + (kk * KA + r) * N1, p.a2[I * 2 * KA + r], B1, N1);
        for (int r = 0; r < KA; r++) {
            setd(L, oq + r * 18, K() - phi * p.al[I * KA + r]);
            cl = cl - K(171) * p.al[I * KA + r] * evp(A1 + r * D, xp.data());
        }
        K x = K() - phi * be;
        for (int a = 0; a < 4; a++, x = mult(x)) setd(L, oq + (KA + a) * 18, x);
        auto e = eqt(c.rj, LN);
        for (int j = 0; j < NJ; j++) {
            K w = K() - e[j] * be;
            for (int u = 0; u < 5; u++) {
                L[(size_t)(I * 5 + u) * NJ + j] = w;
                w = w + w;
                w = w + w;
            }
        }
        cl = cl - K(171) * be * ones;
        Term B{oP + I * gn + g1n, (kL * 4 * N2 + NJ - 1) / NJ, eqt(c.rt, 8), {}};
        B.lam.resize((size_t)B.n * NJ);
        auto ec = eqt(c.rt + 8, 6);
        for (int i = 0; i < kL; i++) {
            K w = ec[i] * (i < kQ ? ga + g2 : g2);
            for (int a = 0; a < 4; a++, w = mult(w)) setd(B.lam, (i * 4 + a) * N2, w, B2, N2);
        }
        cl = cl + ga * c.v + g2 * c.v2;
        int nc = oH;
        Term C{oP + I * gn, (nc * KA * N1 + NJ - 1) / NJ, pows(c.xi), {}};
        C.lam.resize((size_t)C.n * NJ);
        K d2 = t.k();
        for (int i = 0; i < nc; i++)
            if (cls(i))
                for (int r = 0; r < KA; r++)
                    setd(C.lam, (i * KA + r) * N1, cw(c, i, r) * (cls(i) == 1 ? de : d2), B1, N1);
        cl = cl + de * c.rhs + d2 * c.dv;
        T.push_back(B);
        T.push_back(C);
    }
    return cl;
}
static K kpow(K x, u64 e) {
    K r(1);
    for (; e; e >>= 1, x = x * x)
        if (e & 1) r = r * x;
    return r;
}
static int cel(int h, int i) { return i < 64 ? 64 * h + i : i < 80 ? 128 + 16 * h + i - 64 : 160 + h; }
typedef array<K, D> CW;
static void wphi(CW &w, int h, K s, K fe) {
    static K kf[4];
    static W pw[4][11];
    static int nx;
    int c = 0;
    while (c < 4 && !(kf[c] == fe)) c++;
    if (c == 4 || fe == K()) {
        c = nx++ & 3;
        kf[c] = fe;
        K x(1);
        for (int i = 0; i < 8; i++, x = x * fe) put(pw[c], i, x);
        W y = bc(x);
        for (int i = 1; i < 11; i++) pw[c][i] = pw[c][i - 1] * y;
    }
    W y = bc(s);
    for (int i = 0; i < 11; i++) {
        W z = pw[c][i] * y;
        for (int l = 0; l < 8 && 8 * i + l < 81; l++) {
            K &o = w[cel(h, 8 * i + l)];
            for (int a = 0; a < 4; a++) {
                i64 v = (i64)z.a[a][l] + o.a[a];
                o.a[a] = v < 0 ? v + Q : v >= (i64)Q ? v - Q : v;
            }
        }
    }
}
static void wwin(CW &w, int h, K s, const K *el, K fw) {
    K c;
    for (int l = 0; l < 16; l++) {
        K x = s * el[l];
        c = c + x;
        for (int i = 0; i < 4; i++) w[64 * h + 4 * l + i] = w[64 * h + 4 * l + i] + x * K(1 << 3 * i);
        w[128 + 16 * h + l] = w[128 + 16 * h + l] + x * K(4096);
    }
    w[160 + h] = w[160 + h] + c * K(35108) + s * fw;
}
static void ptabs(K a, K (*P)[16], K (*Q_)[16]) {
    K ia = kinv(a), p[4] = {K(1), a, a * a, a * a * a}, q[4] = {K(1), ia, ia * ia, ia * ia * ia};
    for (int k = 0; k < 4; k++)
        for (int x = 0; x < 16; x++) {
            int c = __builtin_popcount(x & ((1 << k) - 1));
            P[k][x] = x >> k & 1 ? p[c] : K();
            Q_[k][x] = x >> k & 1 ? K() : q[k - c];
        }
}
// weights of the end values t0..t7 on V of the helper, batched with m[]
static void wend(const Sc &c, const K *m, CW &w) {
    auto ek = eqt(c.rt + 12, 2), el = eqt(c.rt + 8, 4);
    K b = c.a, x;
    int o = 0;
    for (int f = 0; f < 3; f++) {
        x = m[f];
        for (int i = 0; i < (f < 2 ? 16 : 32); i++, x = x * b) w[o++] = x;
        b = kpow(b, 16);
    }
    K P[4][16], R[4][16];
    ptabs(c.a, P, R);
    x = K(1);
    K pre, th = c.fe;
    for (int i = 0; i < 16; i++, x = x * c.a) {
        K s = m[3] * x;
        for (int k = 0; k < 4; k++) s = s + ek[k] * (m[4] * P[k][i] + m[5] * R[k][i]);
        w[128 + i] = s;
        pre = pre + th * el[i];
        th = th * c.fe;
        s = m[6] * x + m[7] * (pre - el[0] + (i < 15 ? el[i + 1] : K()));
        for (int k = 0; k < 4; k++) w[64 + 16 * k + i] = ek[k] * s;
    }
}
// pending claim of a handle, batched: cell weights for 2 columns (+ shifted rows on column 0)
static K wpend(const Pub &c, K m0, K m1, CW *w) {
    if (c.op) {
        K x = m0;
        for (int k = 0; k < 4; k++, x = x * c.a) wphi(w[k / 2], k & 1, x, c.fe);
        return m0 * c.vo;
    }
    auto ek = eqt(c.rt + 12, 2), el = eqt(c.rt + 8, 4);
    K fn = K() - el[0] * K(65536), fc = K() - el[0] * K(65535) - (OFFM & oPAD ? K() : el[1] * K(131072));
    for (int k = 0; k < 4; k++) {
        wphi(w[k / 2], k & 1, m0 * ek[k], c.fe);
        wwin(w[k / 2], k & 1, K() - m1 * ek[k], el.data(), fc);
        wwin(w[k < 3 ? (k + 1) / 2 : 2], (k + 1) & 1, m1 * ek[k], el.data(), fn);
    }
    return m0 * c.t[8] + m1 * c.t[9];
}
// row weights: 0 eq(tau) 1 a^4j 2 a^-4j 3,4 pending claim of input I 5,6 shifted 7+i page rows of V of column oS+i
struct LT {
    int col, g;
    CW w;
};
struct Co {
    K la, lf[4], l4, l5, l7, mu, ka[2], ek[4], nv[2], c0, cT;
    vector<LT> T;
};
static K llw(Tr &t, const Pub &p, const Pub *const *ch, Co &o) {
    K cl;
    int op = p.op;
    o.la = t.k();
    o.l4 = t.k();
    o.l5 = t.k();
    o.l7 = t.k();
    o.mu = t.k();
    o.ka[0] = t.k();
    o.ka[1] = t.k();
    K nu[4], n6 = t.k(), n5 = t.k(), l3 = t.k(), nv[2] = {t.k(), t.k()};
    o.nv[0] = nv[0];
    o.nv[1] = nv[1];
    for (auto &x : nu) x = t.k();
    auto ek = eqt(o.ka, 2);
    for (int k = 0; k < 4; k++) o.ek[k] = ek[k];
    if (op == 4 || OFFM & oMONO) l3 = K();
    if (op == 4 || OFFM & oONE)
        for (auto &x : nu) x = K();
    if (op == 4 || OFFM & oRANK) n6 = K();
    if (op == 4 || OFFM & oROUTE) o.l7 = K();
    if ((op && op != 3) || OFFM & oORD) o.l5 = K();
    if (op || OFFM & oSEL) o.l4 = K();
    if (op || !p.st) n5 = K();
    if (op == 3) o.mu = K();
    o.lf[3] = l3;
    for (int f = 2; f >= 0; f--) o.lf[f] = o.lf[f + 1] * o.la;
    for (int I = 0; I < 2; I++) {
        const Pub &c = *ch[I];
        CW w[3];
        K m[9];
        for (auto &x : m) x = t.k();
        if (OFFM & oERASE && !c.op) m[0] = m[1] = K();
        cl = cl + wpend(c, m[0], m[1], w);
        o.T.push_back({oS + 2 * I, 3 + I, w[0]});
        o.T.push_back({oS + 2 * I + 1, 3 + I, w[1]});
        if (!c.op) o.T.push_back({oS + 2 * I, 5 + I, w[2]});
        for (auto &x : m) x = t.k();
        if (c.op < 4) {
            int pg = oP + I * gn + g1n;
            CW h;
            wend(c, m, h);
            o.T.push_back({pg, 7, h});
            for (int i = 0; i < 8; i++) cl = cl + m[i] * c.t[i];
            if (c.op) {
                CW x;
                wphi(x, 0, m[8] * (K(1) - c.rt[12]), c.fe);
                wphi(x, 1, m[8] * c.rt[12], c.fe);
                o.T.push_back({pg, 8 + I, x});
                cl = cl + m[8] * c.t[8];
            }
        }
    }
    K ia = kinv(p.a);
    for (int I = 0; I < 2; I++) {
        int g = op == 0 ? 1 + I : op == 4 ? 1 : (op == 1 && I == 1) || (op == 2 && I == 0) ? 2 : 0;
        if (!g) continue;
        CW w[2];
        K x = nv[I];
        for (int k = 0; k < 4; k++, x = x * (g == 1 ? p.a : ia)) wphi(w[k / 2], k & 1, x, p.fe);
        o.T.push_back({oS + 2 * I, g, w[0]});
        o.T.push_back({oS + 2 * I + 1, g, w[1]});
        cl = cl + nv[I] * p.vn[op == 0 || op == 4 ? I : 1];
    }
    o.c0 = o.cT = K();
    if (op == 4) return cl;
    CW h, r, gp;
    K b = p.a * p.a, ga = b * b, x;
    int u = 0;
    for (int f = 0; f < 3; f++) {
        x = o.lf[f];
        for (int i = 0; i < (f < 2 ? 16 : 32); i++, x = x * b, u++) {
            h[u] = nu[f] - x;
            r[u] = n6 * (K(1) - ga) * K(i << 4 * f);
        }
        b = kpow(b, 16);
    }
    b = p.a * p.a;
    x = K(1);
    for (int i = 0; i < 16; i++, x = x * b) {
        K s = nu[3] - l3 * x;
        if (op == 3)
            for (int k = 0; k < 4; k++)
                if (i >> k & 1) s = s - o.l5 * ek[k];
        h[128 + i] = s;
        r[128 + i] = K() - n6 * ga * K(__builtin_popcount(i));
        if (!op) {
            K kp = K(i < 15) - p.fe;
            if (!(OFFM & oPAD)) kp = kp + (i ? p.fe * p.fe : K(1)) * K(131072);
            s = K() - o.l4 * x - o.l5 * kp + (i == 15 ? n5 : K());
            for (int k = 0; k < 4; k++) h[64 + 16 * k + i] = ek[k] * s;
        }
    }
    o.c0 = nu[0] + nu[1] + nu[2] + nu[3];
    if (!op) o.c0 = o.c0 + o.l5 * K(21845);
    o.T.push_back({oH, 0, h});
    o.T.push_back({oH, 1, r});
    cl = cl - n6 * kpow(ga, NJ) * K(p.tot);
    if (op == 0 || op == 3) {
        for (int k = 0; k < 4; k++)
            for (int i = 0; i < (op ? 5 : 8); i++) gp[8 * k + i] = K() - o.l5 * ek[k] * K((op ? 2 : 1) << 2 * i);
        o.T.push_back({GC, 0, gp});
    }
    if (op == 3)
        for (int c = 0; c < 2; c++) {
            CW w;
            for (int hh = 0; hh < 2; hh++)
                for (int i = 0; i < 80; i++)
                    if (p.key[i / 64] >> i % 64 & 1) w[cel(hh, i)] = o.l5 * ek[2 * c + hh];
            o.T.push_back({oS + c, 0, w});
        }
    o.cT = o.l7 * (p.vn[0] + o.mu * p.vn[1]);
    return cl + o.c0 + o.cT;
}
static K pwm(K g, const K *r) {
    K s(1);
    for (int b = 0; b < LN; b++, g = g * g) s = s * (K(1) - r[b] + r[b] * g);
    return s;
}
static void roww(const Pub &p, const Pub *const *ch, const K *tj, const K *e, K *R) {
    K a4 = kpow(p.a, 4);
    R[0] = K(1);
    for (int b = 0; b < LN; b++) R[0] = R[0] * eq1(tj[b], p.rj[b]);
    R[1] = pwm(a4, p.rj);
    R[2] = pwm(kinv(a4), p.rj);
    for (int I = 0; I < 2; I++) {
        const Pub &c = *ch[I];
        if (c.op) {
            R[3 + I] = pwm(kpow(c.a, 4), p.rj);
            continue;
        }
        K q(1), s;
        for (int b = LN - 1; b >= 0; b--) {
            K x = c.rj[b], y = p.rj[b];
            s = s * x * (K(1) - y) + q * (K(1) - x) * y;
            q = q * eq1(x, y);
        }
        R[3 + I] = q;
        R[5 + I] = s;
    }
    vector<K> g(4 * N2);
    K w(1);
    for (int a = 0; a < 4; a++, w = mult(w)) setd(g, a * N2, w, B2, N2);
    K y[5];
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < 4 * N2; j++) y[i] = y[i] + g[j] * e[(oS + i) * 4 * N2 + j];
    R[7] = y[4];
    for (int I = 0; I < 2; I++) {
        int b = 2 * (ch[I]->op == 2);
        R[8 + I] = y[b] + ch[I]->rt[13] * (y[b + 1] - y[b]);
    }
}
static K endN(const Pub &p, const Co &o, const K *R) {
    const K *t = p.t;
    K kk_ = eq1(o.ka[0], p.rt[12]) * eq1(o.ka[1], p.rt[13]), e0(1), s;
    for (int b = 8; b < 12; b++) e0 = e0 * (K(1) - p.rt[b]);
    for (int f = 0; f < 4; f++) s = s + o.lf[f] * t[f] * t[f];
    return R[0] * s * finv(1 << 14) +
           (o.l7 * t[0] * t[1] * t[2] * (t[4] + o.mu * R[2] * t[5]) * t[8] + R[0] * kk_ * o.l4 * t[6] * t[6]) *
               finv(1 << 12) +
           (p.op ? K() : R[0] * kk_ * o.l5 * (e0 + t[7]) * t[9] * finv(1 << 8));
}
static void hdig(const Pub &c, u64 *h) {
    Tr t;
    t.ab(c.Dc.data(), 8 * c.Dc.size());
    vector<u64> x(c.c.begin(), c.c.end());
    t.ab(x.data(), 8 * x.size());
    for (int i = 0; i < 4; i++) h[i] = t.w();
}
static void start(Tr &t, Pub &p, const Pub *const *ch) {
    u64 pp[] = {Q, KA, LN, FQ, KB, B1, N1, B2, N2, 0x7473696c, p.op, p.tot, p.sz, p.ty, p.st, p.key[0], p.key[1]};
    t.ab(pp, sizeof pp);
    for (int I = 0; I < AR; I++) {
        t.ab((const Sc *)ch[I], sizeof(Sc));
        t.ab(&ch[I]->vo, 32);
        t.ab(ch[I]->hd, 32);
    }
    t.ab(p.Dc.data(), 8 * g1n * E_);
    p.xi = t.k();
    p.eta = t.k();
    for (auto &a : p.al) a = t.k();
    for (auto &a : p.a2) a = t.k();
    p.a = t.k();
    p.fe = t.k();
}
static void abv(Tr &t, Pub &p, const Pub *const *ch) {
    t.ab(&p.rhs, 32);
    t.ab(p.vn, 64);
    p.vo = p.op == 4 ? p.vn[0] + kpow(p.a, ch[0]->sz) * p.vn[1] : p.op ? p.vn[0] : K();
}
static bool typed(const Pub &p, const Pub *const *c) {
    u64 a = c[0]->sz, b = c[1]->sz;
    if (p.tot > NN || p.sz > NN) return 0;
    switch (p.op) {
    case 0: return p.ty == 1 && p.sz == a + b;
    case 1: return p.ty == 1 && c[0]->ty == 1 && p.sz + b == a;
    case 2: return p.ty == 1 && c[1]->ty == 1 && p.sz + a == b;
    case 3: return p.ty == c[0]->ty && p.sz == p.tot;
    case 4: return p.ty == 0 && p.sz == a + b;
    }
    return 0;
}
static void chal(Tr t, Pub &p) {
    t.ab(&p.nonce, 8);
    p.c.assign(kk * D, 0);
    p.ys = G();
    for (int i = 0; i < kk; i++) {
        G b, s;
        if (i >= oP && i < kL) {
            u64 sg = t.w(), x = 0;
            int n = 0, m = 0;
            while (n < WT) {
                if (!m) {
                    x = t.w();
                    m = 8;
                }
                int u = x & 255;
                x >>= 8;
                m--;
                if (u < D && !p.c[i * D + u]) {
                    p.c[i * D + u] = 1 - 2 * (int)(sg >> n & 1);
                    b.a[u / 64] |= 1ULL << u % 64;
                    n++;
                }
            }
        } else {
            b = t.g();
            s = t.g();
            b.a[2] &= 4095;
            for (int u = 0; u < 140; u++)
                p.c[i * D + u] = (b.a[u / 64] >> u % 64 & 1) * (1 - 2 * (int)(s.a[u / 64] >> u % 64 & 1));
        }
        p.ys = p.ys + b * p.y[i];
    }
    for (auto &x : p.h) x = t.w();
}
static K pev(const K *c, int n, K r) {
    K s;
    for (int i = n - 1; i >= 0; i--) s = s * r + c[i];
    return s;
}
static G gones() {
    G o;
    o.a[0] = o.a[1] = ~0ULL;
    o.a[2] = (1ULL << 34) - 1;
    return o;
}
static int jo(int r) { return r < 3 ? r : LN + 2 - r; }
static int DBG;
static bool fail(int n) {
    if (DBG) printf("[f%d]", n);
    return 0;
}
// Received words are read both modulo q and by their low bits, so they must be below q.
static bool reduced(const void *v, size_t n) {
    const u64 *w = (const u64 *)v;
    u64 bad = 0;
    for (size_t i = 0; i < n; i++) bad |= w[i] >= Q;
    return !bad || OFFM & oRED;
}
static bool shaped(const Pub &p) {
    if (p.msg.size() != 7 * (LN + 14) || p.gm.size() != 3 * LN || p.y.size() != (size_t)kk ||
        p.Dc.size() != (size_t)gn * E_)
        return 0;
    u64 hi = p.app.a[2];
    for (auto &g : p.gm) hi |= g.a[2];
    for (auto &g : p.y) hi |= g.a[2];
    return !(hi >> 34) && reduced(&p.v, 4 * 16) && reduced(p.msg.data(), 4 * p.msg.size()) &&
           reduced(p.Dc.data(), p.Dc.size());
}
static K gres;
static bool verify(Pub &p, const Pub *const *ch) {
    if (!shaped(p)) return fail(19);
    for (int I = 0; I < 2; I++) {
        u64 h[4];
        hdig(*ch[I], h);
        if (memcmp(h, ch[I]->hd, 32)) return fail(1);
    }
    if (!typed(p, ch)) return fail(2);
    Tr t;
    start(t, p, ch);
    auto xp = pows(p.xi);
    K dv;
    for (int I = 0; I < AR; I++)
        for (int g = 0; g < gn; g++)
            for (int r = 0; r < KA; r++)
                dv = dv + cw(p, oP + I * gn + g, r) * evp(&ch[I]->Dc[(g * KA + r) * D], xp.data());
    if (!(dv == p.dv)) return fail(3);
    abv(t, p, ch);
    vector<Term> T;
    Co co;
    K cl = terms(t, p, ch, T), tj[LN], tt[14], pref = t.k();
    if (OFFM & oRNG) pref = K();
    for (auto &x : tj) x = t.k();
    for (auto &x : tt) x = t.k();
    cl = cl + llw(t, p, ch, co);
    G sg[LN], gc, mu[AR + 1], wb[KB];
    for (auto &x : sg) x = t.g();
    for (auto &x : wb) x = t.g();
    t.ab(&p.app, 24);
    for (auto &x : mu) x = t.g();
    for (int I = 0; I < AR; I++) gc = gc + mu[I] * (ch[I]->ys + gones());
    gc = gc + mu[AR] * p.app;
    for (int r = 0; r < LN + 14; r++) {
        K *m = &p.msg[r * 7];
        int n = r < LN ? 7 : 6;
        if (!(m[0] + pev(m, n, K(1)) == cl)) return fail(400 + r);
        t.ab(m, 32 * n);
        if (r < LN) {
            G *g = &p.gm[r * 3];
            if (!(g[1] + g[2] == gc)) return fail(5);
            t.ab(g, 72);
            G x = t.g();
            p.rho[LN - 1 - r] = x;
            gc = g[0] + x * (g[1] + x * g[2]);
        }
        K x = t.k();
        cl = pev(m, n, x);
        if (r < LN) {
            p.rj[jo(r)] = x;
            pref = pref * eq1(tj[jo(r)], x);
        } else {
            int b = 13 - (r - LN);
            p.rt[b] = x;
            pref = pref * eq1(tt[b], x);
        }
    }
    auto e = eqt(p.rj, LN), ec = eqt(p.rt + 8, 6), ef = eqt(p.rt, 8);
    K lam;
    for (auto &x : T) {
        K a, b;
        for (int c = 0; c < 256; c++) a = a + ef[c] * x.cf[c];
        for (int i = 0; i < x.n; i++) {
            K s;
            for (int j = 0; j < NJ; j++) s = s + e[j] * x.lam[(size_t)i * NJ + j];
            b = b + s * ec[x.c0 + i];
        }
        lam = lam + a * b;
    }
    K R[12];
    roww(p, ch, tj, e.data(), R);
    for (auto &x : co.T) {
        K s;
        for (int u = 0; u < D; u++) s = s + ef[u] * x.w[u];
        lam = lam + s * R[x.g] * ec[x.col];
    }
    gres = cl - (pref * Rng(p.v) + lam * p.v2 + endN(p, co, R));
    if (!(gres == K())) return fail(6);
    G f;
    for (int I = 0; I <= AR; I++) {
        G w = mu[I], y;
        for (int b = 0; b < LN; b++) w = w * (g1() + p.rho[b] + (I < AR ? ch[I]->rho[b] : sg[b]));
        if (I < AR)
            y = p.y[5 * I];
        else
            for (int i = 0; i < KB; i++) y = y + wb[i] * p.y[kL + i];
        f = f + w * y;
    }
    if (!(f == gc)) return fail(7);
    t.ab(&p.v, 64);
    t.ab(p.t, 320);
    t.ab(p.y.data(), 24 * kk);
    t.ab(&p.Dc[g1n * E_], 8 * g2n * E_);
    chal(t, p);
    return 1;
}
static void cmul(const Obj &o, u64 *rem, u64 *quo) {
    alignas(64) static __m512i w[2][324], x[2][D];
    memset(w, 0, sizeof w);
    int n = KA + 4;
    for (int i = 0; i < kk; i++) {
        for (int c = 0; c < D; c++)
            for (int r = 0; r < n; r++)
                x[r / 8][c][r % 8] = r < KA ? o.C[(i * KA + r) * D + c] : o.Vv[i * D + c].a[r - KA];
        for (int h = 0; h < 2; h++)
            for (int u = 0; u < D; u++) {
                int s = o.p.c[i * D + u];
                if (s > 0)
                    for (int c = 0; c < D; c++) w[h][u + c] += x[h][c];
                if (s < 0)
                    for (int c = 0; c < D; c++) w[h][u + c] -= x[h][c];
            }
    }
    for (int h = 0; h < 2; h++)
        for (int c = 323; c >= 162; c--) {
            w[h][c - 81] -= w[h][c];
            w[h][c - 162] -= w[h][c];
        }
    for (int r = 0; r < n; r++)
        for (int c = 0; c < D; c++) {
            rem[r * D + c] = md(w[r / 8][c][r % 8]);
            quo[r * D + c] = md(w[r / 8][c + 162][r % 8]);
        }
}
static bool digits(const int16_t *z, i8 *const *o) {
    int bad = 0;
    for (int t = 0; t < 5; t++) {
        i8 *p = o[t];
        for (size_t i = 0; i < CS; i++) p[i] = t < 4 ? ((z[i] + 512) >> 2 * t & 3) - 1 : ((z[i] + 512) >> 8) - 1;
    }
    for (size_t i = 0; i < CS; i++) bad |= (z[i] + 512) >> 10;
    return !bad;
}
static int rows1() { return (kk + 2) * KA * N1; }
static int rows2() { return kk * 4 * N2; }
static void packG(Obj &o, int w) {
    if (w == 0)
        for (int i = 0; i < (kk + 2) * KA; i++) packB<B1, N1>(o.Gc.data(), i * N1, &o.C[i * D], 1);
    else
        for (int i = 0; i < kk; i++)
            for (int a = 0; a < 4; a++) packB<B2, N2>(&o.Gc[g1n], (i * 4 + a) * N2, &o.Vv[i * D].a[a], 4);
}
static void mkD(Obj &o, int w, u64 *out) {
    packG(o, w);
    if (w == 0)
        commitN(o.Gc.data(), g1n, out, rows1());
    else
        commitN(&o.Gc[g1n], g2n, out + g1n * E_, rows2());
}
static Obj mk() {
    Obj o;
    for (int i = 0; i < gn; i++) o.Gc.push_back(al<i8>(CS));
    o.C.resize((kk + 2) * E_);
    o.Vv.resize(kk * D);
    o.z = al<int16_t>(CS);
    o.p.Dc.resize(gn * E_);
    o.p.y.resize(kk);
    return o;
}
static double tdig, tcom, thd;
static void cells(const Set &s, i8 *const *col, int nr) {
    alignas(64) i8 tb[16][176];
    memset(tb, 0, sizeof tb);
    size_t n = s.x.size();
    for (int c = 0; c < 2; c++)
        for (int j = 0; j < nr; j += 16) {
            for (int l = 0; l < 16; l++)
                for (int h = 0; h < 2; h++) {
                    size_t t = 4 * (j + l) + 2 * c + h;
                    i8 *o = tb[l];
                    if (t >= n || !s.f[t]) {
                        memset(o + 64 * h, 0, 64);
                        memset(o + 128 + 16 * h, 0, 16);
                        o[160 + h] = 0;
                        continue;
                    }
                    __m256i w = _mm256_shufflehi_epi16(
                        _mm256_shufflelo_epi16(_mm256_loadu_si256((__m256i *)s.x[t].data()), 27), 27);
                    __m512i d = _mm512_cvtepu16_epi32(w);
                    _mm512_storeu_si512(o + 64 * h, _mm512_sub_epi8(_mm512_multishift_epi64_epi8(
                                                                        _mm512_set1_epi64(0x2926232009060300), d) &
                                                                        _mm512_set1_epi8(7),
                                                                    _mm512_set1_epi8(4)));
                    _mm_storeu_si128((__m128i *)(o + 128 + 16 * h),
                                     _mm_sub_epi8(_mm512_cvtepi32_epi8(_mm512_srli_epi32(d, 12)), _mm_set1_epi8(8)));
                    o[160 + h] = 1;
                }
            for (int u = 0; u < 176; u += 16) {
                __m128i a[16], b[16];
                for (int i = 0; i < 16; i++) a[i] = _mm_load_si128((__m128i *)(tb[i] + u));
                for (int p = 0; p < 4; p++) {
                    for (int i = 0; i < 8; i++) {
                        b[2 * i] = _mm_unpacklo_epi8(a[i], a[i + 8]);
                        b[2 * i + 1] = _mm_unpackhi_epi8(a[i], a[i + 8]);
                    }
                    memcpy(a, b, 256);
                }
                for (int i = 0; i < 16 && u + i < D; i++) _mm_store_si128((__m128i *)(col[c] + (u + i) * NS + j), a[i]);
            }
        }
}
static void mkset(Set &s) {
    if (!s.col[0]) {
        s.col[0] = al<i8>(CS);
        s.col[1] = al<i8>(CS);
    } else {
        memset(s.col[0], 0, CS);
        memset(s.col[1], 0, CS);
    }
    s.f.resize(s.x.size(), 1);
    s.C.resize(2 * E_);
    s.nr = max(64, (int)(s.x.size() + 255) / 256 * 64);
    double t0 = now();
    cells(s, s.col, s.nr);
    double t1 = now();
    commitT<2>(s.col, s.C.data(), s.nr);
    tdig = t1 - t0;
    tcom = now() - t1;
}
// T (natural order, rows j0..j1, multiples of 32) (+)= sum of weighted cells
static void ctr(const i8 *s, const K *cf, W *T, int j0, int j1, bool add, int h = -1) {
    alignas(64) static double c[D * 4];
    const i8 *q[D];
    int n = 0;
    for (int i = 0; i < (h < 0 ? D : 81); i++) {
        int u = h < 0 ? i : cel(h, i);
        if (cf[u] == K()) continue;
        for (int a = 0; a < 4; a++) c[n * 4 + a] = cen(cf[u].a[a]);
        q[n++] = s + u * NS;
    }
    for (int j = j0; j < j1; j += 32) {
        V a[16];
        for (int i = 0; i < 16; i++) a[i] = add ? T[j / 8 + i / 4].a[i % 4] : S(0);
        for (int i = 0; i < n; i++) {
            V x[4];
            for (int u = 0; u < 4; u++)
                x[u] = _mm512_cvtepi32_pd(_mm256_cvtepi8_epi32(_mm_loadl_epi64((__m128i *)(q[i] + j + 8 * u))));
            for (int l = 0; l < 4; l++) {
                V w = S(c[i * 4 + l]);
                for (int u = 0; u < 4; u++) a[u * 4 + l] = FMA(w, x[u], a[u * 4 + l]);
            }
        }
        for (int u = 0; u < 4; u++)
            for (int l = 0; l < 4; l++) T[j / 8 + u].a[l] = red(a[u * 4 + l]);
    }
}
// true pending value of a handle's columns under weights (m0,m1)
static K pendval(const Pub &p, i8 *const *col, K m0, K m1) {
    static W *T = al<W>(N8), *U = al<W>(N8);
    CW w[3];
    wpend(p, m0, m1, w);
    ctr(col[0], w[0].data(), T, 0, NJ, 0);
    ctr(col[1], w[1].data(), T, 0, NJ, 1);
    K s;
    if (p.op) {
        K g = kpow(p.a, 4);
        for (int j = NJ - 1; j >= 0; j--) s = s * g + get(T, j);
        return s;
    }
    ctr(col[0], w[2].data(), U, 0, NJ, 0);
    auto e = eqt(p.rj, LN);
    for (int j = 0; j < NJ; j++) s = s + e[j] * (get(T, j) + (j + 1 < NJ ? get(U, j + 1) : K()));
    return s;
}
static bool decide(const Obj &o) {
    static Obj s = mk();
    static vector<i8 *> c;
    if (c.empty())
        for (int i = 0; i < 5; i++) c.push_back(al<i8>(CS));
    if (!digits(o.z, c.data())) return fail(8);
    if (!reduced(o.C.data(), o.C.size()) || !reduced(o.Vv.data(), 4 * o.Vv.size())) return fail(20);
    s.C = o.C;
    s.Vv = o.Vv;
    vector<u64> C(5 * E_), Dd(gn * E_), rem((KA + 4) * D), q(rem);
    mkD(s, 0, Dd.data());
    mkD(s, 1, Dd.data());
    if (Dd != o.p.Dc) return fail(9);
    commit(c.data(), 5, C.data());
    cmul(o, rem.data(), q.data());
    for (int i = 0; i < E_; i++) {
        i64 x = -171 * (i64)A1[i];
        for (int t = 0; t < 5; t++) x += C[t * E_ + i] << 2 * t;
        if (md(x) != rem[i]) return fail(10);
    }
    auto e = eqt(o.p.rj, LN);
    static W *ew = al<W>(NJ / 8);
    for (int j = 0; j < NJ; j++) put(ew, j, e[j]);
    K v[5][D];
    for (int t = 0; t < 5; t++) evalV(c[t], ew, v[t]);
    for (int u = 0; u < D; u++) {
        K x(-171);
        for (int t = 0; t < 5; t++) x = x + v[t][u] * K(1 << 2 * t);
        for (int a = 0; a < 4; a++)
            if (x.a[a] != rem[(KA + a) * D + u]) return fail(11);
    }
    vector<G> pr(NJ);
    parity(c[0], pr.data());
    if (!(dotg(pr.data(), eqg(o.p.rho, LN).data()) + gones() == o.p.ys)) return fail(12);
    auto ec = eqt(o.p.rt + 8, 6), ef = eqt(o.p.rt, 8), xp = pows(o.p.xi);
    K x, x2, a, b;
    for (int i = 0; i < kL; i++) {
        K t;
        for (int u = 0; u < D; u++) t = t + ef[u] * o.Vv[i * D + u];
        t = t * ec[i];
        x2 = x2 + t;
        if (i < kQ) x = x + t;
    }
    for (int i = 0; i < kL; i++)
        if (cls(i))
            for (int r = 0; r < KA; r++) {
                K t = cw(o.p, i, r) * evp(&o.C[(i * KA + r) * D], xp.data());
                if (cls(i) == 1)
                    a = a + t;
                else
                    b = b + t;
            }
    if (!(x == o.p.v && x2 == o.p.v2 && a == o.p.rhs && b == o.p.dv)) return fail(13);
    const Pub &p = o.p;
    if (p.op < 4) {
        for (int i = 0; i < 8; i++) {
            K m[8];
            m[i] = K(1);
            CW w;
            wend(p, m, w);
            K s;
            for (int u = 0; u < D; u++) s = s + w[u] * o.Vv[oH * D + u];
            if (!(s == p.t[i])) return fail(14);
        }
        if (p.op) {
            auto e = eqt(p.rt + 12, 2);
            K s;
            for (int u = 0; u < 2; u++) {
                CW w;
                wphi(w, 0, e[2 * u], p.fe);
                wphi(w, 1, e[2 * u + 1], p.fe);
                for (int i = 0; i < D; i++) s = s + w[i] * o.Vv[(oS + 2 * (p.op == 2) + u) * D + i];
            }
            if (!(s == p.t[8])) return fail(15);
        }
    }
    double t0 = now();
    static Set h;
    h.x = o.hs->x;
    h.f.clear();
    if (h.x.size() != p.sz || (p.ty && !is_sorted(h.x.begin(), h.x.end()))) return fail(16);
    mkset(h);
    if (memcmp(h.C.data(), &o.C[kk * E_], 16 * E_)) return fail(17);
    K m0, m1;
    for (int a = 0; a < 4; a++) m0.a[a] = rnd() % Q, m1.a[a] = rnd() % Q;
    CW w[3];
    if (!(pendval(p, h.col, m0, m1) == wpend(p, m0, m1, w))) return fail(18);
    thd = now() - t0;
    return 1;
}
