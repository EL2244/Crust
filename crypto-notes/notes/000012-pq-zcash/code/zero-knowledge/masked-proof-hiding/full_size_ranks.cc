// g++ -O2 -mpclmul -msse4 -o full_size_ranks full_size_ranks.cc ; ./full_size_ranks
// Rank conditions and explicit shifts at the full shapes of leaf and top, K = GF(2^128).
#include <immintrin.h>
#include <cstdio>
#include <cstring>
#include <vector>
#include <random>
using namespace std;
typedef unsigned __int128 K;
typedef vector<K> T;
typedef unsigned long u64;
mt19937_64 rg(7);
K mul(K a, K b) {
    __m128i x, y;
    memcpy(&x, &a, 16);
    memcpy(&y, &b, 16);
    auto c = [](__m128i v) {
        K r;
        memcpy(&r, &v, 16);
        return r;
    };
    K l = c(_mm_clmulepi64_si128(x, y, 0)), h = c(_mm_clmulepi64_si128(x, y, 17)),
      m = c(_mm_clmulepi64_si128(x, y, 1)) ^ c(_mm_clmulepi64_si128(x, y, 16));
    l ^= m << 64;
    h ^= m >> 64;
    K t = h ^ h >> 127 ^ h >> 126 ^ h >> 121;
    return l ^ t ^ t << 1 ^ t << 2 ^ t << 7;
}
K fr(K a, int j) {
    while (j--) a = mul(a, a);
    return a;
}
K inv(K a) {
    K r = 1;
    for (int i = 1; i < 128; i++) a = mul(a, a), r = mul(r, a);
    return r;
}
K rk() { return (K)rg() << 64 | rg(); }
struct Sol {
    K b[128] = {};
    vector<vector<char>> c = vector<vector<char>>(128);
    int r = 0, n;
    Sol(const T &v) {
        n = v.size();
        for (int i = 0; i < n; i++) {
            K x = v[i];
            vector<char> s(n);
            s[i] = 1;
            for (int j = 127; j >= 0 && x; j--)
                if (x >> j & 1) {
                    if (!b[j]) {
                        b[j] = x;
                        c[j] = s;
                        r++;
                        break;
                    }
                    x ^= b[j];
                    for (int k = 0; k < n; k++) s[k] ^= c[j][k];
                }
        }
    }
    vector<char> operator()(K x) {
        vector<char> s(n);
        for (int j = 127; j >= 0; j--)
            if (x >> j & 1 && b[j]) {
                x ^= b[j];
                for (int k = 0; k < n; k++) s[k] ^= c[j][k];
            }
        return s;
    }
};
K CB[32];
K om(u64 a) {
    K r = 0;
    for (int i = 0; a; i++, a >>= 1)
        if (a & 1) r ^= CB[i];
    return r;
}
T eq(const K *r, int n) {
    T o{1};
    for (int i = 0; i < n; i++) {
        int m = o.size();
        o.resize(2 * m);
        for (int j = 0; j < m; j++) o[m + j] = mul(o[j], r[i]), o[j] ^= o[m + j];
    }
    return o;
}
T lag(int m, K x, int pub) {
    T o(m);
    for (int d = 0; d < m; d++) {
        K n = 1, e = 1;
        for (int c = 0; c < m; c++)
            if (c != d) n = mul(n, x ^ om(c)), e = mul(e, om(d ^ c));
        if (pub && m % 2 == 0 && d >= m - 2) e = mul(e, om(d - m + 4));
        o[d] = mul(n, inv(e));
    }
    return o;
}
T ten(const T &a, const T &b) {
    T o;
    for (K x : a)
        for (K y : b) o.push_back(mul(x, y));
    return o;
}
K dot(const T &a, const T &b) {
    K s = 0;
    for (size_t i = 0; i < a.size(); i++) s ^= mul(a[i], b[i]);
    return s;
}
T nov(u64 x, int n) {
    T o{1};
    for (int j = 0; (int)o.size() < n; j++) {
        int m = o.size();
        K s = om(x >> j);
        o.resize(2 * m);
        for (int i = 0; i < m; i++) o[m + i] = mul(o[i], s);
    }
    o.resize(n);
    return o;
}
int rankK(vector<T> a) {
    int r = 0, n = a.size(), m = a[0].size();
    for (int i = 0; i < n; i++) {
        int c = 0;
        while (c < m && !a[i][c]) c++;
        if (c == m) continue;
        r++;
        K v = inv(a[i][c]);
        for (int j = i + 1; j < n; j++)
            if (a[j][c]) {
                K y = mul(v, a[j][c]);
                for (int u = c; u < m; u++) a[j][u] ^= mul(y, a[i][u]);
            }
    }
    return r;
}
typedef vector<vector<unsigned short>> Tab;
int leaf(int a, int k, int t) {
    int w = 16 * a + 20, RG = 16 * a, RP = RG + 4, RM = RP + 8, NP = 468, RD[4] = {5, 4, 4, 4};
    K r[12], c8[8], sg[16];
    for (K &x : r) x = rk();
    for (K &x : c8) x = rk();
    T R{1}, C{1};
    for (int j = 0; j < 16; j++) sg[j] = mul(c8[j & 3], c8[4 + j / 4]);
    for (int i = 0; i < 4; i++) {
        K x = rk(), y = rk();
        T L = lag(RD[i], x, 0), P = lag(RD[i], y, 1);
        R = ten(R, L);
        C = ten(C, lag(RD[i], y, 0));
        for (int j = 0; j < 16; j++) {
            sg[j] = mul(sg[j], dot(L, P));
            for (K &z : L) z = mul(z, z);
        }
    }
    K u = rk(), b = rk();
    T Lu = lag(2, u, 0), P = lag(2, u, 1), e0 = eq(r, 1), e = eq(r, 12), eh = eq(r + 1, 11), al(k), la(k), ga(RP);
    for (int j = 0; j < 16; j++) {
        sg[j] = mul(sg[j], dot(e0, P));
        for (K &z : e0) z = mul(z, z);
        for (int c = 32; c < k; c++) al[c] ^= mul(sg[j], eh[c - 32]), eh[c - 32] = mul(eh[c - 32], eh[c - 32]);
    }
    K et = rk();
    la[31] = mul(et, mul(et, et)) ^ et ^ 1;
    for (int i = 1; i < NP; i++) la[32 + i] = rk();
    for (int i = 0; i < RP; i++) ga[i] = i < RG ? mul(Lu[i / (8 * a)], C[i % (8 * a)]) : mul(Lu[0], C[i - 8 * a]);
    T q1, q2, q3;
    for (int i = 0; i < 256; i++)
        q1.push_back(mul(R[8 * a + i / 64], e[2 * (i % 64)])), q2.push_back(mul(ga[i / 16], CB[i % 16]));
    for (int i = 0; i < 128; i++) q3.push_back(mul((K)1 << i / 16, CB[i % 16]));
    Sol s1(q1), s2(q2), s3(q3), sF(T(CB, CB + 16));
    if (s1.r < 128 || s2.r < 128 || !al[32]) return -1;
    vector<T> X;
    for (int s = 0; s < t; s++) X.push_back(nov(s << 11 | rg() % 2048, k));
    auto view = [&](Tab &f) {
        vector<T> v(8);
        T G(k), p(k), m(k);
        v[0].resize(16);
        for (int i = 0; i < w; i++)
            for (int c = 0; c < k; c++) {
                unsigned s = f[i][c];
                if (!s) continue;
                K z = om(s);
                if (i < RP) {
                    G[c] ^= mul(ga[i], z);
                    if (c >= 32) {
                        K y = i < RG ? mul(R[i % (8 * a)], e[2 * (c - 32) + i / (8 * a)])
                                     : mul(R[i - 8 * a], e[2 * (c - 32)]);
                        for (int j = 0; j < 16; j++)
                            if (s >> j & 1) v[0][j] ^= y;
                        v[7].push_back((K)i << 64 | c << 16 | s);
                    }
                } else
                    (i < RM ? p : m)[c] ^= mul(z, (K)1 << (i - RP) % 8);
            }
        v[1].push_back(p[31]);
        for (int i = 1; i < NP; i++) v[1].push_back(p[32 + i]);
        v[2] = {dot(la, G)};
        v[3] = {dot(al, p) ^ dot(la, m)};
        v[4] = {dot(al, m)};
        for (int c = 0; c < k; c++)
            if (c != 31) v[5].push_back(G[c] ^ mul(b, p[c] ^ mul(b, m[c])));
        for (int i = 0; i < RM; i++)
            for (int s = 0; s < t; s++) {
                K z = 0;
                for (int c = 0; c < k; c++)
                    if (f[i][c]) z ^= mul(X[s][c], om(f[i][c]));
                v[6].push_back(z);
            }
        return v;
    };
    auto cell = [&](Tab &f, int row, int c, K x) {
        auto s = s3(x);
        for (int i = 0; i < 128; i++) f[row + i / 16][c] ^= s[i] << i % 16;
    };
    K ib = inv(b), ib2 = mul(ib, ib);
    int bad = 0;
    for (int B = 0; B < 7; B++) {
        Tab d(w, vector<unsigned short>(k));
        T g; // the view is F2-linear in the table: a shift must give 0 on earlier blocks and g on block B
        if (B == 0)
            for (int j = 0; j < 16; j++) {
                g.push_back(rk());
                auto s = s1(g[j]);
                for (int i = 0; i < 256; i++) d[RG + i / 64][32 + i % 64] ^= s[i] << j;
            }
        if (B == 1)
            for (int i = 0; i < NP; i++) g.push_back(rk()), cell(d, RP, i ? 32 + i : 31, g[i]);
        if (B == 2) {
            g = {rk()};
            auto s = s2(mul(g[0], inv(la[31])));
            for (int i = 0; i < 256; i++) d[i / 16][31] ^= s[i] << i % 16;
        }
        if (B == 3) g = {rk()}, cell(d, RP, 32, mul(g[0], inv(al[32])));
        if (B == 4) g = {rk()}, cell(d, RM, 32, mul(g[0], inv(al[32])));
        if (B == 5) {
            T mu(k);
            K d32;
            for (int c = 0; c < k; c++)
                if (c != 31) {
                    g.push_back(rk());
                    if (c != 32)
                        mu[c] = mul(g.back(), ib2);
                    else
                        d32 = g.back();
                }
            mu[32] = mul(dot(al, mu), inv(al[32]));
            K de = mul(d32, ib) ^ mul(b, mu[32]);
            mu[31] = mul(mul(al[32], de) ^ dot(la, mu), inv(la[31]));
            cell(d, RP, 32, de);
            for (int c = 0; c < k; c++) cell(d, RM, c, mu[c]);
        }
        if (B == 6) {
            vector<T> M(t, T(2 * t));
            for (int s = 0; s < t; s++) {
                for (int c = 0; c < t; c++) M[s][c] = X[s][c];
                M[s][t + s] = 1;
            }
            for (int c = 0; c < t; c++) {
                int p = c;
                while (!M[p][c]) p++;
                swap(M[p], M[c]);
                K v = inv(M[c][c]);
                for (K &z : M[c]) z = mul(z, v);
                for (int i = 0; i < t; i++)
                    if (i != c) {
                        K y = M[i][c];
                        for (int j = 0; j < 2 * t; j++) M[i][j] ^= mul(y, M[c][j]);
                    }
            }
            T dy(t);
            for (int i = 0; i < RM; i++) {
                T h(t);
                for (K &z : h) g.push_back(z = om(rg() & 65535));
                for (int c = 0; c < t; c++) {
                    K z = 0;
                    for (int s = 0; s < t; s++) z ^= mul(M[c][t + s], h[s]);
                    auto q = sF(z);
                    for (int j = 0; j < 16; j++) d[i][c] ^= q[j] << j;
                    dy[c] ^= mul(z, i < RP ? ga[i] : mul(b, (K)1 << (i - RP)));
                }
            }
            for (int c = 0; c < t; c++) cell(d, RM, c, mul(dy[c], ib2));
        }
        auto v = view(d);
        bad |= v[B] != g;
        for (int j = 0; j < B; j++)
            for (K z : v[j]) bad |= z != 0;
        if (B) bad |= !v[7].empty();
        for (int i = 0; i < RG; i++)
            for (int c = 32; c < k; c++) bad |= d[i][c];
    }
    return bad;
}
int top(int t, int dp, int ctl, int *o) {
    K a[7], b[6], z[7], sg[32], kp = rk(), TF[32];
    auto sub = [&] {
        K x = rk();
        return x ^ fr(x, 64);
    };
    for (K &x : a) x = ctl == 2 ? sub() : rk();
    for (K &x : b) x = ctl == 2 ? sub() : rk();
    for (K &x : z) x = ctl == 3 ? sub() : rk();
    for (K &x : sg) x = rk();
    for (int i = 0; i < 32; i++) TF[i] = mul(mul(CB[i & 7], i & 8 ? CB[8] : 1), i & 16 ? CB[16] : 1);
    T ea = eq(a, 7), eb = eq(b, 6), ez = eq(z, 7), A(64);
    for (int c = 0; c < 64; c++)
        for (int r = 0; r < 128; r++) {
            K x = mul(kp, mul(ea[r], eb[c])), s = 0;
            for (int j = 0; j < 32; j++) s ^= mul(sg[j], x), x = mul(x, x);
            A[c] ^= mul(ez[r], s);
        }
    K B[256][2] = {};
    o[0] = 0;
    for (int i = 0; i < 8192; i++) {
        K x[2] = {mul(kp, mul(ea[i % 128], eb[i / 128])), mul(A[i / 128], ez[i % 128])};
        for (int j = 0; j < 256; j++)
            if (x[j / 128] >> j % 128 & 1) {
                if (!(B[j][0] | B[j][1])) {
                    B[j][0] = x[0];
                    B[j][1] = x[1];
                    o[0]++;
                    break;
                }
                x[0] ^= B[j][0];
                x[1] ^= B[j][1];
            }
    }
    T q;
    for (int i = 0; i < 512; i++) q.push_back(mul(ez[i / 32], TF[i % 32]));
    o[1] = Sol(q).r;
    vector<T> M;
    vector<u64> xs;
    for (int g = 10; g >= 0; g--)
        if (t >> g & 1)
            for (u64 j = 0; j < 1u << g; j++) {
                u64 x = rg() % (1ul << dp - g) | j << dp - g;
                int n = 1;
                for (u64 y : xs) n &= x != y;
                if (n) xs.push_back(x), M.push_back(nov(x, 1024));
            }
    for (int p = 0; p < 14; p++) {
        K e[10];
        for (K &x : e) x = ctl == 4 && p == 5 ? sub() : rk();
        e[8] = om(p);
        e[9] = om(p >> 1);
        for (int j = 0; j < 4; j++) {
            M.push_back(eq(e, 10));
            for (K &x : e) x = fr(x, 32);
        }
    }
    o[2] = rankK(M);
    o[3] = M.size();
    return o[0] == 256 && o[1] == 128 && o[2] == o[3];
}
int main() {
    CB[0] = 1;
    T h;
    for (int i = 0; i < 128; i++) h.push_back(fr((K)1 << i, 1) ^ (K)1 << i);
    Sol s(h);
    for (int i = 1; i < 32; i++) {
        auto c = s(CB[i - 1]);
        for (int j = 0; j < 128; j++) CB[i] |= (K)c[j] << j;
        if ((mul(CB[i], CB[i]) ^ CB[i]) != CB[i - 1]) return 1;
    }
    int sh[3][3] = {{39, 1296, 25}, {36, 1392, 25}, {39, 1296, 32}};
    for (auto q : sh) {
        int ok = 0;
        for (int i = 0; i < 15; i++) ok += !leaf(q[0], q[1], q[2]);
        printf("leaf a %d k %d t %d: ranks full and all 7 shift classes exact in %d of 15%s\n", q[0], q[1], q[2], ok,
               q[2] > 31 ? " (control)" : "");
    }
    int tp[7][2] = {{42, 20}, {41, 21}, {41, 22}, {50, 22}, {49, 23}, {63, 23}, {63, 24}}, o[4];
    for (int g = 0; g < 7; g++) {
        int ok = 0;
        for (int i = 0; i < 20; i++) ok += top(tp[g][0], tp[g][1], 0, o);
        printf("top g %d t %d n 2^%d: T2 T3 T4 pass %d of 20 (ranks %d %d %d/%d)\n", g, tp[g][0], tp[g][1], ok, o[0],
               o[1], o[2], o[3]);
    }
    for (int c = 2; c < 5; c++) {
        int r = top(63, 24, c, o);
        printf("control T%d (coins in the subfield): pass %d (ranks %d %d %d/%d)\n", c, r, o[0], o[1], o[2], o[3]);
    }
}
