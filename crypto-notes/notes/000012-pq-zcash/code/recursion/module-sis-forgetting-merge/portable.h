// The kernels on columns, straight from their definitions. Included by arith.h.

// One lane, by recursion on the factors 2 and 3.
static void dft_(u64 *x, int n, int st, u64 *o, int dir) {
    if (n == 1) {
        o[0] = x[0];
        return;
    }
    int p = n % 2 ? 3 : 2, h = n / p;
    for (int j = 0; j < p; j++) dft_(x + j * st, h, st * p, o + j * h, dir);
    u64 t[3];
    int u = M / n;
    for (int k = 0; k < h; k++) {
        for (int j = 0; j < p; j++) t[j] = o[j * h + k];
        for (int b = 0; b < p; b++) {
            U s = t[0];
            for (int j = 1; j < p; j++) {
                int e = (i64)u * j * (k + b * h) % M;
                s += (U)t[j] * om[dir > 0 ? e : (M - e) % M];
            }
            o[b * h + k] = red(s);
        }
    }
}

// The transform over the subgroup of order n, on nl lanes (a multiple of 8) stored as x[i nl + a].
// dir = 1 takes coefficients to values, and dir = -1 takes them back.
static void ntt(u64 *x, int n, int nl, int dir) {
    FV a(n), o(n);
    u64 ni = inv(n);
    for (int l = 0; l < nl; l++) {
        for (int i = 0; i < n; i++) a[i] = x[(size_t)i * nl + l];
        dft_(a.data(), n, 1, o.data(), dir);
        for (int i = 0; i < n; i++) x[(size_t)i * nl + l] = dir > 0 ? o[i] : mu(o[i], ni);
    }
}

// Stores A, given as A[row][i][l] modulo q.
static FV Akey;
static void setkey(const u64 *A) { Akey.assign(A, A + (size_t)KA * M * D); }

// A list of columns. Cell l of row i is w[i D + l], of size below 2^13.
struct Hat {
    std::vector<const i16 *> w;
};
static void hats(const std::vector<const i16 *> &w, Hat &h) { h.w = w; }

// The commitments t[j][row][l] = (A W_j)[row][l], for the first rows of A.
static void names(const Hat &h, u64 *t, int rows = KA) {
    for (size_t j = 0; j < h.w.size(); j++)
        for (int r = 0; r < rows; r++) {
            __int128 s[2 * D] = {0};
            for (int i = 0; i < M; i++) {
                const i16 *w = h.w[j] + i * D;
                const u64 *a = &Akey[((size_t)r * M + i) * D];
                i64 lo[2 * D] = {0}, hi[2 * D] = {0};
                for (int k = 0; k < D; k++)
                    if (w[k])
                        for (int l = 0; l < D; l++) {
                            lo[k + l] += (i64)w[k] * (i64)(a[l] & 0xffffff);
                            hi[k + l] += (i64)w[k] * (i64)(a[l] >> 24);
                        }
                for (int l = 0; l < 2 * D; l++) s[l] += lo[l] + ((__int128)hi[l] << 24);
            }
            for (int l = 0; l < D; l++) {
                __int128 e = (s[l] - s[l + D]) % (__int128)q;
                t[(j * KA + r) * D + l] = e < 0 ? e + q : e;
            }
        }
}

// The sum of p1[i % 16] p2[i % 81] W_i over the integers, not reduced: 384 coefficients.
static void pinfull(const i16 *w, const i16 *p1, const i16 *p2, i64 *o) {
    static i64 u[16][256];
    memset(u, 0, sizeof u);
    for (int i = 0; i < M; i++)
        for (int k = 0; k < D; k++) {
            i64 c = p2[i % 81 * D + k];
            if (c)
                for (int l = 0; l < D; l++) u[i % 16][k + l] += c * w[i * D + l];
        }
    memset(o, 0, 384 * 8);
    for (int a = 0; a < 16; a++)
        for (int k = 0; k < D; k++)
            for (int l = 0; l < 256; l++)
                if (k + l < 384) o[k + l] += p1[a * D + k] * u[a][l];
}

// v[j] = psi W_j in R, for psi given by p1 and p2.
static void pins(const Hat &h, const i16 *p1, const i16 *p2, i64 *v) {
    i64 o[384];
    for (size_t j = 0; j < h.w.size(); j++) {
        pinfull(h.w[j], p1, p2, o);
        for (int l = 0; l < D; l++) v[j * D + l] = o[l] - o[l + D] + o[l + 2 * D];
    }
}

// g[k] = sum over i, l of W[i][l] W[i][l + k].
static void acorr(const i16 *w, i64 *g) {
    memset(g, 0, D * 8);
    for (int i = 0; i < M; i++)
        for (int k = 0; k < D; k++) {
            i64 s = 0;
            for (int l = 0; l + k < D; l++) s += (i64)w[i * D + l] * w[i * D + l + k];
            g[k] += s;
        }
}

// The sum of B_i W_i over the rows i0 <= i < i1, not reduced: 256 coefficients.
static void tabfull(const i16 *B, const i16 *w, int i0, int i1, i64 *o) {
    memset(o, 0, 256 * 8);
    for (int i = i0; i < i1; i++)
        for (int k = 0; k < D; k++)
            if (w[i * D + k])
                for (int l = 0; l < D; l++) o[k + l] += (i64)w[i * D + k] * B[i * D + l];
}

// o[i] = sum over l of W[i][l] ty[l].
static void contract(const i16 *w, const K *ty, K *o) {
    for (int i = 0; i < M; i++) {
        __int128 s[3] = {0, 0, 0};
        for (int l = 0; l < D; l++)
            for (int c = 0; c < 3; c++) s[c] += (__int128)w[i * D + l] * (i64)ty[l].a[c];
        for (int c = 0; c < 3; c++) {
            s[c] %= (__int128)q;
            o[i].a[c] = s[c] < 0 ? s[c] + q : s[c];
        }
    }
}

// o[l] = sum over i of W[i][l] L[i].
static void yeval(const i16 *w, const K *L, K *o) {
    static __int128 s[D][3];
    memset(s, 0, sizeof s);
    for (int i = 0; i < M; i++)
        for (int l = 0; l < D; l++)
            for (int c = 0; c < 3; c++) s[l][c] += (__int128)w[i * D + l] * (i64)L[i].a[c];
    for (int l = 0; l < D; l++)
        for (int c = 0; c < 3; c++) {
            __int128 e = s[l][c] % (__int128)q;
            o[l].a[c] = e < 0 ? e + q : e;
        }
}

// The values of all lanes on the coset GS H.
static void lde(const i16 *w, u64 *o) {
    for (int i = 0; i < M * D; i++) o[i] = fq(w[i]);
    ntt(o, M, D, -1);
    u64 g = 1;
    for (int i = 0; i < M; i++, g = mu(g, GS))
        for (int l = 0; l < D; l++) o[i * D + l] = mu(o[i * D + l], g);
    ntt(o, M, D, 1);
}

// o[i] += sum over l of wt[l] (w^2 - w)(GS OM^i), where w is lane l.
static void bitq(const i16 *w, const K *wt, K *o) {
    FV e(M * D);
    lde(w, e.data());
    for (int i = 0; i < M; i++)
        for (int l = 0; l < D; l++) {
            u64 x = e[i * D + l];
            o[i] += wt[l].s(mu(x, sb(x, 1)));
        }
}

// z = sum of c_j W_j in R.
static void fold(const std::vector<const i16 *> &w, const Ch *c, int *z) {
    memset(z, 0, 4 * M * D);
    for (size_t j = 0; j < w.size(); j++)
        for (int i = 0; i < M; i++)
            for (int e = 0; e < WT; e++) {
                int p = c[j].pos[e], s = c[j].sg[e];
                const i16 *x = w[j] + i * D;
                int *o = z + i * D;
                for (int l = 0; l + p < D; l++) o[l + p] += s * x[l];
                for (int l = D - p; l < D; l++) o[l + p - D] -= s * x[l];
            }
}

// Balanced base-64 digits of the centered x[i nl + a], a < na, into row r0 + rs i from cell l0 +
// 8a. The lower seven lie in [-32, 31].
static void digits(const u64 *x, int n, int nl, int na, i16 *w, int r0, int rs, int l0) {
    for (int i = 0; i < n; i++)
        for (int a = 0; a < na; a++) {
            i64 v = ce(x[(size_t)i * nl + a]);
            i16 *o = w + (r0 + rs * i) * D + l0 + 8 * a;
            for (int k = 0; k < 7; k++) {
                int d = ((v + 32) & 63) - 32;
                o[k] = d;
                v = (v - d) >> 6;
            }
            o[7] = v;
        }
}

// A polynomial of degree below M, as values on H (fm = 0) or as coefficients (fm = 1), and a
// product of two or three of them (c.p is null for two).
struct Pol {
    const K *p;
    int fm;
};
struct Term {
    Pol a, b, c;
};

// The values of a factor on the cosets of H by 1, GS and GS^2.
static void ev3(const Pol &a, FV &o) {
    FV x(M * 8, 0);
    for (int i = 0; i < M; i++)
        for (int c = 0; c < 3; c++) x[i * 8 + c] = a.p[i].a[c];
    if (a.fm != 1) ntt(x.data(), M, 8, -1);
    o.resize(3 * M * 8);
    for (int s = 0; s < 3; s++) {
        u64 g = 1, h = pw(GS, s);
        for (int i = 0; i < M; i++, g = mu(g, h))
            for (int c = 0; c < 8; c++) o[(s * M + i) * 8 + c] = mu(x[i * 8 + c], g);
        ntt(&o[s * M * 8], M, 8, 1);
    }
}

// The 3M coefficients of the sum of the products.
static void polysum(const std::vector<Term> &T, K *f) {
    KV v(3 * M);
    FV a, b, c;
    for (auto &t : T) {
        ev3(t.a, a);
        ev3(t.b, b);
        if (t.c.p) ev3(t.c, c);
        for (int i = 0; i < 3 * M; i++) {
            K x = K(a[i * 8], a[i * 8 + 1], a[i * 8 + 2]) * K(b[i * 8], b[i * 8 + 1], b[i * 8 + 2]);
            if (t.c.p) x *= K(c[i * 8], c[i * 8 + 1], c[i * 8 + 2]);
            v[i] += x;
        }
    }
    KV r[3];
    for (int s = 0; s < 3; s++) {
        FV x(M * 8, 0);
        for (int i = 0; i < M; i++)
            for (int c = 0; c < 3; c++) x[i * 8 + c] = v[s * M + i].a[c];
        ntt(x.data(), M, 8, -1);
        u64 g = 1, h = inv(pw(GS, s));
        r[s].resize(M);
        for (int i = 0; i < M; i++, g = mu(g, h)) r[s][i] = K(x[i * 8], x[i * 8 + 1], x[i * 8 + 2]).s(g);
    }
    u64 n0 = 1, n1 = pw(GS, M), n2 = mu(n1, n1), i1 = inv(sb(n1, n0)), i2 = inv(sb(n2, n1)), i3 = inv(sb(n2, n0));
    for (int i = 0; i < M; i++) {
        K d1 = (r[1][i] - r[0][i]).s(i1), d2 = ((r[2][i] - r[1][i]).s(i2) - d1).s(i3);
        f[2 * M + i] = d2;
        f[M + i] = d1 - d2.s(ad(n0, n1));
        f[i] = r[0][i] - d1.s(n0) + d2.s(mu(n0, n1));
    }
}
