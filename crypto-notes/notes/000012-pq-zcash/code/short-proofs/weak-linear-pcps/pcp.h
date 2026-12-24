// The LWE instance of Section 4: square program, three levels of keys, slots, and opening in public.
#pragma once
#include "prims.h"

constexpr int J = 10; // multiples 8^j for each check
struct Params {
    const char *name;
    int lg, K, d, V, N; // 2^lg gates, checks, degree, verifiers, slots
    int a, n1, eta1, c1, b2, l2, n2, eta2, c2, l3, n3, eta3, c3, u;
    u64 beta, betaE2; // floor(p beta / q), and beta_E^2
    int gates() const { return 1 << lg; }
    int W() const { return J * K; }
    int ell() const { return 2 * gates() + 3 * d; } // wires, blinding terms, quotient
    int rows1() const { return ell() + n1 + 9; }    // with padding
    int digits() const { return (31 + a - c1 + b2 - 1) / b2; }
    int digit_bits(int i) const { return std::min(b2, 31 + a - c1 - i * b2); }
    int rows2() const { return n1 * digits(); }
    int rows3() const { return n2 * (l2 - c2); }
    u128 q1() const { return (u128)P << a; }
};
#include "params.h"

inline u64 mask(int bits) { return ~0ull >> (64 - bits); }
const __float128 RHO0 = 5.75Q * M_SQRT2q; // rho_0 / p
const i128 Q = (i128)P << 64;             // the modulus q of the game
inline i128 modq(i128 x) {
    x %= Q;
    return x < 0 ? x + Q : x;
}

// ---- The square program ----
// Gate i says (v[i+1] + 2 v[i] + i + 1)^2 = v[i+2]. The last value is the statement, and the others are the wires.
inline Vec<u32> run_circuit(const Params &s, u32 v0, u32 v1) {
    Vec<u32> v{v0, v1};
    for (int i = 0; i < s.gates(); i++) {
        u32 x = add(add(v[i + 1], mul(2, v[i])), i + 1);
        v.push_back(mul(x, x));
    }
    return v;
}

// The proof vector: wires, then blinding terms delta, then the quotient ((A + delta Z)^2 - C) / Z.
inline Vec<u32> proof_vector(const Params &s, const Vec<u32> &v, Rng &g) {
    int n = s.gates(), d = s.d;
    u32 w = root_of_unity(n), shift = 3;
    Vec<u32> A(n), C(n), delta(d), h(n + 2 * d - 1);
    for (int i = 0; i < n; i++) A[i] = add(add(v[i + 1], mul(2, v[i])), i + 1), C[i] = v[i + 2];
    for (auto &x : delta) x = g.below(P);
    intt(A, w), intt(C, w);
    Vec<u32> e = A;
    u32 t = 1, zi = inv(sub(power(shift, n), 1));
    for (int i = 0; i < n; i++, t = mul(t, shift)) e[i] = mul(e[i], t), C[i] = mul(C[i], t);
    ntt(e, w), ntt(C, w);
    for (int i = 0; i < n; i++) e[i] = mul(sub(mul(e[i], e[i]), C[i]), zi);
    intt(e, w);
    u32 si = inv(shift);
    t = 1;
    for (int i = 0; i < n; i++, t = mul(t, si)) h[i] = mul(e[i], t);
    for (int j = 0; j < d; j++) {
        for (int i = 0; i < n; i++) h[i + j] = add(h[i + j], mul(2, mul(A[i], delta[j])));
        for (int i = 0; i < d; i++) {
            u32 x = mul(delta[i], delta[j]);
            h[n + i + j] = add(h[n + i + j], x), h[i + j] = sub(h[i + j], x);
        }
    }
    Vec<u32> pi(v.begin(), v.begin() + n + 1);
    pi.insert(pi.end(), delta.begin(), delta.end());
    pi.insert(pi.end(), h.begin(), h.end());
    return pi;
}

// Everything that follows from the challenge: tau, the two queries and the dither.
struct Query {
    const Params &s;
    const Field &F;
    Digest coin;
    Ext tau{}, Z, a_public{};
    Vec<Ext> L, Zpow; // Lagrange polynomials at tau, and tau^m Z(tau)
    Query(const Params &s, const Field &F, const Digest &coin) : s(s), F(F), coin(coin) {
        Rng g(Hash("tau").add(coin).out());
        do
            for (int i = 0; i < s.d; i++) tau[i] = g.below(P);
        while (F.in_subfield(tau));
        int n = s.gates();
        Z = F.minus(F.pow(tau, n), F.of(1));
        Vec<u32> w(n, 1);
        u32 w1 = root_of_unity(n);
        for (int i = 1; i < n; i++) w[i] = mul(w[i - 1], w1);
        L.resize(n);
        Ext run = F.of(1);
        for (int i = 0; i < n; i++) L[i] = run, run = F.times(run, F.minus(tau, F.of(w[i])));
        run = F.times(F.inverse(run), F.scale(Z, inv(n)));
        for (int i = n - 1; i >= 0; i--) {
            L[i] = F.scale(F.times(L[i], run), w[i]);
            run = F.times(run, F.minus(tau, F.of(w[i])));
            a_public = F.plus(a_public, F.scale(L[i], i + 1));
        }
        Zpow.assign(n + 2 * s.d - 1, Z);
        for (size_t i = 1; i < Zpow.size(); i++) Zpow[i] = F.times(Zpow[i - 1], tau);
    }
    Vec<u32> apply(const u32 *t) const { // Q(tau) t, for t of length 2d
        int n = s.gates(), d = s.d;
        Vec<u32> out(s.ell());
        for (int i = 0; i < n; i++) {
            u32 x = F.dot(L[i], t);
            out[i] = add(out[i], mul(2, x)), out[i + 1] = add(out[i + 1], x);
            if (i + 2 <= n) out[i + 2] = add(out[i + 2], F.dot(L[i], t + d));
        }
        for (int m = 0; m < d; m++) out[n + 1 + m] = F.dot(Zpow[m], t);
        for (size_t m = 0; m < Zpow.size(); m++) out[n + 1 + d + m] = F.dot(Zpow[m], t + d);
        return out;
    }
    Ext first(const Vec<u32> &pi) const {
        int n = s.gates();
        Ext y{};
        for (int i = 0; i < n; i++) y = F.plus(y, F.scale(L[i], add(pi[i + 1], mul(2, pi[i]))));
        for (int m = 0; m < s.d; m++) y = F.plus(y, F.scale(Zpow[m], pi[n + 1 + m]));
        return y;
    }
    Ext second(const Vec<u32> &pi) const {
        int n = s.gates();
        Ext y{};
        for (int i = 0; i + 2 <= n; i++) y = F.plus(y, F.scale(L[i], pi[i + 2]));
        for (size_t m = 0; m < Zpow.size(); m++) y = F.plus(y, F.scale(Zpow[m], pi[n + 1 + s.d + m]));
        return y;
    }
    Ext required(const Ext &y1, u32 statement) const { // the second answer that Dec accepts
        Ext x = F.plus(y1, a_public);
        return F.minus(F.times(x, x), F.scale(L.back(), statement));
    }
    Vec<u64> dither(int slot) const {
        Rng g(Hash("dither").add(coin).add(slot).out());
        Vec<u64> D(s.W());
        for (auto &x : D) x = g.get<u64>();
        return D;
    }
};

// ---- The public matrices, expanded a row at a time ----
struct Matrices {
    const Params &s;
    Aes aes;
    Vec<u32> tmp;
    Matrices(const Params &s, const Digest &seed) : s(s), aes(seed), tmp(s.n1 + 128) {}
    // Row r of A_1, by residues: lo modulo 2^a (stored modulo 2^64) and hi modulo p. Both need 64 spare entries.
    void row1(int r, u64 *lo, u64 *hi) {
        aes.fill(lo, 8 * s.n1, r, 1);
        int got = 0;
        for (u32 block = 0; got < s.n1;) {
            int want = (s.n1 - got + 63) / 64 * 64;
            aes.fill(tmp.data(), 4 * want, r, 2, block);
            block += want / 4;
            for (int i = 0; i < want && got < s.n1; i += 8) {
                __m512i x = _mm512_cvtepu32_epi64(_mm256_loadu_si256((__m256i *)&tmp[i]));
                x = _mm512_and_si512(x, _mm512_set1_epi64(0x7fffffff));
                __mmask8 keep = _mm512_cmplt_epu64_mask(x, _mm512_set1_epi64(P));
                _mm512_storeu_si512(hi + got, _mm512_maskz_compress_epi64(keep, x));
                got += __builtin_popcount(keep);
            }
        }
    }
    void row(int level, int r, u32 *out) { aes.fill(out, 4 * (level == 2 ? s.n2 : s.n3), r, level + 1); }

    // out[r][c] += sum_i A[r][i] S[i][c] modulo 2^32, for level 2 or 3. S has a multiple of 32 columns.
    void multiply(int level, int rows, const Vec<u32> &S, int cols, Vec<u32> &out) {
        typedef u32 v16 __attribute__((vector_size(64), aligned(4)));
        int n = level == 2 ? s.n2 : s.n3, stride = n + 64, padded = S.size() / n;
        Vec<u32> A(8 * stride);
        for (int r0 = 0; r0 < rows; r0 += 8) {
            for (int r = 0; r < 8; r++) row(level, r0 + r, &A[r * stride]);
            for (int c0 = 0; c0 < padded; c0 += 32) {
                v16 acc[8][2] = {};
                for (int i = 0; i < n; i++) {
                    v16 x = *(const v16 *)&S[(size_t)i * padded + c0],
                        y = *(const v16 *)&S[(size_t)i * padded + c0 + 16];
                    for (int r = 0; r < 8; r++) acc[r][0] += x * A[r * stride + i], acc[r][1] += y * A[r * stride + i];
                }
                for (int r = 0; r < 8 && r0 + r < rows; r++)
                    for (int c = c0; c < std::min(cols, c0 + 32); c++)
                        out[(size_t)(r0 + r) * cols + c] += acc[r][(c - c0) / 16][c % 16];
            }
        }
    }
    Vec<u32> digest(int level, const Vec<u16> &w) { // A^T w modulo 2^32
        int n = level == 2 ? s.n2 : s.n3;
        Vec<u32> d(n), A(n + 64);
        for (size_t r = 0; r < w.size(); r++) {
            row(level, r, A.data());
            for (int i = 0; i < n; i++) d[i] += A[i] * w[r];
        }
        return d;
    }
};

// The residue modulo q_1 = p 2^a with the given residues modulo 2^a and p
inline u128 crt(const Params &s, u64 lo, u32 hi) {
    lo &= mask(s.a);
    return lo + ((u128)mul(sub(hi, lo % P), inv(power(2, s.a))) << s.a);
}

// ---- The verifiers' secrets. They add, and so do keys. ----
// At level 3 a vector of length n3 is n3 / N polynomials modulo X^N + 1.
struct Secret {
    Vec<i64> s1, s2, s3; // [K][n1], [W][n2], [W][n3]
    Vec<u32> t;          // [K][2d]
    Vec<i32> e1;         // [K][rows1]
    Vec<u32> f2, f3;     // noise plus payload at levels 2 and 3: [rows2][W], [rows3][W][N]
    Vec<i128> offset;    // [W][N]: the part of the noise that the verifier knows, in units of 1/q

    Secret(const Params &s, const Digest &key) {
        int K = s.K, W = s.W(), N = s.N, D = s.digits(), bits3 = s.l2 - s.c2;
        Rng g(key);
        auto draw = [&](auto &v, size_t n, int eta) {
            v.resize(n);
            for (auto &x : v) x = g.binomial(eta);
        };
        draw(s1, K * s.n1, s.eta1), draw(s2, W * s.n2, s.eta2), draw(s3, W * s.n3, s.eta3),
            draw(e1, K * s.rows1(), s.eta1);
        t.resize(K * 2 * s.d);
        Rng gt(Hash("t").add(key).out()); // an oracle query of its own
        for (auto &x : t) x = gt.below(P);
        offset.assign(W * N, 0);
        i128 u1 = Q / s.q1(), u2 = Q >> s.l2, u3 = Q >> s.l3;

        // Level 2. The payload (q_2 / q_1) 8^j J^T s_k is rounded up or down at random, without bias.
        f2.resize((size_t)s.rows2() * W);
        u128 step = (u128)P << (s.a - s.l2);
        for (int c = 0; c < W; c++)
            for (int i = 0; i < D; i++) {
                struct {
                    u32 floor;
                    u128 rest;
                } tab[17];
                for (int x = -s.eta1; x <= s.eta1; x++) {
                    i128 v = ((i128)x << (3 * (c % J) + s.c1)) % (i128)s.q1();
                    for (int k = 0; k < i; k++) v = (v << s.b2) % (i128)s.q1();
                    u128 w = v < 0 ? v + s.q1() : v;
                    tab[x + s.eta1] = {(u32)(w / step), w % step};
                }
                i128 sum = 0; // of noise and rounding errors, in units of 1 / q_1
                for (int col = 0; col < s.n1; col++) {
                    auto &e = tab[s1[c / J * s.n1 + col] + s.eta1];
                    int noise = g.binomial(s.eta2) + (g.get<u64>() * step < e.rest << 64);
                    f2[(size_t)(col * D + i) * W + c] = e.floor + noise;
                    sum += noise * (i128)step - (i128)e.rest;
                }
                for (int slot = 0; slot < N; slot++) offset[c * N + slot] -= sum * u1 / 2 * (i128)mask(s.digit_bits(i));
            }

        // Level 3. The payload (q_3 / q_2) J^T s'_kj is integral, and sits in the constant coefficient.
        f3.resize((size_t)s.rows3() * W * N);
        Vec<i64> sum(W * N), sum_s(W * N);
        for (int r = 0; r < s.rows3(); r++)
            for (int c = 0; c < W; c++) {
                u32 *f = &f3[((size_t)r * W + c) * N];
                for (int x = 0; x < N; x++) {
                    int e = g.binomial(s.eta3);
                    f[x] = e, sum[c * N + x] += e;
                }
                f[0] += (u32)s2[c * s.n2 + r / bits3] << (s.l3 - s.l2 + s.c2 + r % bits3);
            }

        // The means of the digits and of the dropped bits
        for (int c = 0; c < W; c++) {
            i64 a1 = 0, a2 = 0;
            for (int i = 0; i < s.n1; i++) a1 += s1[c / J * s.n1 + i];
            for (int i = 0; i < s.n2; i++) a2 += s2[c * s.n2 + i];
            for (int i = 0; i < s.n3; i++) sum_s[c * N + i % N] += s3[c * s.n3 + i];
            for (int slot = 0; slot < N; slot++) {
                i128 e = 0, m = 0; // coefficient slot of a product with 1 + X + ... + X^(N-1)
                for (int x = 0; x < N; x++) {
                    int sign = x <= slot ? 1 : -1;
                    e += sign * sum[c * N + x], m += sign * sum_s[c * N + x];
                }
                i128 &o = offset[c * N + slot];
                o = modq(o + modq((a1 * (i128)mask(s.c1) * (u1 / 2)) << 3 * (c % J)) -
                         a2 * (i128)mask(s.c2) * (u2 / 2) + (e + m * (i128)mask(s.c3)) * (u3 / 2));
            }
        }
    }
    void add_in(const Secret &o) {
        auto sum = [](auto &a, const auto &b) {
            for (size_t i = 0; i < a.size(); i++) a[i] += b[i];
        };
        sum(s1, o.s1), sum(s2, o.s2), sum(s3, o.s3), sum(e1, o.e1), sum(f2, o.f2), sum(f3, o.f3), sum(offset, o.offset);
        for (size_t i = 0; i < t.size(); i++) t[i] = add(t[i], o.t[i]);
    }
    bool noise_ok(const Params &s) const { // every row of E^T E has absolute sum at most beta_E^2
        for (int k = 0; k < s.K; k++) {
            u64 row = 0;
            for (int l = 0; l < s.K; l++) {
                i64 x = 0;
                for (int r = 0; r < s.rows1(); r++) x += (i64)e1[k * s.rows1() + r] * e1[l * s.rows1() + r];
                row += std::llabs(x);
            }
            if (row > s.betaE2) return false;
        }
        return true;
    }
};

struct Key {
    Vec<u64> lo;     // B_1 modulo 2^a: [K][rows1]
    Vec<u32> hi;     // B_1 modulo p. The first ell entries of each row wait for the challenge.
    Vec<u32> b2, b3; // laid out as f2 and f3

    Key(const Params &s)
        : lo(s.K * s.rows1()), hi(lo.size()), b2((size_t)s.rows2() * s.W()), b3((size_t)s.rows3() * s.W() * s.N) {}
    // The mask u(v): all of the key but the term in Q(tau) t.
    Key(const Params &s, Matrices &A, const Secret &v) : Key(s) {
        int n = s.n1, R = s.rows1(), W = s.W(), N = s.N;
        Vec<u64> x(n + 64), y(n + 64);
        for (int r = 0; r < R; r++) {
            A.row1(r, x.data(), y.data());
            for (int k = 0; k < s.K; k++) {
                const i64 *sk = &v.s1[k * n];
                u64 a = v.e1[k * R + r], b = a;
                for (int i = 0; i < n; i++) a += x[i] * sk[i], b += y[i] * sk[i];
                lo[k * R + r] = a, hi[k * R + r] = modp((i64)b);
            }
        }
        auto pad = [](int c) { return (c + 31) / 32 * 32; };
        Vec<u32> S((size_t)s.n2 * pad(W));
        for (int c = 0; c < W; c++)
            for (int i = 0; i < s.n2; i++) S[i * pad(W) + c] = v.s2[c * s.n2 + i];
        A.multiply(2, s.rows2(), S, W, b2 = v.f2);
        S.assign((size_t)s.n3 * pad(W * N), 0);
        for (int c = 0; c < W; c++)
            for (int i = 0; i < s.n3; i++)
                for (int x = 0; x < N; x++) { // X^(i mod N) times a secret polynomial, at coefficient x
                    int from = x - i % N;
                    i64 e = v.s3[c * s.n3 + i / N * N + (from + N) % N];
                    S[(size_t)i * pad(W * N) + c * N + x] = from < 0 ? -e : e;
                }
        A.multiply(3, s.rows3(), S, W * N, b3 = v.f3);
    }
    void add_query(const Params &s, const Vec<u32> &t, const Query &q) {
        u32 delta = power(2, s.a);
        for (int k = 0; k < s.K; k++) {
            Vec<u32> x = q.apply(&t[k * 2 * s.d]);
            for (int r = 0; r < s.ell(); r++) hi[k * s.rows1() + r] = add(hi[k * s.rows1() + r], mul(delta, x[r]));
        }
    }
    void add_in(const Key &o) {
        auto sum = [](auto &a, const auto &b) {
            for (size_t i = 0; i < a.size(); i++) a[i] += b[i];
        };
        sum(lo, o.lo), sum(b2, o.b2), sum(b3, o.b3);
        for (size_t i = 0; i < hi.size(); i++) hi[i] = add(hi[i], o.hi[i]);
    }
    Bytes encode(const Params &s, bool late) const {
        BitWriter w;
        for (size_t i = 0; i < hi.size(); i++)
            if (((int)(i % s.rows1()) < s.ell()) == late) w.put(hi[i], 31);
        if (!late) {
            for (u64 x : lo) w.put(x & mask(s.a), s.a);
            for (u32 x : b2) w.put(x & mask(s.l2), s.l2);
            for (u32 x : b3) w.put(x & mask(s.l3), s.l3);
        }
        return w.done();
    }
    void decode(const Params &s, bool late, const Bytes &in) {
        BitReader r(in);
        for (size_t i = 0; i < hi.size(); i++)
            if (((int)(i % s.rows1()) < s.ell()) == late) hi[i] = r.get(31);
        if (!late) {
            for (u64 &x : lo) x = r.get(s.a);
            for (u32 &x : b2) x = r.get(s.l2);
            for (u32 &x : b3) x = r.get(s.l3);
        }
    }
};

// ---- The prover ----
struct Prover {
    const Params &s;
    Vec<u32> res;     // x modulo p: the proof vector, then uniform residues on the padding
    Vec<i64> x, own;  // x, and the prover's own noise e*
    Vec<u16> w, bits; // digits of d, and the kept bits of A_2^T w
    Vec<u64> lo, hi, a2;

    // Draws x and e* from g, and computes the digests of levels 1 and 2.
    Prover(const Params &s, Matrices &A, const Vec<u32> &pi, Rng &g) : s(s), res(pi) {
        static const Gauss gauss(RHO0);
        int n = s.n1;
        while ((int)res.size() < s.rows1()) res.push_back(g.below(P));
        for (u32 r : res) x.push_back(gauss.coset(g, r, P, RHO0));
        for (int k = 0; k < s.K; k++) own.push_back(gauss.wide(g, RHO0 * P * sqrtq(s.betaE2)));
        Vec<u64> a(n + 64), b(n + 64), d(n), d0(n), d1(n);
        for (int r = 0; r < s.rows1(); r++) {
            A.row1(r, a.data(), b.data());
            u64 xr = x[r], x0 = res[r] & 0xffff, x1 = res[r] >> 16;
            for (int i = 0; i < n; i++) d[i] += a[i] * xr, d0[i] += b[i] * x0, d1[i] += b[i] * x1;
            if (r % 65536 == 65535)
                for (int i = 0; i < n; i++) d0[i] %= P, d1[i] %= P;
        }
        for (int i = 0; i < n; i++) {
            u128 v = crt(s, d[i], add(d0[i] % P, mul(d1[i] % P, 65536))) >> s.c1;
            for (int j = 0; j < s.digits(); j++, v >>= s.b2) w.push_back(v & mask(s.b2));
        }
        for (u32 v : A.digest(2, w))
            for (int j = s.c2; j < s.l2; j++) bits.push_back(v >> j & 1);
    }
    void read_early(const Key &B) { // the inner products that do not wait for the challenge
        int R = s.rows1(), W = s.W();
        lo.assign(own.begin(), own.end()), hi.assign(s.K, 0), a2.assign(W, 0);
        for (int k = 0; k < s.K; k++) {
            u128 sum = modp(own[k]);
            for (int r = 0; r < R; r++) lo[k] += B.lo[k * R + r] * x[r];
            for (int r = s.ell(); r < R; r++) sum += (u64)B.hi[k * R + r] * res[r];
            hi[k] = sum % P;
        }
        for (size_t r = 0; r < w.size(); r++)
            for (int c = 0; c < W; c++) a2[c] += (u64)B.b2[r * W + c] * w[r];
    }
    // The last move: y and U, given this slot's inner products a3 at level 3.
    Bytes answer(const Key &B, const Query &q, int slot, const u32 *a3) const {
        BitWriter out;
        Ext y = q.first(res);
        for (int i = 0; i < s.d; i++) out.put(y[i], 31);
        Vec<u64> D = q.dither(slot);
        for (int k = 0; k < s.K; k++) {
            u128 sum = hi[k];
            for (int r = 0; r < s.ell(); r++) sum += (u64)B.hi[k * s.rows1() + r] * res[r];
            u128 v = crt(s, lo[k], sum % P);
            for (int c = k * J; c < k * J + J; c++, v = 8 * v % s.q1()) {
                u64 turn = (u64)((v << (64 - s.a)) / P) - (a2[c] << (64 - s.l2)) + ((u64)a3[c] << (64 - s.l3));
                out.put((turn + D[c]) >> (64 - s.u), s.u);
            }
        }
        return out.done();
    }
};

// ---- The packer, which is the prover itself when there is one slot ----
// Slot i puts its bits in the coefficient of X^i. The digests add, and the header is the top bits of the sum.
inline Bytes pack_header(const Params &s, Matrices &A, const Vec<Vec<u16>> &bits) {
    Vec<u32> d(s.n3);
    for (int slot = 0; slot < (int)bits.size(); slot++) {
        Vec<u32> e = A.digest(3, bits[slot]);
        for (int i = 0; i < s.n3; i++) {
            int to = i % s.N + slot;
            d[i - i % s.N + to % s.N] += to < s.N ? e[i] : -e[i];
        }
    }
    BitWriter out;
    for (u32 v : d) out.put((v & mask(s.l3)) >> s.c3, s.l3 - s.c3);
    return out.done();
}
inline Vec<u32> pack_products(const Params &s, const Key &B, const Vec<Vec<u16>> &bits) { // [N][W]
    int W = s.W(), N = s.N;
    Vec<u32> t(W * N), out(W * N);
    for (int slot = 0; slot < (int)bits.size(); slot++) {
        std::fill(t.begin(), t.end(), 0);
        for (int r = 0; r < s.rows3(); r++)
            if (bits[slot][r])
                for (int c = 0; c < W * N; c++) t[c] += B.b3[(size_t)r * W * N + c];
        for (int c = 0; c < W * N; c++) {
            int to = c % N + slot;
            out[to % N * W + c / N] += to < N ? t[c] : -t[c];
        }
    }
    return out;
}

// ---- The check. Returns |z|^2 in units of (q / p)^2, rounded up, or the largest value if the encoding is invalid.
// ----
inline u128 noise(const Params &s, const Secret &v, const Query &q, int slot, u32 statement, const Bytes &header,
                  const Bytes &ans) {
    int N = s.N, d = s.d;
    if (statement >= P || header.size() != (size_t)(s.n3 * (s.l3 - s.c3) + 7) / 8 ||
        ans.size() != (size_t)(31 * d + s.W() * s.u + 7) / 8)
        return ~(u128)0;
    BitReader h(header), r(ans);
    Vec<u32> top(s.n3); // the header, arranged so that coefficient slot of a product is an inner product
    for (int i = 0; i < s.n3; i++) {
        u32 x = h.get(s.l3 - s.c3) << s.c3;
        int from = slot - i % N;
        top[i - i % N + (from + N) % N] = from < 0 ? -x : x;
    }
    Ext y1{};
    for (int i = 0; i < d; i++)
        if ((y1[i] = r.get(31)) >= P) return ~(u128)0;
    Ext y2 = q.required(y1, statement);
    Vec<u64> D = q.dither(slot);
    u128 norm = 0;
    for (int k = 0; k < s.K; k++) {
        u32 ty = add(q.F.dot(y1, &v.t[k * 2 * d]), q.F.dot(y2, &v.t[k * 2 * d + d]));
        for (int c = k * J; c < k * J + J; c++, ty = mul(ty, 8)) {
            u32 dot = 0;
            for (int i = 0; i < s.n3; i++) dot += (u32)v.s3[c * s.n3 + i] * top[i];
            u64 turn = (r.get(s.u) << (64 - s.u)) + (1ull << (63 - s.u)) - D[c] - ((u64)dot << (64 - s.l3));
            i128 z = modq((i128)turn * P - v.offset[c * N + slot] - ((i128)ty << 64));
            u128 size = (std::min(z, Q - z) >> 64) + 1;
            norm += size * size;
        }
    }
    return h.finished() && r.finished() ? norm : ~(u128)0;
}
inline bool passes(const Params &s, u128 norm) { return norm <= (u128)s.beta * s.beta; }

// ---- Hashes of a period ----
inline Digest root(Vec<Digest> level) { // one leaf for each slot, so their number is a power of 2
    while (level.size() > 1) {
        Vec<Digest> up;
        for (size_t i = 0; i < level.size(); i += 2)
            up.push_back(Hash("node").add(level[i]).add(level.at(i + 1)).out());
        level = up;
    }
    return level[0];
}
inline Digest commitments(const Vec<Digest> &to_seeds, const Vec<Digest> &to_shares) {
    return Hash("R0").add(to_seeds).add(to_shares).out();
}
// A commitment hashes the verifier's number, so that nobody can open a copy of another's.
inline Vec<Digest> commit_all(const char *label, const Vec<Digest> &xs) {
    Vec<Digest> out;
    for (auto &x : xs) out.push_back(Hash(label).add(out.size()).add(x).out());
    return out;
}
inline Digest key_seed(const Params &s, u64 period, const Digest &R0, const Digest &seed) {
    return Hash("key").add(std::string(s.name)).add(period).add(R0).add(seed).out();
}
inline Digest challenge(const Digest &R0, const Vec<Digest> &shares) {
    return Hash("challenge").add(R0).add(shares).out();
}
inline Digest header_root(const Digest &R0, const Vec<Digest> &leaves) {
    return Hash("root 1").add(R0).add(root(leaves)).out();
}
inline Digest header_leaf(const Digest &salt, u32 statement, const Bytes &header) {
    return Hash("leaf 1").add(salt).add(statement).add(header).out();
}
inline Digest answer_leaf(const Digest &salt, u64 period, int slot, const Bytes &ans) {
    return Hash("leaf 2").add(salt).add(period).add(slot).add(ans).out();
}
