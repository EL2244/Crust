// The prover's assignment, and the coefficients co[i, p, chi] of its symbol rows.
#pragma once
#include "protocol.h"

// The bits of all rows. Block (cell, half) has 512 wires, one vector for each row; the tail wires are kept apart.
struct Bits {
    int nh, rs;
    Buf<Z> z;
    Buf<u64> tails;
    static constexpr int HEAD = 2; // two vectors in front hold the rest of the PRF's input
    explicit Bits(const Params &p)
        : nh(p.nh), rs(cdiv(cdiv(p.nB, 28) * 28, 64) * 64), z(HEAD + (size_t)p.m2 * p.nh * rs),
          tails((size_t)p.m2 * rs) {}
    Z *block(int cell, int half) const { return z + HEAD + (size_t)(cell * nh + half) * rs; }
    u32 *words(int cell, int half, int row) const { return (u32 *)(block(cell, half) + row); }
};
// Fills in the lanes from x_0 || x_(-1), and returns the statement.
// For tests, cut >= 0 changes one input word of a middle call: 0 to 15 in the message, 16 to 23 in the chaining value.
inline Hash assign(const Params &p, Bits &w, const u8 *start, int cut = -1) {
    u32 msg[16];
    memcpy(msg, start, 64);
    for (int j = 0; j < p.calls; j++) {
        int l = j / p.cpl, i = j % p.cpl;
        u32 v[16];
        memcpy(v, IV, 32);
        memcpy(v + 8, FIXED, 32);
        if (cut >= 0 && j == p.calls / 2 + 1) (cut < 16 ? msg[cut] : v[cut - 16]) ^= 1u << 31;
        memcpy(w.words(p.msg_cell(i), 0, l), msg, 64);
        memcpy(w.words(p.out_cell(i - 1), p.nh - 1, l), v, 32);
        for (int h = 0; h < 14; h++)
            for (int g = 0; g < 4; g++) {
                const int *q = IDX[h % 2][g];
                u32 &a = v[q[0]], &b = v[q[1]], &x = v[q[2]], &d = v[q[3]],
                    *o = w.words(p.step_cell(i, h / p.nh), h % p.nh, l) + 4 * g;
                a += b + msg[SCHED.v[h / 2][h % 2 * 8 + 2 * g]];
                o[0] = d = ror<16>(d ^ a);
                x += d;
                o[1] = b = ror<12>(b ^ x);
                a += b + msg[SCHED.v[h / 2][h % 2 * 8 + 2 * g + 1]];
                o[2] = d = ror<8>(d ^ a);
                x += d;
                o[3] = b = ror<7>(b ^ x);
            }
        for (int t = 0; t < 8; t++) msg[8 + t] = msg[t], msg[t] = v[t] ^ v[t + 8];
    }
    Hash x;
    memcpy(x.b, msg, 32);
    return x;
}

// out[o] = the sum of the rows r with bit(o, r) = 1, by tables of the 128 sums of seven rows. The indices are public.
struct RowSums {
    int nout, chunks;
    Buf<u32> ix;
    template <class B>
    RowSums(int rows, int nout, B bit) : nout(nout), chunks(cdiv(rows, 28)), ix((size_t)chunks * nout) {
        for (int o = 0; o < nout; o++)
            for (int r = 0; r < rows; r++)
                ix[(size_t)(r / 28) * nout + o] |= (u32)bit(o, r) << (r % 28 / 7 * 8 + r % 7);
    }
    void operator()(Z *out, const Z *rows) const {
        static Z T[4][128];
        for (int ch = 0; ch < chunks; ch++) {
            for (int g = 0; g < 4; g++)
                for (int j = 0; j < 7; j++)
                    for (int i = 0; i < 1 << j; i++) T[g][(1 << j) + i] = T[g][i] ^ rows[28 * ch + 7 * g + j];
            const u8 *q = (const u8 *)(ix + (size_t)ch * nout);
            for (int o = 0; o < nout; o++, q += 4) {
                Z t = x3(T[0][q[0]], T[1][q[1]], T[2][q[2]]) ^ T[3][q[3]];
                out[o] = ch ? out[o] ^ t : t;
            }
        }
    }
};

// From the values of Phi(W) at the points y = m, m + 1, ... to the coefficients of Phi(W)/Z in the basis Z^j B_l (j <
// I), Z^I Y^j (j < J).
struct Interpolator {
    int m, I, J;
    std::vector<K> zy;
    std::vector<std::vector<K>> A, B;
    std::vector<K> V;
    Interpolator(const Params &p, int I, int J) : m(p.m), I(I), J(J) {
        int N = I * m + J;
        std::vector<K> inv(2 << lg_up(m + N)), Zy(N, 1);
        for (size_t i = 1; i < inv.size(); i++) inv[i] = kinv(i);
        for (int y = 0; y < N; y++) {
            for (int l = 0; l < m; l++) Zy[y] = kmul(Zy[y], (m + y) ^ l);
            zy.push_back(kinv(Zy[y]));
        }
        for (int lev = 0; lev <= I; lev++, N -= m) {
            std::vector<K> w(N); // 1/(M'(y) Z(y)), for M vanishing at the first N points
            for (int y = 0; y < N; y++) {
                K d = zy[y];
                for (int j = 0; j < N; j++)
                    if (j != y) d = kmul(d, inv[(m + y) ^ (m + j)]);
                w[y] = d;
            }
            if (lev == I) {
                std::vector<K> M(J + 1);
                M[0] = 1;
                for (int j = 0; j < J; j++)
                    for (int i = j + 1; i >= 0; i--) M[i] = kmul(M[i], m + j) ^ (i ? M[i - 1] : 0);
                V.resize(J * J);
                for (int y = 0; y < J; y++) {
                    K q = 0;
                    for (int i = J; i--;) {
                        q = M[i + 1] ^ kmul(q, m + y);
                        V[i * J + y] = kmul(q, w[y]);
                    }
                }
                break;
            }
            A.emplace_back((size_t)m * N);
            B.emplace_back((size_t)(N - m) * m);
            for (int l = 0; l < m; l++) {
                K M = 1;
                for (int y = 0; y < N; y++) M = kmul(M, l ^ (m + y));
                for (int y = 0; y < N; y++) A[lev][(size_t)l * N + y] = kmul(kmul(M, inv[l ^ (m + y)]), w[y]);
                for (int y = 0; y < N - m; y++)
                    B[lev][(size_t)y * m + l] = kmul(kmul(Zy[y], inv[l ^ (m + y)]), p.zinv[l]);
            }
        }
    }
    void operator()(u8 *co, u8 *val, int G) const { // co has I m + J vectors, zero at first, and val is overwritten
        size_t w = 192 * G;
        int N = I * m + J;
        for (int lev = 0; lev < I; lev++, N -= m, co += m * w) {
            matvec(co, m, val, N, A[lev].data(), G);
            for (int y = 0; y < N - m; y++) kv<SCALE>(val + y * w, 0, val + y * w, 0, G, Mat(zy[y]));
            matvec(val, N - m, co, m, B[lev].data(), G);
        }
        matvec(co, J, val, J, V.data(), G);
    }
};

// Tables that depend only on the parameters.
struct Setup {
    Interpolator cubic, quad;
    RowSums at_y;
    Vec vinv;
    static std::vector<K> omegas(const Params &p, const Interpolator &c3) {
        std::vector<K> o, inv(4096);
        for (int i = 1; i < 4096; i++) inv[i] = kinv(i);
        for (int y = 0; y < p.N3; y++) {
            K Zy = kinv(c3.zy[y]);
            for (int r = 0; r < p.nB; r++)
                o.push_back(r < p.m ? kmul(kmul(Zy, inv[(p.m + y) ^ r]), p.zinv[r])
                                    : kmul(kmul(Zy, kpow(p.m + y, (r - p.m) / s)), 1 << (r - p.m) % s));
        }
        return o;
    }
    explicit Setup(const Params &p)
        : cubic(p, 2, p.J3), quad(p, 1, p.J2),
          at_y(p.nB, p.N3 * s,
               [&, o = omegas(p, cubic)](int i, int r) { return o[(size_t)(i / s) * p.nB + r] >> i % s & 1; }),
          vinv((size_t)p.nS * p.nS) {
        int n = p.nS;
        std::vector<K> M(n + 1);
        M[0] = 1;
        for (int j = 0; j < n; j++)
            for (int i = j + 1; i >= 0; i--) M[i] = kmul(M[i], j) ^ (i ? M[i - 1] : 0);
        for (int y = 0; y < n; y++) {
            K d = 1, q = 0;
            for (int j = 0; j < n; j++)
                if (j != y) d = kmul(d, y ^ j);
            d = kinv(d);
            for (int i = n; i--;) {
                q = M[i + 1] ^ kmul(q, y);
                vinv[(size_t)i * n + y] = emb(kmul(q, d));
            }
        }
    }
};

// Products of 512 pairs of elements of K, each held as 18 planes of bits.
inline void bmul(Z *o, const Z *a, const Z *b) {
    Z t[2 * s - 1];
#pragma GCC unroll 35
    for (int i = 0; i < 2 * s - 1; i++) {
        Z r = _mm512_setzero_si512();
#pragma GCC unroll 18
        for (int j = 0; j < s; j++)
            if (i - j >= 0 && i - j < s) r = _mm512_ternarylogic_epi64(r, a[j], b[i - j], 0x78);
        t[i] = r;
    }
    for (int i = 2 * s - 2; i >= s; i--) t[i - s] ^= t[i], t[i - s + 7] ^= t[i];
    for (int i = 0; i < s; i++) o[i] = t[i];
}
// Adds up beta_u times gate u S + n, for each slot n < S, from nbits gates that start at byte at of each plane.
inline void pack_gates(u64 *out, int shift, const Z *planes, int at, int S, int nbits) {
    u64 t[2 * s - 1] = {}, last = (1ull << (nbits - (s - 1) * S)) - 1;
    for (int q = 0; q < s; q++) {
        const u8 *b = (const u8 *)(planes + q) + at;
        for (int u = 0; u < s; u++) {
            u64 v;
            memcpy(&v, b + u * S / 8, 8);
            v >>= u * S % 8;
            t[q + u] ^= u == s - 1 ? v & last : v;
        }
    }
    for (int i = 2 * s - 2; i >= s; i--) t[i - s] ^= t[i], t[i - s + 7] ^= t[i];
    for (int i = 0; i < s; i++) out[i] |= (t[i] & ((1ull << S) - 1)) << shift;
}
inline void put_planes(u8 *v, int G, int lane, int n, const u64 *mk, int shift) {
    for (int j = 0; j < 3; j++) {
        Z r = _mm512_setzero_si512();
        for (int u = 8 * j; u < 8 * j + 8 && u < s; u++) r |= _mm512_maskz_set1_epi8(mk[u] >> shift, 1 << u % 8);
        _mm512_mask_storeu_epi8(v + 64 * G * j + lane, (1ull << n) - 1, r);
    }
}
struct HalfV {
    Z s1, r1, s2, nw, x, y, z, m;
    __mmask16 k2 = 0;
    explicit HalfV(int h) {
        Half H(h);
        int mm[16] = {};
        memcpy(mm, H.m, 32);
        s1 = ld(H.s1), r1 = ld(H.r1), s2 = ld(H.s2), nw = ld(H.nw), x = ld(H.x), y = ld(H.y), z = ld(H.z), m = ld(mm);
        for (int i = 0; i < 16; i++) k2 |= (H.s2[i] >= 0) << i;
    }
    Z state(Z prev) const {
        return _mm512_rolv_epi32(_mm512_permutexvar_epi32(s1, prev), r1) ^ _mm512_maskz_permutexvar_epi32(k2, s2, prev);
    }
};

// Writes co[i, p, chi] into the coefficients sy of the symbol rows, one vector of G groups for each exponent.
inline void quotients(const Params &p, const Setup &S, const Bits &w, u8 *sy, int G) {
    int cells = p.cpl * p.per, G3 = cdiv(cells * p.n3, 256) * 4, G2 = cdiv(cells * p.nq, 256) * 4;
    size_t w3 = 192 * G3, w2 = 192 * G2, np = (size_t)p.N3 * s;
    Buf<u8> v3(p.N3 * w3), v2(p.N2 * w2);
    Buf<Z> W(16 * np);
    Buf<HalfV> H(15);
    for (int h = 0; h < 15; h++) H[h] = HalfV(h);
    const Z rot = _mm512_set4_epi32(7, 8, 12, 16),
            fixed = _mm512_inserti64x4(bc(0), _mm256_loadu_si256((const __m256i *)FIXED), 1);
    for (int j = 0; j < p.cpl; j++) {
        S.at_y(W, w.block(p.msg_cell(j), 0));
        S.at_y(W + np, w.block(p.out_cell(j - 1), p.nh - 1));
        for (int h = 0; h < 14; h++) S.at_y(W + (h + 2) * np, w.block(p.step_cell(j, h / p.nh), h % p.nh));
        for (int y = 0; y < p.N3; y++)
            for (int r = 0; r < 7; r++) {
                Z a[s], b[s], u[2][s], cc[2][s], z[2][s], t[s], g3[s + 1], g2[s + 1];
                for (int i = 0; i < 2; i++) {
                    int h = 2 * r + i;
                    const HalfV &T = H[h];
                    const Z *msg = W + y * s, *prev = W + (h + 1) * np + y * s, *own = prev + np;
                    for (int q = 0; q < s; q++) {
                        Z st_ = h ? T.state(prev[q]) : _mm512_mask_mov_epi32(q ? bc(0) : fixed, 0xff, prev[q]);
                        Z nw = _mm512_rolv_epi32(own[q], rot) ^ _mm512_permutex2var_epi32(st_, T.nw, own[q]);
                        Z X = _mm512_permutex2var_epi32(st_, T.x, nw), Y = _mm512_permutex2var_epi32(st_, T.y, own[q]),
                          Zs = _mm512_permutexvar_epi32(T.z, nw);
                        Z M = _mm512_maskz_permutexvar_epi32(0xff, T.m, msg[q]),
                          Tt = _mm512_mask_mov_epi32(Zs, 0xff, M);
                        a[q] = X ^ Tt;
                        b[q] = Y ^ Tt;
                        u[i][q] = x3(X, Y, M);
                        z[i][q] = Zs;
                        cc[i][q] = u[i][q] ^ Zs;
                        t[q] = _mm512_mask_mov_epi32(cc[i][q], 0xff, M);
                    }
                    bmul(a, a, b);
                    for (int q = 0; q < s; q++) {
                        Z v = _mm512_slli_epi32(a[q] ^ t[q], 1);
                        z[i][q] = v;
                        u[i][q] ^= v;
                    } // z: the shifted majority
                }
                for (int q = 0; q < s; q++) {
                    a[q] = _mm512_shuffle_i64x2(u[0][q], u[1][q], 0x44);
                    b[q] = _mm512_shuffle_i64x2(cc[0][q], cc[1][q], 0x44);
                    t[q] = _mm512_shuffle_i64x2(z[0][q], z[1][q], 0x44);
                    g2[q] = _mm512_shuffle_i64x2(cc[0][q] ^ z[0][q], cc[1][q] ^ z[1][q], 0xee);
                }
                bmul(a, a, b);
                for (int q = 0; q < s; q++) g3[q] = x3(b[q], t[q], _mm512_slli_epi32(a[q] ^ t[q], 1));
                for (int i = 0; i < 2 / p.nh; i++) {
                    u64 mk[s] = {};
                    int cell = j * p.per + r * (2 / p.nh) + i;
                    pack_gates(mk, 0, g3, 32 * i, p.S3, p.k0 / 2);
                    if (y < p.N2 || p.n3 > p.S3) pack_gates(mk, p.S3, g2, 32 * i, p.S3, p.k0 / 2);
                    put_planes(v3 + y * w3, G3, cell * p.n3, p.n3, mk, 0);
                    if (y < p.N2) put_planes(v2 + y * w2, G2, cell * p.nq, p.nq, mk, p.n3);
                }
            }
    }
    W.reset(0);
    auto set = [&](int cell, int slot, int kind, int j, K v) {
        int st_ = p.strand(slot / p.a0, kind, j);
        put(sy + (size_t)p.expo(st_, cell, slot) * 192 * G, G, p.row(st_), v);
    };
    Buf<u8> c3(p.N3 * w3), c2(p.N2 * w2);
    S.cubic(c3, v3, G3);
    S.quad(c2, v2, G2);
    for (int n = 0; n < 2 * p.S3; n++) {
        bool cu = n < p.n3;
        int I = cu ? 2 : 1;
        for (int x = 0; x < (cu ? p.N3 : p.N2); x++)
            for (int i = 0; i < cells; i++)
                set(p.ncc + i, n, x < I * p.m ? x / p.m : 2, x < I * p.m ? x % p.m : x - I * p.m,
                    cu ? get(c3 + x * w3, G3, i * p.n3 + n) : get(c2 + x * w2, G2, i * p.nq + n - p.n3));
    }
    // A copy is linear: it takes the copy symbols at the lanes, plus Z times a polynomial M of degree below c that
    // comes from the mask rows.
    std::vector<u32> out(16 * p.nB);
    for (int i = 0; i < p.ncc; i++)
        for (int g = 0; g < 2 * p.nh; g++) {
            bool is_out = p.ty[i] != MSG && g == 2 * p.nh - 1;
            for (int r = 0; is_out && r < p.nB; r++) {
                u32 *o = &out[16 * r];
                st(o, H[14].state(w.block(p.pv[i], p.nh - 1)[r]));
                for (int t = 0; t < 8; t++) o[t] ^= o[t + 8];
            }
            for (int t = 0; t < 15; t++) {
                auto sym = [&](int r) { return symbol(is_out ? &out[16 * r] : w.words(i, g / 2, r) + g % 2 * 8, t); };
                int n = 15 * g + t;
                K M[c] = {};
                for (int j = 0; j < f; j++) M[j / s] ^= kmul(sym(p.m + j), 1 << j % s);
                for (int l = 0; l < p.m; l++) {
                    set(i, n, 0, l, sym(l));
                    if (n / p.a0 < p.sc) {
                        K v = 0;
                        for (int j = c; j--;) v = kmul(v, l) ^ M[j];
                        set(i, n, 1, l, v);
                    }
                }
                if (n / p.a0 >= p.sc)
                    for (int j = 0; j < c; j++) set(i, n, 2, j, M[j]);
            }
        }
}
