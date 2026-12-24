// encode.h: rows from packed arrays, the additive FFT across rows, and the streamed Merkle tree over columns.
#pragma once
#include <functional>
#include "hash.h"
#include "planes.h"

// The points zeta_j = T + j, the polynomial M, and lag[s*k1+d]: coefficient d of the polynomial whose values at the
// points have coordinate s equal to 1 and the others 0.
struct Points {
    int k1, J;
    vec<K> zeta;
    vec<u32> M, lag;
    explicit Points(int k1_) : k1(k1_), J(k1_ / fl->D), zeta(J), M{1}, lag((size_t)k1_ * k1_) {
        int D = fl->D;
        assert(k1 % D == 0);
        vec<vec<u32>> Mj(J);
        for (int j = 0; j < J; j++) {
            zeta[j] = fl->T + fl->emb(j);
            vec<K> m{fl->one};
            K z = zeta[j];
            for (int i = 0; i < D; i++, z = fl->frob(z, fl->L)) {
                m.push_back(K());
                for (int e = i + 1; e >= 0; e--) m[e] = (e ? m[e - 1] : K()) + m[e] * z;
            }
            for (K c : m) {
                u32 s[8];
                fl->coords(c, s);
                Mj[j].push_back(s[0]);
            }
            M = pmul(M, Mj[j]);
        }
        for (int j = 0; j < J; j++) {
            vec<u32> N = pdiv(M, Mj[j]);
            K n = fl->eval(N.data(), N.size(), zeta[j]);
            assert(!n.zero());
            n = fl->kinv(n);
            for (int a = 0; a < D; a++, n = n * fl->T) {
                u32 s[8];
                fl->coords(n, s);
                vec<u32> rep{s[D - 1]};
                for (int e = D - 2; e >= 0; e--) rep = pmul(rep, {(u32)j, 1}), rep[0] ^= s[e];
                vec<u32> c = pmul(N, rep);
                memcpy(&lag[(size_t)(j * D + a) * k1], c.data(), 4 * k1);
            }
        }
    }
    vec<u32> with_values(const vec<K> &v) const {
        vec<u64> c(k1, 0);
        u32 s[8];
        for (int j = 0; j < J; j++) {
            fl->coords(v[j], s);
            for (int a = 0; a < fl->D; a++) {
                const u32 *l = &lag[(size_t)(j * fl->D + a) * k1];
                for (int d = 0; d < k1; d++) c[d] ^= clmul(s[a], l[d]);
            }
        }
        vec<u32> o(k1);
        for (int d = 0; d < k1; d++) o[d] = fl->red(c[d]);
        return o;
    }
};

// r rows of n symbols, in groups of 64 rows: [group][position][plane][64].
struct Rows {
    int r, n, G;
    u8 *d;
    Rows(int r_, int n_) : r(r_), n(n_), G((r_ + 63) / 64) {
        size_t s = (size_t)G * n * NP * 64;
        d = (u8 *)aligned_alloc(64, s);
        memset(d, 0, s);
    }
    Rows(const Rows &) = delete;
    ~Rows() { free(d); }
    u8 *at(int g, int j) const { return d + ((size_t)g * n + j) * NP * 64; }
    void set(int i, int j, u32 x) {
        u8 *q = at(i / 64, j) + i % 64;
        for (int p = 0; p < NP; p++) q[64 * p] = x >> (8 * p);
    }
    u32 get(int i, int j) const {
        const u8 *q = at(i / 64, j) + i % 64;
        u32 x = 0;
        for (int p = 0; p < NP; p++) x |= (u32)q[64 * p] << (8 * p);
        return x;
    }
    vec<u32> syms(int k) const {
        vec<u32> o((size_t)r * k);
        for (int j = 0; j < k; j++)
            for (int i = 0; i < r; i++) o[(size_t)i * k + j] = get(i, j);
        return o;
    }
};
// An array is r rows of k2 blocks of k1 coordinates. Coefficient c + k2 d of the row is coefficient d of block c.
inline void rows_of(Rows &out, const Points &pt, int k2, const vec<u32> &arr) {
    int k1 = pt.k1, k = k1 * k2;
    Rows in(out.r, k);
    vec<Mat> m;
    for (int i = 0; i < out.r; i++)
        for (int j = 0; j < k; j++) in.set(i, j, arr[(size_t)i * k + j]);
    for (int d = 0; d < k1; d++) {
        mats_of(m, &pt.lag[d], k1, k1);
        for (int c = 0; c < k2; c++)
            for (int g = 0; g < out.G; g++)
                combine(out.at(g, c + k2 * d), 64, m.data(), k1, in.at(g, c * k1), NP * 64, 64);
    }
}

using KeyFn = std::function<Digest(int)>; // the key for leaves (0) and for nodes of height h
struct Encoder {
    int r, k, H, m, ub;
    size_t leaf, stride;
    vec<vec<u32>> what;
    vec<Mat> local;
    Rows nov;
    vec<Digest> key;
    static size_t leaf_bytes(int r) {
        size_t s = 0;
        for (int g = 0; g < r; g += 64) {
            int w = std::min(64, r - g);
            s += fl->L / 8 * w + fl->L % 8 * ((w + 7) / 8);
        }
        return s;
    }
    // A leaf lists, for each group of rows, its full byte planes and then one bit plane for each remaining bit.
    static vec<u8> leaf_of(const u32 *v, int r) {
        vec<u8> o;
        for (int g = 0; g < r; g += 64) {
            int w = std::min(64, r - g);
            for (int p = 0; p < fl->L / 8; p++)
                for (int i = 0; i < w; i++) o.push_back(v[g + i] >> (8 * p));
            for (int b = fl->L / 8 * 8; b < fl->L; b++)
                for (int i = 0; i < w; i += 8) {
                    u8 x = 0;
                    for (int u = 0; u < 8 && i + u < w; u++) x |= (v[g + i + u] >> b & 1) << u;
                    o.push_back(x);
                }
        }
        return o;
    }
    static int log2up(int k) {
        int m = 4;
        while ((1 << m) < k) m++;
        return m;
    }
    Encoder(const Rows &f, int k_, int H_, const KeyFn &kf)
        : r(f.r), k(k_), H(H_), m(log2up(k_)), ub(std::min(H_, std::max(m, 12))), leaf(leaf_bytes(r)),
          stride((leaf + 63) / 64 * 64 + 64), what(m), local(1 << m), nov(f.r, 1 << m) {
        assert(m <= H);
        for (int h = 0; h <= H; h++) key.push_back(kf(h));
        for (int g = 0; g < f.G; g++) memcpy(nov.at(g, 0), f.at(g, 0), (size_t)k * NP * 64);
        vec<vec<u32>> w(m);
        vec<u32> c{1}; // W_j = sum_e c[e] X^(2^e) vanishes on the points below 2^j; what = W_j / W_j(2^j)
        for (int j = 0; j < m; j++) {
            auto ev = [&](u32 x) {
                u32 s = 0;
                for (u32 a : c) s ^= fl->mul(a, x), x = fl->mul(x, x);
                return s;
            };
            u32 n = ev(1u << j), ni = fl->inv(n);
            for (int u = 0; u < H; u++) what[j].push_back(fl->mul(ni, ev(1u << u)));
            w[j] = c;
            w[j].push_back(n);
            vec<u32> d(j + 2);
            for (int e = 0; e <= j + 1; e++)
                d[e] = (e ? fl->mul(c[e - 1], c[e - 1]) : 0) ^ (e <= j ? fl->mul(n, c[e]) : 0);
            c = d;
        }
        for (int j = m - 1; j >= 0; j--) {
            vec<Mat> cm;
            mats_of(cm, w[j].data(), j + 2);
            int h = 1 << j; // divide by W_j, then scale the quotient
            for (int g = 0; g < nov.G; g++)
                for (int b = 0; b < 1 << m; b += 2 * h)
                    for (int d = 2 * h - 1; d >= h; d--) {
                        u8 *q = nov.at(g, b + d);
                        for (int e = 0; e < j; e++) combine(nov.at(g, b + d - h + (1 << e)), 64, &cm[e], 1, q, 0, 64);
                        alignas(64) u8 t[256];
                        memcpy(t, q, NP * 64);
                        memset(q, 0, NP * 64);
                        combine(q, 64, &cm[j + 1], 1, t, 0, 64);
                    }
            for (int b = 0; b < 1 << (m - 1 - j); b++) mat_of(local[(1 << (m - 1 - j)) + b], tw(j, (u64)b << (j + 1)));
        }
    }
    u32 tw(int j, u64 x) const {
        u32 s = 0;
        for (; x; x &= x - 1) s ^= what[j][__builtin_ctzll(x)];
        return s;
    }

    struct Work {
        u8 *buf, *col;
        vec<Mat> t;
        V *lev;
    };
    template <int P> INL void ld(V *x, const u8 *p) {
        for (int i = 0; i < P; i++) x[i] = _mm512_load_si512(p + 64 * i);
    }
    template <int P> INL void st(u8 *p, const V *x) {
        for (int i = 0; i < P; i++) _mm512_store_si512(p + 64 * i, x[i]);
    }
    template <int P> INL void bf(V *a, V *b, const Mat &t) {
        mac<P>(a, t, b);
        for (int i = 0; i < P; i++) b[i] = _mm512_xor_si512(b[i], a[i]);
    }
    template <int P> inline __attribute__((always_inline)) void put(u8 *c, const V *x, int w) const {
        int full = fl->L / 8;
        for (int p = 0; p < P; p++)
            if (p < full) _mm512_storeu_si512(c + p * w, x[p]);
        c += full * w;
        for (int u = 0; u < fl->L % 8; u++, c += (w + 7) / 8) {
            u64 b = _mm512_test_epi8_mask(x[P - 1], _mm512_set1_epi8(1 << u));
            memcpy(c, &b, 8);
        }
    }
    // Levels j, j-1, ..., 0 on the block of 2^(j+1) positions at pos, whose twiddle is t[id]. The last level writes
    // columns.
    template <int P> void fft(u8 *a, const Mat *t, int j, int id, u8 *col, int w) const {
        const size_t S = P * 64;
        V x[P], y[P], z[P], u[P];
        if (j == 0) {
            ld<P>(x, a);
            ld<P>(y, a + S);
            bf<P>(x, y, t[id]);
            put<P>(col, x, w);
            put<P>(col + stride, y, w);
            return;
        }
        size_t q = (size_t)1 << (j - 1);
        for (size_t i = 0; i < q; i++) {
            u8 *p = a + i * S;
            ld<P>(x, p);
            ld<P>(y, p + q * S);
            ld<P>(z, p + 2 * q * S);
            ld<P>(u, p + 3 * q * S);
            bf<P>(x, z, t[id]);
            bf<P>(y, u, t[id]);
            bf<P>(x, y, t[2 * id]);
            bf<P>(z, u, t[2 * id + 1]);
            if (j == 1)
                put<P>(col, x, w), put<P>(col + stride, y, w), put<P>(col + 2 * stride, z, w),
                    put<P>(col + 3 * stride, u, w);
            else
                st<P>(p, x), st<P>(p + q * S, y), st<P>(p + 2 * q * S, z), st<P>(p + 3 * q * S, u);
        }
        if (j > 1)
            for (int b = 0; b < 4; b++) fft<P>(a + b * q * S, t, j - 2, 4 * id + b, col + b * q * stride, w);
    }
    template <int P> void coset(Work &W, u64 off) const {
        const size_t S = P * 64;
        int h = 1 << (m - 1);
        for (int j = 0; j < m; j++) {
            Mat b;
            mat_of(b, tw(j, off));
            for (int i = 1 << (m - 1 - j); i < 2 << (m - 1 - j); i++) mat_xor(W.t[i], local[i], b);
        }
        size_t o = 0;
        for (int g = 0; g < nov.G; g++) {
            int w = std::min(64, r - 64 * g);
            const u8 *s = nov.at(g, 0);
            V x[P], y[P];
            for (int i = 0; i < h; i++) {
                ld<P>(x, s + i * S);
                if (i + h < k)
                    ld<P>(y, s + (i + h) * S), bf<P>(x, y, W.t[1]), st<P>(W.buf + (i + h) * S, y);
                else
                    st<P>(W.buf + (i + h) * S, x);
                st<P>(W.buf + i * S, x);
            }
            fft<P>(W.buf, W.t.data(), m - 2, 2, W.col + o, w);
            fft<P>(W.buf + h * S, W.t.data(), m - 2, 3, W.col + o + h * stride, w);
            o += fl->L / 8 * w + fl->L % 8 * ((w + 7) / 8);
        }
    }
    Work work() const {
        Work W;
        W.buf = (u8 *)aligned_alloc(64, (size_t)NP * 64 << m);
        W.col = (u8 *)aligned_alloc(64, stride << m);
        memset(W.col, 0, stride << m);
        W.t.resize(1 << m);
        W.lev = (V *)aligned_alloc(64, (size_t)64 << (ub + 1));
        return W;
    }
    static void release(Work &W) {
        free(W.buf);
        free(W.col);
        free(W.lev);
    }
    // All digests of the subtree of 2^ub leaves at index u. Level h starts at lev + base(h); 16 digests take 8 vectors.
    size_t base(int h) const {
        size_t s = 0;
        for (int i = 0; i < h; i++) s += std::max<size_t>(16, ((size_t)1 << (ub - i - 1)));
        return s;
    }
    Digest node(const Work &W, int h, size_t i) const {
        Digest d;
        const u32 *p = (const u32 *)(W.lev + base(h) + i / 16 * 8);
        for (int a = 0; a < 8; a++) d[a] = p[16 * a + i % 16];
        return d;
    }
    void subtree(Work &W, u64 u) const {
        V kv[8];
        for (int a = 0; a < 8; a++) kv[a] = B32(key[0][a]);
        for (size_t c = 0; c < (size_t)1 << ub; c += 1 << m) {
            if (NP == 3)
                coset<3>(W, (u << ub) + c);
            else
                coset<4>(W, (u << ub) + c);
            for (size_t i = 0; i < (size_t)1 << m; i += 16)
                hash16(kv, W.col + i * stride, stride, leaf, W.lev + (c + i) / 2);
        }
        const V ev = _mm512_setr_epi32(0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30), od = add(ev, B32(1));
        for (int h = 1; h <= ub; h++) {
            const V *s = W.lev + base(h - 1);
            V *d = W.lev + base(h);
            for (int a = 0; a < 8; a++) kv[a] = B32(key[h][a]);
            for (size_t i = 0; i < (size_t)1 << (ub - h); i += 16, s += 16, d += 8) {
                V w[16];
                for (int a = 0; a < 8; a++)
                    w[a] = _mm512_permutex2var_epi32(s[a], ev, s[8 + a]),
                    w[8 + a] = _mm512_permutex2var_epi32(s[a], od, s[8 + a]);
                compress16(kv, w, B32(0), 64, KEYED | START | END | ROOT, d);
            }
        }
    }
    vec<vec<Digest>> top; // top[h - ub]: the nodes of height h
    Digest commit() {
        top.assign(1, vec<Digest>((size_t)1 << (H - ub)));
#pragma omp parallel
        {
            Work W = work();
#pragma omp for schedule(dynamic, 4)
            for (u64 u = 0; u < top[0].size(); u++) subtree(W, u), top[0][u] = node(W, ub, 0);
            release(W);
        }
        for (int h = ub + 1; h <= H; h++) {
            vec<Digest> n(top.back().size() / 2);
            for (size_t i = 0; i < n.size(); i++) n[i] = hash2(key[h], top.back()[2 * i], top.back()[2 * i + 1]);
            top.push_back(n);
        }
        return top.back()[0];
    }
    // The siblings that the paths do not determine, level by level and in order of position.
    int open(vec<u32> pos, BitW &out) const {
        std::sort(pos.begin(), pos.end());
        vec<vec<Digest>> low;
        Work W = work();
        int n = 0;
        for (u32 x : pos) {
            subtree(W, x >> ub);
            low.emplace_back();
            for (int h = 0; h < ub; h++) low.back().push_back(node(W, h, (x & ((1u << ub) - 1)) >> h ^ 1));
        }
        release(W);
        for (int h = 0; h < H; h++)
            for (size_t i = 0; i < pos.size(); i++) {
                u32 x = pos[i] >> h;
                if (i && pos[i - 1] >> h == x) continue;
                bool have = false;
                for (u32 y : pos) have |= (y >> h) == (x ^ 1);
                if (!have) out.dig(h < ub ? low[i][h] : top[h - ub][x ^ 1]), n++;
            }
        return n;
    }
};
inline Digest root_from(const vec<u32> &pos, const vec<vec<u32>> &col, int H, const KeyFn &key, BitR &in) {
    vec<std::pair<u32, Digest>> a, b;
    for (size_t i = 0; i < pos.size(); i++) {
        vec<u8> l = Encoder::leaf_of(col[i].data(), col[i].size());
        a.push_back({pos[i], hash(key(0), l.data(), l.size())});
    }
    std::sort(a.begin(), a.end());
    for (int h = 1; h <= H; h++, a.swap(b)) {
        b.clear();
        Digest k = key(h);
        for (size_t i = 0; i < a.size(); i++) {
            u32 x = a[i].first;
            if (i + 1 < a.size() && a[i + 1].first == (x ^ 1))
                b.push_back({x >> 1, hash2(k, a[i].second, a[i + 1].second)}), i++;
            else {
                Digest s = in.dig();
                b.push_back({x >> 1, x & 1 ? hash2(k, s, a[i].second) : hash2(k, a[i].second, s)});
            }
        }
    }
    return a[0].second;
}
inline bool distinct(vec<u32> p) {
    std::sort(p.begin(), p.end());
    return std::unique(p.begin(), p.end()) == p.end();
}
