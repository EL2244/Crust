// g++ -O3 -march=native -o field_bench field_bench.cpp
// The wallet's fold and the evaluation of the table, m = 14, over GF(2^192); 128-bit carry-less multiply, schoolbook.
#include <immintrin.h>
#include <vector>
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <ctime>
#include <random>
typedef uint64_t u;
std::mt19937_64 g(1);
template <int n, u P> struct F {
    u w[n];
    struct A {
        __m128i t[2 * n - 1];
        A() {
            for (auto &x : t) x = _mm_setzero_si128();
        }
    };
    static inline void mac(A &a, const F &x, const F &y) {
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                a.t[i + j] = _mm_xor_si128(
                    a.t[i + j], _mm_clmulepi64_si128(_mm_cvtsi64_si128(x.w[i]), _mm_cvtsi64_si128(y.w[j]), 0));
    }
    static inline F red(const A &a) {
        __m128i t[2 * n - 1];
        for (int i = 0; i < 2 * n - 1; i++) t[i] = a.t[i];
        __m128i p = _mm_cvtsi64_si128(P);
        // word 2n-1 first, then words 2n-2..n
        t[n - 1] = _mm_xor_si128(t[n - 1], _mm_clmulepi64_si128(t[2 * n - 2], p, 1));
        for (int k = 2 * n - 2; k >= n; k--) {
            __m128i v = _mm_xor_si128(t[k], _mm_srli_si128(t[k - 1], 8));
            t[k - n] = _mm_xor_si128(t[k - n], _mm_clmulepi64_si128(v, p, 0));
        }
        F r;
        for (int i = 0; i < n; i++)
            r.w[i] = _mm_cvtsi128_si64(i ? _mm_xor_si128(t[i], _mm_srli_si128(t[i - 1], 8)) : t[i]);
        return r;
    }
    F operator*(const F &y) const {
        A a;
        mac(a, *this, y);
        return red(a);
    }
    F operator+(const F &y) const {
        F r;
        for (int i = 0; i < n; i++) r.w[i] = w[i] ^ y.w[i];
        return r;
    }
    bool operator==(const F &y) const {
        for (int i = 0; i < n; i++)
            if (w[i] != y.w[i]) return false;
        return true;
    }
    static F rnd() {
        F r;
        for (auto &x : r.w) x = g();
        return r;
    }
    static F c(u v) {
        F r{};
        r.w[0] = v;
        return r;
    }
};
double now() {
    timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}
template <class K> void eqt(std::vector<K> &v, const K *r, int m, K s) {
    v[0] = s;
    for (int i = 0; i < m; i++)
        for (int j = 0; j < (1 << i); j++) {
            K h = v[j] * r[i];
            v[j + (1 << i)] = h;
            v[j] = v[j] + h;
        }
}
template <class K> K ev(const std::vector<K> &f, const K *s, int m) {
    std::vector<K> a(128), b(1 << (m - 7));
    eqt(a, s, 7, K::c(1));
    eqt(b, s + 7, m - 7, K::c(1));
    typename K::A o;
    for (size_t y = 0; y < b.size(); y++) {
        typename K::A q;
        for (int x = 0; x < 128; x++) K::mac(q, f[y * 128 + x], a[x]);
        K::mac(o, K::red(q), b[y]);
    }
    return K::red(o);
}
template <class K> void run(int bits) {
    const int m = 14, N = 2 << m;
    std::vector<K> T(N), f(N);
    for (auto &x : T) x = K::rnd();
    {
        K a = K::rnd(), x = a;
        for (int i = 0; i < bits; i++) x = x * x;
        if (!(x == a)) {
            puts("field error");
            return;
        }
    }
    std::vector<double> tf, te;
    for (int it = 0; it < 200; it++) {
        K r[m + 1];
        for (auto &x : r) x = K::rnd();
        double t = now();
        for (int i = 0; i < N / 2; i++) f[i] = T[2 * i] + r[0] * (T[2 * i] + T[2 * i + 1]);
        for (int k = 1; k <= m; k++)
            for (int i = 0; i < (N >> (k + 1)); i++) f[i] = f[2 * i] + r[k] * (f[2 * i] + f[2 * i + 1]);
        tf.push_back(now() - t);
        t = now();
        K v = ev(T, r, m + 1);
        te.push_back(now() - t);
        if (!(v == f[0])) {
            puts("fold error");
            return;
        }
    }
    auto q = [](std::vector<double> &x) {
        std::sort(x.begin(), x.end());
        printf(" %.0f/%.0f", x[0], x[x.size() / 2]);
    };
    printf("bits %d min/median us: fold", bits);
    q(tf);
    printf(" evaluation");
    q(te);
    puts("");
}
int main() { run<F<3, 0x87>>(192); }
