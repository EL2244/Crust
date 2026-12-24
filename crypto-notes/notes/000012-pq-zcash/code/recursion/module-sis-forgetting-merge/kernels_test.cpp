// Compares the vector kernels with the portable ones, on random columns and on columns at the
// decider's caps. The exit status is the number of differences.
#define FAST
#include "arith.h"
namespace portable {
#include "portable.h"
}
#include <random>
using std::vector;

static std::mt19937_64 rng(1);
static int differences = 0;

template <class T> static void compare(const char *kernel, const char *input, const vector<T> &a, const vector<T> &b) {
    bool same = !memcmp(a.data(), b.data(), a.size() * sizeof(T));
    printf("%-9s %-34s %s\n", kernel, input, same ? "same" : "DIFFERENT");
    differences += !same;
}
template <class Fn> static vector<i16> cells(int n, Fn f) {
    vector<i16> w(n);
    for (int i = 0; i < n; i++) w[i] = f(i);
    return w;
}
static KV elements(int n) {
    KV v(n);
    for (K &x : v) x = K(rng() % q, rng() % q, rng() % q);
    return v;
}

int main() {
    init0();
    const int N = M * D;
    FV A((size_t)KA * N);
    for (u64 &x : A) x = rng() % q;
    setkey(A.data()), portable::setkey(A.data());

    // The sign that makes coefficient 0 of row 0 of A W largest.
    auto along_A = [&](int i) {
        int l = i % D;
        return (ce(A[i - l + (D - l) % D]) > 0) == !l ? 1 : -1;
    };
    struct Input {
        const char *name;
        vector<i16> w;
    } inputs[] = {
        {"random digits", cells(N, [](int) { return (int)(rng() % 64) - 32; })},
        {"random bits", cells(N, [](int) { return rng() & 1; })},
        {"all cells 128", cells(N, [](int) { return 128; })},
        {"cells 128 with alternating signs", cells(N, [](int i) { return i & 1 ? 128 : -128; })},
        {"cells 128 with the signs of A", cells(N, [&](int i) { return 128 * along_A(i); })},
        {"400 rows of 128", cells(N, [](int i) { return i < 400 * D ? 128 : 0; })},
    };
    auto psi = cells(97 * D, [](int) { return (int)(rng() % 13 + rng() % 13) - 12; });
    auto large_psi = cells(97 * D, [](int) { return 31; });
    auto table = cells(N, [](int i) { return i < 648 * D ? (int)(rng() % 251) - 125 : 0; });
    KV over_lanes = elements(D), over_rows = elements(M);

    Hat all;
    portable::Hat all_p;
    for (auto &[name, w] : inputs) {
        Hat h;
        portable::Hat hp;
        h.w = hp.w = {w.data()};
        all.w.push_back(w.data()), all_p.w.push_back(w.data());
        FV t(KA * D), tp(t);
        names(h, t.data()), portable::names(hp, tp.data());
        compare("names", name, t, tp);
        for (auto *p : {&psi, &large_psi}) {
            vector<i64> v(D), vp(D), full(384), fullp(384);
            const i16 *p1 = p->data(), *p2 = p1 + 16 * D;
            pins(h, p1, p2, v.data()), portable::pins(hp, p1, p2, vp.data());
            compare(p == &psi ? "pins" : "pins, 31", name, v, vp);
            if (p != &psi) continue;
            pinfull(w.data(), p1, p2, full.data()), portable::pinfull(w.data(), p1, p2, fullp.data());
            compare("pinfull", name, full, fullp);
        }
        vector<i64> g(D), gp(D), b(256), bp(256);
        acorr(w.data(), g.data()), portable::acorr(w.data(), gp.data());
        compare("acorr", name, g, gp);
        tabfull(table.data(), w.data(), 0, 576, b.data());
        portable::tabfull(table.data(), w.data(), 0, 576, bp.data());
        compare("tabfull", name, b, bp);
        KV c(M), cp(M), y(D), yp(D), e(M), ep(M);
        contract(w.data(), over_lanes.data(), c.data());
        portable::contract(w.data(), over_lanes.data(), cp.data());
        compare("contract", name, c, cp);
        yeval(w.data(), over_rows.data(), y.data());
        portable::yeval(w.data(), over_rows.data(), yp.data());
        compare("yeval", name, y, yp);
        bitq(w.data(), over_lanes.data(), e.data());
        portable::bitq(w.data(), over_lanes.data(), ep.data());
        compare("bitq", name, e, ep);
    }

    FV tp(all.w.size() * KA * D);
    portable::names(all_p, tp.data());
    for (size_t n : {2, 4, 6, 12, 20}) { // each count has its own code path
        Hat h;
        FV t(n * KA * D), expected;
        for (size_t j = 0; j < n; j++) {
            h.w.push_back(all.w[j % 6]);
            expected.insert(expected.end(), &tp[j % 6 * KA * D], &tp[j % 6 * KA * D] + KA * D);
        }
        names(h, t.data());
        char name[32];
        snprintf(name, sizeof name, "%zu columns at once", n);
        compare("names", name, t, expected);
    }

    vector<Ch> c(6);
    for (Ch &x : c)
        for (int e = 0; e < WT; e++) x.pos[e] = 3 * e + rng() % 3, x.sg[e] = rng() & 1 ? 1 : -1;
    for (size_t n : {2, 6}) {
        vector<const i16 *> w(all.w.begin(), all.w.begin() + n);
        vector<int> z(N), zp(N);
        fold(w, c.data(), z.data()), portable::fold(w, c.data(), zp.data());
        compare("fold", n == 2 ? "digits and bits" : "all six columns", z, zp);
    }

    FV x(16 * M);
    for (u64 &v : x) v = rng() % q;
    u64 edge[] = {0, 1, q - 1, q / 2, q / 2 + 1, 31, 32, q - 32, q - 33};
    std::copy(edge, edge + 9, x.begin());
    vector<i16> d(N), dp(N);
    digits(x.data(), M, 16, 16, d.data(), 0, 1, 0);
    portable::digits(x.data(), M, 16, 16, dp.data(), 0, 1, 0);
    compare("digits", "random and edge values", d, dp);
    for (int n : {M, M / 2})
        for (int dir : {1, -1}) {
            FV a = x, b = x;
            ntt(a.data(), n, 16, dir), portable::ntt(b.data(), n, 16, dir);
            compare("ntt",
                    n == M    ? (dir > 0 ? "forward" : "inverse")
                    : dir > 0 ? "forward, half length"
                              : "inverse, half length",
                    a, b);
        }

    KV p[4] = {elements(M), elements(M), elements(M), elements(M)}, f(3 * M), fp(3 * M);
    auto at = [&](int i) { return p[i].data(); };
    polysum({{{at(0), 0}, {at(1), 1}, {0, 0}}, {{at(2), 0}, {at(1), 1}, {0, 0}}}, nullptr);
    polysum({{{at(0), 0}, {at(2), 0}, {at(3), 0}}}, f.data());
    portable::polysum(
        {{{at(0), 0}, {at(1), 1}, {0, 0}}, {{at(2), 0}, {at(1), 1}, {0, 0}}, {{at(0), 0}, {at(2), 0}, {at(3), 0}}},
        fp.data());
    compare("polysum", "three products in two calls", f, fp);
    return differences;
}
