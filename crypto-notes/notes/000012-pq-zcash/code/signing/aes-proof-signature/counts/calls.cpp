// Hash calls and times of the reference code of suite P, over 1,000 signatures for each format.
// "cached" is the reference code's own count, which takes the state after a shared first block as given.
// "library" counts what a plain hash library spends, which compresses the first block of every input again.
#include "blake3.h"
static unsigned long inputs = 0; // hash inputs started
static void counted_init(blake3_hasher *s) {
    inputs++;
    blake3_hasher_init(s);
}
#define blake3_hasher_init counted_init
#define main outer_main // for struct Hid, the commitment that hides the key
#include "outer-whole.cpp"
#undef main
#include <chrono>
#include <random>

static std::mt19937_64 rng(1);
static void draw(D &x) {
    for (K &w : x.w) w = rng();
}
static double now() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
template <class F> static double best(int n, F f) {
    double b = 1e9;
    while (n--) {
        double t = now();
        f();
        b = std::min(b, now() - t);
    }
    return b;
}
struct Stat {
    vector<double> v;
    void add(double x) { v.push_back(x); }
    double mean() {
        double s = 0;
        for (double x : v) s += x;
        return s / v.size();
    }
    double median() {
        std::sort(v.begin(), v.end());
        return v[v.size() / 2];
    }
};
// The verifier's count holds three first blocks (leaf, node, root); a library spends one on each input.
static double library() { return nH - 3 + inputs; }

int main(int argc, char **argv) {
    bool times = argc > 1; // any argument: print times in place of counts
    const int runs = 1000;
    fields();
    Rel S = relS();
    D net{}, bid{7}, req{}, seed, noise, m, z, zc;
    for (Par P : {Par{81, 3328, 7, 8, 15, 5, 10, 6, 107, 5}, Par{82, 1024, 6, 8, 20, 5, 0, 9, 98, 5}}) {
        P.init(S);
        D gid = P.gid(S, net);
        Stat sg, vc, vl, ts, tv;
        int ok = 0;
        for (int i = 0; i < runs; i++) {
            u8 pk[32];
            K pw[4];
            Bytes sig;
            draw(seed);
            draw(m);
            draw(noise);
            keygen(S, seed, net, 0, z, zc, pk);
            for (int j = 0; j < 4; j++) pw[j] = pack(pk + 8 * j);
            auto sign1 = [&] { sign(S, P, gid, bid, zc, (u8 *)&z, pk, (u8 *)&m, req, noise, sig); };
            auto verify1 = [&] { return verify(S, P, gid, pw, (u8 *)&m, sig); };
            nH = 0;
            sign1();
            sg.add(nH);
            nH = inputs = 0;
            ok += verify1();
            vc.add(nH);
            vl.add(library());
            if (times) {
                ts.add(1e3 * best(3, sign1));
                tv.add(1e3 * best(3, verify1));
            }
        }
        if (times)
            printf("format %d: sign ms mean %.2f median %.2f; verify ms mean %.3f median %.3f\n", P.fmt, ts.mean(),
                   ts.median(), tv.mean(), tv.median());
        else
            printf(
                "format %d: %d bytes, accepted %d/%d; sign cached mean %.0f; verify cached mean %.2f median %.0f, library mean %.2f median %.0f\n",
                P.fmt, P.len, ok, runs, sg.mean(), vc.mean(), vc.median(), vl.mean(), vl.median());
    }
    if (times) return 0;
    for (Par P : {Par{83, 3072, 7, 16, 17, 6, 10, 2, 113, 7}, Par{84, 1536, 6, 16, 20, 6, 0, 1, 110, 7}}) {
        Hid H(relP5(), P, net);
        Stat vc, vl, outer;
        int ok = 0;
        for (int i = 0; i < runs; i++) {
            D sigma, om{}, rest{}, w;
            vector<K> u, c;
            Bytes sig;
            draw(seed);
            draw(m);
            draw(noise);
            draw(sigma);
            H.sign(seed, 0, bid, m, sigma, om, rest, noise, u, c, w, sig);
            nH = 0;
            ok += H.check(m, u, c, w, sig);
            u64 all = nH;
            auto mu = H.mu(u);
            nH = inputs = 0;
            verify(H.R, H.P, H.gid, &c[0], (u8 *)&m, sig, &mu[0]);
            vc.add(nH);
            vl.add(library());
            outer.add(all - nH);
        }
        printf(
            "format %d: %d bytes and 240 for the commitment, accepted %d/%d; verify cached mean %.2f median %.0f, library mean %.2f median %.0f; commitment %.0f more\n",
            P.fmt, H.P.len, ok, runs, vc.mean(), vc.median(), vl.mean(), vl.median(), outer.mean());
    }
}
