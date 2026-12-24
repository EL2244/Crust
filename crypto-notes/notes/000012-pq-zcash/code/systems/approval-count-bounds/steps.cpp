// steps.cpp: times what the page prices in steps, on one core: the permutation of H, an approval proof, and a simulated reply.
// The simulator is that of Lemma 2. In wire form its reply is the port among uniform bytes, so it draws the reply and the
// challenges, unpacks the reply as Check does, and reads off the three digests, at which the reduction programs the oracle.
#include "fast_check.h"
#include <algorithm>
#include <chrono>
#include <cmath>

static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static double median(vector<double> v) { std::sort(v.begin(), v.end()); return v[v.size() / 2]; }
static u64 state = 88172645463325252ull;
static void draw(u8 *p, size_t n) {                        // xorshift64*: the reduction's coins
    for (size_t i = 0; i < n; i += 8) {
        state ^= state >> 12, state ^= state << 25, state ^= state >> 27;
        u64 x = state * 0x2545F4914F6CDD1Dull;
        memcpy(p + i, &x, std::min<size_t>(8, n - i));
    }
}

static void simulate(const PQ &P, const CK &check, const u8 *m, u32 g, const u8 *port, Rec &rc, Bytes &body) {
    stm(m, g, rc);
    body.resize(P.len), draw(&body[0], P.len), memcpy(&body[32], port, P.port);
    F(i, 3) rc.co[i].resize(P.cl(i)), draw(&rc.co[i][0], P.cl(i)), memset(rc.d[i], 0, 64);
    check(rc, body);                                       // fills the messages and subroots, then stops at the first digest
    u8 digest[64], words[128];
    int second = ((2 * P.eta * (P.d + 1) + 15) & ~15) + (16 * 34 + 64) * P.s - 16;
    ht(TRT, port, P.port, XB[2], 64 * P.S, digest);
    F(i, 3) {
        if (i == 0) chain(rc, 0, &body[0], digest, 64, words);
        else chain(rc, i, 0, XB[i - 1], i == 1 ? second : 16 * P.A, words);
        last(rc, i, 0, words, digest), memcpy(words, digest, 64), memcpy(rc.d[i], digest, P.dw);
        gpre(P, rc, i);                                    // the inner calls of the query to be programmed
        draw(rc.lk, 32);
    }
}

int main() {
    init();
    Rel R = relAes(3, 7, 2112);
    PQ P{64, 4, 37, 5, 26, 4, 60};
    u8 pid[64] = "toy pid", matrix[144];
    GO("hm", pid, 32, 3).at(0, matrix, 144), P.init(R, pid, matrix);
    CK check(P);

    vector<double> t;
    KV s[25] = {};
    F(r, 21) { double a = now(); F(i, 100000) kpv(s); t.push_back((now() - a) / (100000. * KW)); }
    printf("permutation, %d at a time: %.1f ns\n", (int)KW, 1e9 * median(t) + 0 * (s[0][0] & 1));
    u64 one[25] = {};
    t.clear();
    F(r, 21) { double a = now(); F(i, 100000) kp12(one); t.push_back((now() - a) / 100000.); }
    printf("permutation, one at a time: %.1f ns\n", 1e9 * median(t) + 0 * (one[0] & 1));

    const int n = 101;
    vector<double> prove, verify, fake;
    int passed = 0, wrong = 0; u64 calls = 0;
    F(i, n) {
        In in; draw((u8 *)&in, sizeof in), in.g &= 15;
        Bytes stub, body; Rec rc, sim;
        double a = now(); Prove(P, in, stub, body);
        double b = now(); bool ok = Derive(P, in.m, in.g, &stub[0], rc) && check(rc, body);
        double c = now(); u8 port[112]; draw(port, P.port);  // any port: the simulator holds no key
        simulate(P, check, in.m, in.g, port, sim, body);
        double d = now();
        prove.push_back(b - a), verify.push_back(c - b), fake.push_back(d - c);
        nP = 0, passed += ok && Check(P, sim, body), calls = nP;
        body[32] ^= 1, wrong += Check(P, sim, body);
    }
    printf("approval proof: %.2f ms\nDerive and Check: %.3f ms\nsimulated reply: %.3f ms\n", 1e3 * median(prove), 1e3 * median(verify), 1e3 * median(fake));
    printf("simulated replies that pass the reference Check: %d of %d, in %d calls; with another port: %d\n", passed, n, (int)calls, wrong);
}
