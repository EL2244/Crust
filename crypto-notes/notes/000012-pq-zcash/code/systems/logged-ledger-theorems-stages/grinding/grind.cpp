// grind.cpp: time that a merge proof spends on grinding, with the prover's own search (chain/node/engine/oracle.h), on
// one core. It times the search at 16 to 24 bits, and gives the mean cost of the four-slot proof's rounds under other
// grinding bits.
#include "field.h"
#include "oracle.h"
#include <chrono>
#include <cmath>
#include <vector>

static double seconds() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

int main() {
    double calls = 0, time = 0;
    for (int bits : {16, 20, 22, 24}) {
        int runs = std::max(40, 1 << (27 - bits));
        double n = 0, t = seconds();
        for (int r = 0; r < runs; r++) {
            u8 query[104] = {};
            memcpy(query, &r, 4), query[4] = bits;
            u64 m[16];
            gin(0, query, sizeof query, m);
            n += grind(m, (1ULL << bits) - 1, 1ULL << 32) + 1;
        }
        t = seconds() - t, calls += n, time += t;
        printf("%d bits: %d searches, mean nonce 2^%.2f, %.1f ms a search, %.1f ns a call\n", bits, runs,
               log2(n / runs), 1e3 * t / runs, 1e9 * t / n);
    }
    double call = time / calls;
    auto cost = [&](int b1, int b2) {
        double n = exp2(b1) + exp2(b2);
        for (int b : {14, 14, 14, 9, 18, 17}) n += exp2(b);
        return n * call;
    };
    printf("four slots, all rounds at 10, 20, 14, 14, 14, 9, 18, 17 bits: %.0f ms\n", 1e3 * cost(10, 20));
    for (auto [b1, b2] : std::vector<std::pair<int, int>>{{10, 22}, {14, 22}, {16, 24}, {18, 26}})
        printf("b1 = %d, b2 = %d: %.0f ms more\n", b1, b2, 1e3 * (cost(b1, b2) - cost(10, 20)));
}
