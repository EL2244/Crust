// g++ -O2 -o many_keys_sim many_keys_sim.cpp
// Expected largest cover probability among 2^k sampled keys at a = 4, h = 4, w = 4, g = 12.
// usage: l q log2(keys) seed
#include <bits/stdc++.h>
using namespace std;
int main(int c, char **v) {
    if (c != 5 || atoi(v[2]) < 0 || atoi(v[3]) < 0 || atoi(v[3]) > 30)
        return fputs("usage: many_keys_sim l q log2(keys) seed\n", stderr), 2;
    int l = atoi(v[1]), q = atoi(v[2]), lu = atoi(v[3]);
    mt19937_64 g(atoi(v[4]));
    int M = 256, W = 256;
    vector<double> P;
    vector<int> cur(q);
    for (int u = 0; u < (1 << lu); u++) {
        int r[256] = {0};
        for (int i = 0; i < q; i++) r[g() & 255]++;
        double p = 0;
        for (int m = 0; m < M; m++) {
            int R = r[m];
            if (!R) continue;
            static double a[256], b[256];
            fill(cur.begin(), cur.begin() + R, 0);
            fill(a, a + W, 0);
            a[0] = 1;
            for (int d = 1; d <= l; d++) {
                fill(b, b + W, 0);
                unsigned long long x = 0;
                for (int i = 0; i < R; i++) {
                    if (!(i & 31)) x = g();
                    int y = cur[i] = (cur[i] * 4 + (x & 3)) & 255;
                    x >>= 2;
                    int s = y >> 2;
                    b[y] = (a[s] + a[s + 64] + a[s + 128] + a[s + 192]) * .25;
                }
                memcpy(a, b, sizeof a);
            }
            for (int i = 0; i < W; i++) p += a[i];
        }
        P.push_back(p / M / 4096);
    }
    for (int k = 0; k <= lu; k += 2) {
        int n = 1 << k;
        double s = 0;
        for (size_t i = 0; i < P.size(); i += n) s += *max_element(P.begin() + i, P.begin() + i + n);
        printf("l%d q%d lgU %d -lg E max %.2f\n", l, q, k, -log2(s / (P.size() / n)));
    }
}
