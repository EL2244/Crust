// g++ -O2 -o layer_sim layer_sim.cpp
// Exact covered-path counts on sampled keys of a folded graph with b opened nodes per layer.
// usage: a W M q samples seed  profile tokens n:b (n layers with b active nodes; first layer is the root, b=1)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
double C(int n, int k) {
    double x = 1;
    for (int i = 0; i < k; i++) x = x * (n - i) / (i + 1);
    return x;
}
int usage() {
    return fputs("usage: layer_sim a W M q samples seed n:b.., with W <= 16384, b <= 4, a b <= 32\n", stderr), 2;
}
int main(int c, char **v) {
    if (c < 8) return usage();
    int a = atoi(v[1]), W = atoi(v[2]);
    double M = atof(v[3]), q = atof(v[4]);
    int ns = atoi(v[5]);
    mt19937_64 g(atoi(v[6]));
    vector<int> b;
    for (int i = 7; i < c; i++) {
        int n, x;
        if (sscanf(v[i], "%d:%d", &n, &x) != 2 || n < 1 || x < 1 || x > 4) return usage();
        while (n--) b.push_back(x);
    }
    if (a < 1 || a > 32 || W < 1 || W > 16384 || ns < 1 || b[0] != 1) return usage();
    for (size_t d = 1; d < b.size(); d++)
        if (a * b[d - 1] > 32 || b[d] > a * b[d - 1]) return usage();
    int D = b.size(), rows = 0;
    double nodes = 0;
    for (int d = 0; d < D; d++) {
        rows += b[d];
        nodes += min(pow(a, d), (double)W);
    }
    double lam = q / M;
    auto lb = [&](int r) {
        return (lgamma(q + 1) - lgamma(r + 1) - lgamma(q - r + 1) - r * log(M) + (q - r) * log1p(-1 / M)) / log(2);
    };
    vector<int> ru;
    vector<double> lg;
    string out;
    double best = -1e9;
    for (int r = 1; r < lam * 3 + 30; r += max(1, r / 5)) {
        if (r > 1 && r < lam * 0.8) continue;
        double sm = 0, sl = 0, s2 = 0, mx = 0;
        for (int t = 0; t < ns; t++) {
            vector<vector<char>> op(D, vector<char>(W, 0));
            for (int i = 0; i < r; i++) {
                vector<int> cur = {0};
                op[0][0] = 1;
                for (int d = 1; d < D; d++) {
                    vector<int> ch;
                    for (int x : cur)
                        for (int e = 0; e < a; e++) ch.push_back((x * a + e) % W);
                    for (int k = 0; k < b[d]; k++) swap(ch[k], ch[k + g() % (ch.size() - k)]);
                    ch.resize(b[d]);
                    for (int x : ch) op[d][x] = 1;
                    cur = ch;
                }
            }
            vector<pair<u64, double>> S = {{0, 1.0}}, N;
            double ls = 0;
            for (int d = 1; d < D; d++) {
                N.clear();
                int B = b[d];
                for (auto &kv : S) {
                    int ch[32], n = 0;
                    for (int k = 0; k < b[d - 1]; k++) {
                        int x = kv.first >> (14 * k) & 16383;
                        for (int e = 0; e < a; e++) {
                            int y = (x * a + e) % W;
                            if (op[d][y]) ch[n++] = y;
                        }
                    }
                    if (n < B) continue;
                    sort(ch, ch + n);
                    int id[4] = {0, 1, 2, 3};
                    while (1) {
                        u64 key = 0;
                        for (int k = 0; k < B; k++) key |= (u64)ch[id[k]] << (14 * k);
                        N.push_back({key, kv.second});
                        int k = B - 1;
                        while (k >= 0 && id[k] == n - B + k) k--;
                        if (k < 0) break;
                        id[k]++;
                        for (int j = k + 1; j < B; j++) id[j] = id[j - 1] + 1;
                    }
                }
                sort(N.begin(), N.end(), [](auto &x, auto &y) { return x.first < y.first; });
                S.clear();
                for (auto &kv : N) {
                    if (!S.empty() && S.back().first == kv.first)
                        S.back().second += kv.second;
                    else
                        S.push_back(kv);
                }
                ls += log2(C(a * b[d - 1], B));
            }
            double p = 0;
            for (auto &kv : S) p += kv.second;
            double l = log2(p) - ls;
            p = exp2(l);
            sm += p;
            sl += l;
            s2 += l * l;
            mx = max(mx, p);
        }
        double mu = sl / ns, var = s2 / ns - mu * mu, m1 = log2(sm / ns), m2 = mu + var * log(2) / 2, m = max(m1, m2);
        ru.push_back(r);
        lg.push_back(m);
        char s[200];
        sprintf(s, " [%d %.1f %.1f sd%.1f top%.2f|%.1f]", r, -m1, -m2, sqrt(var), mx / sm, -(m + lb(r)));
        out += s;
        double t = m + lb(r);
        if (t > best)
            best = t;
        else if (t < best - 7 && r > lam)
            break;
    }
    double tot = 0;
    for (size_t i = (lam > 3 ? 1 : 0); i + 1 < ru.size(); i++)
        for (int r = ru[i]; r < ru[i + 1]; r++)
            tot += exp2(lb(r) + lg[i] + (lg[i + 1] - lg[i]) * (r - ru[i]) / (ru[i + 1] - ru[i]));
    printf("a%d W%d M%.0f q%.0f instrows %d nodes %.0f lgN %.2f bits(+12) %.1f :", a, W, M, q, rows, nodes,
           log2(nodes * M), 12 - log2(tot));
    for (int i = 7; i < c; i++) printf(" %s", v[i]);
    printf("\n   %s\n", out.c_str());
}
