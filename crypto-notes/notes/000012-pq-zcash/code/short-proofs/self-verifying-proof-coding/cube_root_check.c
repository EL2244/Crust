// gcc -O2 -fopenmp -w cube_root_check.c -o cube_root_check ; ./cube_root_check M n A
// The two inequalities in the averaging proof of the cube-root count, on all pairs (u,v) over GF(2^M), degree <= D = 1,
// n points, up to codewords, scalings and u -> u+cv, with one agreement set S_z for each bad coin z: a share eta =
// (A/n)^3 - D/n or more of the triples of bad coins has over D common points; for a != b at most n - |S_a & S_b| coins
// c make such a triple.
#include <stdio.h>
#include <stdlib.h>
int M, q, n, A, mu[16][16], iv[16];
typedef unsigned char B;
B(*L)[4];
int dg(int w, int x) { return x < 2 ? 0 : w >> M * (x - 2) & q - 1; }
int sc(int w, int c) {
    int r = 0;
    for (int x = 2; x < n; x++) r |= mu[c][dg(w, x)] << M * (x - 2);
    return r;
}
int agr(int w, int a, int b) {
    int s = mu[dg(w, a) ^ dg(w, b)][iv[a ^ b]], m = 0;
    for (int x = 0; x < n; x++) m |= (dg(w, x) == (dg(w, a) ^ mu[s][x ^ a])) << x;
    return m;
}
int main(int c, char **v) {
    if (c == 4) M = atoi(v[1]), n = atoi(v[2]), A = atoi(v[3]);
    if (M < 2 || M > 4 || n < 3 || n > 8 || n > 1 << M || A < 2 || A > n) {
        fputs("usage: cube_root_check M n A, with 2 <= M <= 4 and 3 <= n <= min(8, 2^M)\n", stderr);
        return 1;
    }
    q = 1 << M;
    for (int a = 0; a < q; a++)
        for (int b = 0; b < q; b++) {
            int r = 0;
            for (int i = 0; i < M; i++)
                if (b >> i & 1) r ^= a << i;
            for (int i = 2 * M; i >= M; i--)
                if (r >> i & 1) r ^= (q | 3) << i - M;
            mu[a][b] = r;
            if (r == 1) iv[a] = b;
        }
    int N = 1 << M * (n - 2);
    L = calloc(N, 4);
    if (!L) abort();
    for (int w = 0; w < N; w++) {
        int k = 0;
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++) {
                int m = agr(w, a, b);
                if (__builtin_popcount(m) >= A && (m & (2 << b) - 1) == (1 << a | 1 << b)) {
                    if (k > 2) abort();
                    L[w][k++] = m;
                }
            }
    }
    long h = 0, f1 = 0, f2 = 0, np = 0;
#pragma omp parallel for schedule(dynamic, 64) reduction(+ : h, f1, f2, np)
    for (int y = 1; y < N; y++) {
        int p = (31 - __builtin_clz(y)) / M;
        if (y >> M * p != 1) continue;
        B ft[256];
        for (int m = 0; m < 1 << n; m++) {
            int a = __builtin_ctz(m | 256), b = __builtin_ctz(m & m - 1 | 256);
            ft[m] = b >= n || (agr(y, a, b) & m) == m;
        }
        int zv[16];
        for (int z = 0; z < q; z++) zv[z] = sc(y, z);
        for (int t = -1; t < n - 3; t++)
            for (int r = 0; r < (t < 0 ? 1 : 1 << M * t); r++) {
                int e = t < 0 ? 0 : r | 1 << M * t, u = (e & (1 << M * p) - 1) | e >> M * p << M * (p + 1), S[16],
                    k = 0;
                np++;
                for (int z = 0; z < q; z++) {
                    B *l = L[u ^ zv[z]];
                    for (int i = 0; l[i]; i++)
                        if (!ft[l[i]]) {
                            S[k++] = l[i];
                            break;
                        }
                }
                if (k < 2) continue;
                h++;
                long T = 0;
                for (int a = 0; a < k; a++)
                    for (int b = 0; b < k; b++) {
                        int s = 0;
                        for (int d = 0; d < k; d++) s += __builtin_popcount(S[a] & S[b] & S[d]) > 1;
                        T += s;
                        if (a != b && s > n - __builtin_popcount(S[a] & S[b])) f2++;
                    }
                if (T * n * n * n < (long)(A * A * A - n * n) * k * k * k) f1++;
            }
    }
    printf(
        "GF(%d) n %d D 1 A %d, eta n^3 %d: pairs %ld, with two or more bad coins %ld; violations: share %ld, line %ld\n",
        q, n, A, A * A * A - n * n, np, h, f1, f2);
}
