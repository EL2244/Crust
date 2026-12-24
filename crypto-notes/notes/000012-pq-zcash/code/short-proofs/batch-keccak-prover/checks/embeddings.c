// all embeddings of F2^4 in GF(256) with sum 1
#include "field.h"
int main() {
    f_init();
    long tot = 0, r3 = 0;
    for (int a = 1; a < 256; a++)
        for (int b = a + 1; b < 256; b++)
            for (int c = b + 1; c < 256; c++) {
                int d = 1 ^ a ^ b ^ c;
                if (d <= c) continue;
                u8 v[4] = {a, b, c, d}, p[10];
                int n = 0;
                for (int i = 0; i < 4; i++)
                    for (int j = i + 1; j < 4; j++) p[n++] = GM[v[i]][v[j]];
                int r = rank8(p, 6);
                if (r > 4) continue;
                for (int i = 0; i < 4; i++) p[n++] = GM[v[i]][v[i]];
                if (rank8(p, 10) != r + 4) continue;
                tot++;
                r3 += r < 4;
            }
    printf("embeddings %ld, cross rank<4: %ld; chosen v=%d,%d,%d,%d\n", tot, r3, rv[0], rv[1], rv[2], rv[3]);
}
