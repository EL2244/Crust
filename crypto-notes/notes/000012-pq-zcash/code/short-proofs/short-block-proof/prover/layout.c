// layout SPONGE NODES: the arrangement of the outer table with the fewest bytes, as log2 of its calls and of a block,
// and the blocks of sponge calls and of nodes
#include "params.h"
#include "outer.h"
extern double pp_cost;
int main(int c, char **a) {
    int S = atoi(a[1]), N = atoi(a[2]), b[4];
    double best = 1e18;
    for (int j = 12; j < 16; j++)
        for (int k = j - 6; k < 12; k++)
            for (int n = 0; n <= (N >> k) + 1; n++) {
                int o = N - (n << k), s = (S + (o > 0 ? o : 0) + (1 << k) - 1) >> k;
                if (s + n > 1 << (j - k) || n < (N >> k) - 1) continue;
                u32 m[64];
                for (int i = 0; i < 1 << (j - k); i++) m[i] = i < s ? 0x1ffffff : i < s + n ? 0xffff : 0;
                pp_init(j, k, m);
                double x = pp_cost + 416 * j;
                if (x < best) best = x, b[0] = j, b[1] = k, b[2] = s, b[3] = n;
            }
    printf("%d,%d,%d,%d\n", b[0], b[1], b[2], b[3]);
}
