/* One stream of simulated keys and samples of a key check, in floating point, for _rime_earned_tails.py.
   Arguments: format b1 bW bA bB m pk sq R1 R2 blocks samples seed stream. A block has 16 normal keys.
   The value is 10^4 times the squared shift. A line for each key gives its exact mean over samples, then the deviation and the skew on 40,000 samples,
   then the counts of (value - mean) / deviation on fresh samples, under -2 and in steps of 0.2 from there, after 20,000 of them and at the end. */
#include "_rime_earned_sample.h"
#define W 16
typedef float Keys __attribute__((vector_size(4*W)));
typedef struct { Keys gram[128], two[7*512]; double norm[W], mean[W], dev[W], sum[W][2]; uint64_t count[W][60], early[W][60]; } Block;
static double unit(void) { return ((next() >> 11) + 0.5)/(double)(1ull << 53); }
static double normal(void) { double r = sqrt(-2.0*log(unit())); return r*cos(2.0*M_PI*unit()); }
static double lag(const double *p, int j) { double s = 0; for (int a = j; a < 256; a++) s += p[a]*p[a - j]; for (int a = 0; a < j; a++) s -= p[a]*p[256 + a - j]; return s; }
static void value(const Block *b, const Sample *c, float *out) {
    Keys e = {0};
    for (int j = 0; j < 128; j++) e += c->lag[j]*b->gram[j];
    for (int r = 0; r < rows; r++) for (int n = 0; n < places; n += 7) {      /* seven places at once, of which the last ones may repeat */
        const Keys *win[7]; Keys s[7] = {0};
        for (int i = 0; i < 7; i++) win[i] = b->two + 512*r + c->at[places*r + (n + i < places ? n + i : n)] + 1;
        for (int k = 0; k < c->np; k++) for (int i = 0; i < 7; i++) s[i] += win[i][c->plus[k]];
        for (int k = 0; k < c->nm; k++) for (int i = 0; i < 7; i++) s[i] -= win[i][c->minus[k]];
        for (int i = 0; i < 7 && n + i < places; i++) e += s[i]*s[i];
    }
    for (int w = 0; w < W; w++) out[w] = e[w];
}
int main(int argc, char **v) {
    if (argc != 15) return 2;
    double a[14], u = ldexp(1, -40); for (int i = 0; i < 14; i++) a[i] = atof(v[i + 1]);
    double b1 = a[1]*u*1e4, bw = a[2]*u*1e4, ba = a[3]*u*1e4, bb = a[4]*u*1e4, d = bb - ba, w1 = sqrt(a[8]/1048576.0), w2 = sqrt(a[9]/1048576.0);
    int blocks = a[10]; long n = a[11], first = 40000; Block *all = aligned_alloc(64, blocks*sizeof(Block)); Sample c; float e[W];
    memset(all, 0, blocks*sizeof(Block)); filters(a[0], a[5], a[6], a[7]); start(a[12], a[13]);
    for (Block *b = all; b < all + blocks; b++) for (int w = 0; w < W; w++) {
        for (int k = 0; k < 2*rows + 1; k++) {
            double s = k < rows ? w1 : w2, weight = k < rows ? b1 : k == rows ? bw : ba, x[256], f = sqrt(d);
            for (int j = 0; j < 256; j++) x[j] = s*normal();
            for (int j = 0; j < 128; j++) b->gram[j][w] += (float)(weight*lag(x, j)*(j ? 2.0 : 1.0));
            if (k <= rows) continue;
            b->norm[w] += lag(x, 0)/(s*s);
            for (int j = 0; j < 256; j++) { b->two[512*(k - rows - 1) + j][w] = -x[j]*f; b->two[512*(k - rows - 1) + 256 + j][w] = x[j]*f; }
        }
        b->mean[w] = terms*(b->gram[0][w] + d*w2*w2*b->norm[w]*places/256.0);
    }
    for (long s = 0; s < first; s++) {
        sample(&c);
        for (Block *b = all; b < all + blocks; b++) { value(b, &c, e); for (int w = 0; w < W; w++) { double x = e[w] - b->mean[w]; b->sum[w][0] += x*x; b->sum[w][1] += x*x*x; } }
    }
    for (Block *b = all; b < all + blocks; b++) for (int w = 0; w < W; w++) b->dev[w] = sqrt(b->sum[w][0]/first);
    for (long s = 0; s < n; s++) {
        sample(&c);
        for (Block *b = all; b < all + blocks; b++) {
            value(b, &c, e);
            for (int w = 0; w < W; w++) { double z = ((e[w] - b->mean[w])/b->dev[w] + 2.0)*5.0 + 1.0; b->count[w][(int)(z < 0 ? 0 : z > 59 ? 59 : z)]++; }
            if (s + 1 == 20000) memcpy(b->early, b->count, sizeof b->early);
        }
    }
    for (Block *b = all; b < all + blocks; b++) for (int w = 0; w < W; w++) {
        printf("%.17g %.17g %.17g", b->mean[w], b->dev[w], b->sum[w][1]/first/pow(b->dev[w], 3));
        for (int i = 0; i < 120; i++) printf(" %llu", (unsigned long long)(i < 60 ? b->early[w][i] : b->count[w][i - 60]));
        printf("\n");
    }
}
