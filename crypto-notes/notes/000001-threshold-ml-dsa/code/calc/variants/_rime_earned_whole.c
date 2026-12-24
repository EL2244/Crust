/* The values of a key check for given keys on one stream of samples, for rime_earned_whole_checks.py.
   Arguments: format m pk sq blocks samples seed stream file. A block has 32 keys. For each block the file holds 129 rows of 32 floats and then the scored rows Y in 16 bits.
   The value is row 0, plus lag j of c' times row j for j from 1 to 127, plus row 128 times the squares of c' Y on the places.
   A line for each key counts the values under 1, from 1 to 2 and so on, and from 1,407 on. */
#include "_rime_earned_sample.h"
#define W 32
#define BATCH 40
#define BINS 1408
typedef int16_t Short __attribute__((vector_size(2*W)));
typedef int16_t Half __attribute__((vector_size(W)));
typedef float Keys __attribute__((vector_size(2*W)));
typedef union { Short all; Half half[2]; } Sum;
typedef struct { Keys gram[129][2]; Short two[7*512]; uint32_t count[W][BINS]; } Block;
int main(int argc, char **v) {
    if (argc != 10) return 2;
    int blocks = atoi(v[5]); long n = atol(v[6]); Block *all = aligned_alloc(64, blocks*sizeof(Block)); FILE *f = fopen(v[9], "rb"); static Sample c[BATCH]; static Keys q[BATCH][2];
    if (blocks < 1 || !all) { fputs("bad blocks or no memory\n", stderr); return 2; } memset(all, 0, blocks*sizeof(Block)); filters(atoi(v[1]), atoi(v[2]), atof(v[3]), atoi(v[4])); start(atol(v[7]), atol(v[8]));
    if (!f || n % BATCH) return 2;
    for (Block *b = all; b < all + blocks; b++) {
        if (fread(b->gram, sizeof b->gram, 1, f) != 1) return 2;
        for (int r = 0; r < rows; r++) {
            if (fread(b->two + 512*r + 256, sizeof(Short), 256, f) != 256) return 2;
            for (int j = 0; j < 256; j++) b->two[512*r + j] = -b->two[512*r + 256 + j];
        }
    }
    for (long done = 0; done < n; done += BATCH) {
        for (int s = 0; s < BATCH; s++) sample(c + s);
        for (Block *b = all; b < all + blocks; b++) {
            memset(q, 0, sizeof q);
            for (int r = 0; r < rows; r++) for (int s = 0; s < BATCH; s++) for (int p = 0; p < places; p += 7) {      /* seven places at once, of which the last ones may repeat */
                const Short *win[7]; Sum x[7] = {0};
                for (int i = 0; i < 7; i++) win[i] = b->two + 512*r + c[s].at[places*r + (p + i < places ? p + i : p)] + 1;
                for (int k = 0; k < c[s].np; k++) for (int i = 0; i < 7; i++) x[i].all += win[i][c[s].plus[k]];
                for (int k = 0; k < c[s].nm; k++) for (int i = 0; i < 7; i++) x[i].all -= win[i][c[s].minus[k]];
                for (int i = 0; i < 7 && p + i < places; i++) for (int h = 0; h < 2; h++) { Keys y = __builtin_convertvector(x[i].half[h], Keys); q[s][h] += y*y; }
            }
            for (int s = 0; s < BATCH; s++) for (int h = 0; h < 2; h++) {
                Keys e = {0};
                for (int j = 1; j < 128; j++) e += c[s].lag[j]*b->gram[j][h];
                e += b->gram[0][h] + b->gram[128][h]*q[s][h];
                for (int w = 0; w < W/2; w++) b->count[W/2*h + w][(int)(e[w] < 0 ? 0 : e[w] > BINS - 1 ? BINS - 1 : e[w])]++;
            }
        }
    }
    for (Block *b = all; b < all + blocks; b++) for (int w = 0; w < W; w++) { for (int i = 0; i < BINS; i++) printf("%u ", b->count[w][i]); printf("\n"); }
}
