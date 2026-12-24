/* Samples of a key check for _rime_earned_tails.c and _rime_earned_whole.c: a challenge c' that passes both filters, and a set of m places in each scored row. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint64_t s0, s1;
static uint64_t next(void) { uint64_t a = s0, b = s1; s0 = b; a ^= a << 23; s1 = a ^ b ^ (a >> 17) ^ (b >> 26); return s1 + b; }
static int below(uint64_t n) { return ((next() >> 32)*n) >> 32; }
static void start(uint64_t seed, uint64_t stream) { s0 = seed*1000003 + stream*7919 + 1; s1 = 0x9e3779b97f4a7c15ull ^ stream; for (int i = 0; i < 50; i++) next(); }
static int rows, terms, places, squares;      /* scored rows, terms of c', places in a row, and the bound on the squares of the autocorrelation */
static float peak, roots[256][256];           /* the bound on the squared spectrum, and cosines and sines */
typedef struct { int plus[64], minus[64], np, nm, at[7*64]; float lag[128]; } Sample;
static void filters(int format, int m, double pk, int sq) {
    rows = format == 65 ? 5 : 7; terms = format == 65 ? 48 : 59; places = m; squares = sq; peak = pk/256.0 - 1.0/256.0;
    for (int i = 0; i < 256; i++) for (int t = 0; t < 128; t++) { double x = M_PI*(i*(2*t + 1))/256.0; roots[i][t] = cos(x); roots[i][128 + t] = sin(x); }
}
typedef int16_t Lags __attribute__((vector_size(64), aligned(2)));
typedef float Spec __attribute__((vector_size(64), aligned(4)));
static void sample(Sample *out) {
    for (;;) {
        int8_t c[256] = {0}; int16_t back[512] = {0}, a[128]; int at[65], n = 0, sq = 0; Lags g[4] = {0}; Spec s[16] = {0}; float top = 0;
        for (int i = 255 - terms; i < 255; i++) { int x = below(i + 1); c[1 + i] = c[1 + x]; c[1 + x] = next() >> 63 ? 1 : -1; }
        for (int i = 0; i < 256; i++) { at[n] = i; n += c[i] != 0; }
        for (int k = 0; k < n; k++) { back[255 - at[k]] = c[at[k]]; back[511 - at[k]] = -c[at[k]]; }
        for (int k = 0; k < n; k++) for (int j = 0; j < 4; j++) g[j] += ((Lags *)(back + 255 - at[k]))[j]*(int16_t)c[at[k]];
        memcpy(a, g, sizeof a);
        for (int j = 1; j < 128; j++) sq += a[j]*a[j];
        if (sq > squares) continue;
        for (int k = 0; k < n; k++) for (int t = 0; t < 16; t++) s[t] += (float)c[at[k]]*((Spec *)roots[at[k]])[t];
        for (int t = 0; t < 8; t++) { s[t] = s[t]*s[t] + s[8 + t]*s[8 + t]; for (int i = 0; i < 16; i++) top = s[t][i] > top ? s[t][i] : top; }
        if (top > peak) continue;
        out->np = out->nm = 0;
        for (int k = 0; k < n; k++) if (c[at[k]] > 0) out->plus[out->np++] = 255 - at[k]; else out->minus[out->nm++] = 255 - at[k];
        for (int j = 0; j < 128; j++) out->lag[j] = a[j];
        break;
    }
    for (int r = 0; r < rows; r++) {
        char taken[256] = {0};
        for (int n = 0; n < places; n++) { int i = 256 - places + n, x = below(i + 1), p = taken[x] ? i : x; taken[p] = 1; out->at[places*r + n] = p; }
    }
}
