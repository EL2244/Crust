// Tests and times of d87.h. d87 test ROUNDS | vectors | time
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
#include "d87.h"
static Oracle test_oracle; static u64 counter;
static void rnd(void *o, int n) { counter++; xof(&test_oracle, o, n, &counter, 8); }
static void seed(u8 *mu) { rnd(mu, 32); mu[30] &= 127; mu[31] = 0; }
static void hex(const char *name, const u8 *b, int n) { printf("%s ", name); while (n--) printf("%02x", *b++); puts(""); }
static void digest(const char *name, const void *b, int n) { u8 h[32]; xof(&test_oracle, h, 32, b, n); hex(name, h, 32); }
static Key k, k2; static Table x; static u8 name[48], name2[48], ek[EK], mu[32], ad[32], c[CT], c2[CT], d[16], mu2[32];

static void new_address(void) { rnd(name, 16); d87_tag(name, &k); d87_table(&x, name); d87_addr(ek, &k, &x, name); }

static int rounding(void) { // cp and dp against division, for every residue and the extreme rounding words
    int bad = 0, Bs[3] = {BK, BU, BV};
    for (int h = 0; h < 3; h++) {
        int B = Bs[h];
        for (i32 y = 0; y < Q; y++) { V j = {0, 1, (1 << B) - 1, (1 << B) - 2, y & ((1 << B) - 1)}, u = cp(all(B), all(y), j); for (int i = 0; i < 5; i++) bad += u[i] != (((i64)y << B) + j[i]) / Q; }
        for (i32 u = 0; u < 1 << B; u++) bad += dp(all(B), all(u))[0] != (i64)(2 * u + 1) * Q >> (B + 1);
    }
    return bad;
}
static int test(int rounds) { // 1 if a result is wrong
    int bad = rounding();
    printf("ciphertext %d bytes, vector b %d bytes\nrounding and lifting against division: %d differences\n", CT, EK, bad);
    int ok = 0, forged[7] = {0}, tries = 0, nonzero = 0; double noise = 0, err = 0, worst = 0; u8 dt[32];
    for (int t = 0; t < rounds; t++) {
        if (t % 20 == 0) { rnd(dt, 32); d87_key(&k, dt); rnd(dt, 32); d87_key(&k2, dt); }
        new_address(); seed(mu); rnd(ad, 32); d87_enc(c, name, ek, mu, ad);
        ok += d87_dec(d, mu2, &k, c, ad) && !memcmp(d, name, 16) && !memcmp(mu, mu2, 32);
        i32 z[N], w[N]; double top[4] = {0}; phase(z, &k, c); encode(w, mu);
        for (int i = 0; i < N; i++) {
            double e = (w[i] ? Q / 2. - abs(z[i]) : abs(z[i])) / Q; noise += e * e;
            for (int j = 0; j < 4; j++) if (e > top[j]) { double s = top[j]; top[j] = e; e = s; }
        }
        worst = fmax(worst, top[0] + top[1] + top[2] + top[3]);
        if (t % 10) continue;
        { static Table zero; List y; i32 j[LEN + 1]; unrounded(y, j, &k, &zero, name); for (int p = 0; p < N; p++) for (int i = 0; i < 7; i++) err += pow(center(y[p])[i], 2); }
#define TRY(i, key) forged[i] += d87_dec(d, mu2, key, c2, ad); for (int j = 0; j < 16; j++) nonzero += d[j] | mu2[j] | mu2[16 + j]
        tries++; rnd(name2, 16); d87_tag(name2, &k);
        memcpy(c2, c, CT); TRY(0, &k2);                                                            // another wallet
        c2[(i64)t * CT / rounds] ^= 1 << t / 10 % 8; TRY(1, &k);                                   // one bit changed, in u, v or x
        memcpy(c2, c, CT); for (int i = 0; i < 16; i++) c2[CT - 16 + i] ^= name[i] ^ name2[i]; TRY(2, &k); // moved to another address
        d87_enc(c2, name2, ek, mu, ad); TRY(3, &k);                                                // the name of one address with the vector of another
        ek[5] ^= 1; d87_enc(c2, name, ek, mu, ad); ek[5] ^= 1; TRY(4, &k);                         // an altered vector
        name[20] ^= 1; d87_enc(c2, name, ek, mu, ad); name[20] ^= 1; TRY(5, &k);                   // a wrong tag
        memcpy(c2, c, CT); ad[0] ^= 1; TRY(6, &k);                                                 // another label
    }
    printf("round trips %d of %d\nnoise of decryption: deviation %.4f q, largest sum of four %.3f q\naddress error f: deviation %.0f\n", ok, rounds, sqrt(noise / rounds / N), worst, sqrt(err / tries / LEN));
    printf("accepted, of %d tries in each of seven classes of forgery:", tries); for (int i = 0; i < 7; i++) printf(" %d", forged[i]), bad += forged[i];
    printf("\nnon-zero outputs on rejection: %d\n", nonzero);
    int refused = 0; for (int i = 247; i < 256; i++) { seed(mu); mu[i / 8] |= 1 << i % 8; refused += !d87_enc(c, name, ek, mu, ad); }
    printf("seeds with one of the nine high bits set: %d of 9 refused\n", refused);
    static u32 w[NG + 96]; static i32 e[NG]; double s2 = 0, s4 = 0;
    for (int t = 0; t < 200; t++) { rnd(w, sizeof w); sample(e, w); for (int i = 0; i < NG; i++) s2 += pow(e[i], 2), s4 += pow(e[i], 4); }
    s2 /= 200. * NG; printf("sampler: variance %.1f, kurtosis %.2f\n", s2, s4 / 200 / NG / s2 / s2);
    return bad || ok != rounds || nonzero || refused != 9;
}
static void vectors(void) { // inputs are constant bytes, and sg is given
    hex("tab", P.tab, 32); hex("id", P.id, 32); printf("Tu0 %d %d %d\nTv255 %d\n", P.T[0][0], P.T[1][0], P.T[0][1], P.T[255][7]);
    for (int i = 1; i < 256; i += 0x90) {
        memset(k.sd, i, 32); memset(name, i + 1, 16); memset(name + 16, i + 2, 32); memset(mu, i + 3, 32); mu[30] &= 127; mu[31] = 0; memset(ad, i + 4, 32);
        d87_expand(&k); d87_table(&x, name); d87_addr(ek, &k, &x, name); d87_enc(c, name, ek, mu, ad);
        hex("sd", k.sd, 32); hex("d", name, 16); hex("sg", name + 16, 32); hex("mu", mu, 32); hex("ad", ad, 32); hex("ek", ek, EK); hex("c", c, CT);
        for (int j = 0; j < 3; j++) { // Dec's inner values on zeros, on ones and on the start of ek
            if (j < 2) memset(c2, -j, CT); else memcpy(c2, ek, CT);
            memcpy(name2, name, 48); int ok = trial(name2, mu2, &k, c2, ad, 0);
            printf("dec.%d %d ", j, ok); for (int l = 0; l < 16; l++) printf("%02x", name2[l]); hex("", mu2, 32);
        }
    }
    memset(ad, 7, 32); d87_key(&k, ad); memset(name, 8, 16); d87_tag(name, &k); hex("dt", k.dt, 32); hex("dt.sd", k.sd, 32); hex("dt.d", name, 16); hex("dt.sg", name + 16, 32);
    static u32 w[NG + 96]; static i32 e[NG]; // forced escapes: 14, 609 and all of them; then pool words on and beside table entries
    int step[3] = {2305, 53, 1};
    for (int h = 0; h < 4; h++) {
        xof(&test_oracle, w, sizeof w, "smp", 3);
        for (int i = 0; i < NG; i += step[h % 3]) w[i] |= ~1u;
        if (h == 3) for (int j = 0; j < JJ; j++) for (int l = 0; l < 3; l++) { u64 y = 2 * (u64)(C2[19 * j + 9][l] - (l == 2 && j % 2)); memcpy(w + NG + 32 * l + 2 * j, &y, 8); }
        printf("smp.%d", h); digest("", e, (sample(e, w), sizeof e));
    }
    for (int m = 3; m < 9; m += 2) { i32 l[N]; for (int i = 0; i < N; i++) l[i] = (i * i * i / 11 + i / 3) % m - m / 2; decode(mu, l); printf("decode.%d", m); hex("", mu, 32); }
    for (int s = -1; s < 2; s += 2) { i32 l[N]; for (int i = 0; i < N; i++) l[i] = s * (Q - (i * i * 7 % 5 == 0) - 2 * Q * (i == 200)); decode(mu, l); printf("decode.q%d", s); hex("", mu, 32); }
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec / 1e3; }
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : 1; }
static void times(void) { // medians of 501 calls
    const char *what[7] = {"Dec, valid", "Dec, filler", "Enc", "Addr", "X", "sampler", "key"}; static double t[7][501]; static u32 w[NG + 96]; static i32 e[NG];
    rnd(ad, 32); d87_key(&k, ad); new_address(); seed(mu); d87_enc(c, name, ek, mu, ad); rnd(c2, CT); rnd(w, sizeof w); u8 out[EK];
    for (int r = 0; r < 501; r++) for (int h = 0; h < 7; h++) {
        double s = now();
        if (h < 2) d87_dec(d, mu2, &k, h ? c2 : c, ad); else if (h == 2) d87_enc(out, name, ek, mu, ad);
        else if (h == 3) d87_table(&x, name), d87_addr(out, &k, &x, name); else if (h == 4) d87_table(&x, name);
        else if (h == 5) sample(e, w); else d87_key(&k2, ad);
        __asm__ volatile("" ::"r"(out), "r"(e), "r"(d) : "memory");
        t[h][r] = now() - s;
    }
    for (int h = 0; h < 7; h++) { qsort(t[h], 501, 8, less); printf("%s %.0f us%s", what[h], t[h][250], h < 6 ? "; " : "\n"); }
}
int main(int argc, char **argv) {
    d87_init(); test_oracle = oracle("pq shielded test/test", 0);
    if (argc == 3 && !strcmp(argv[1], "test") && atoi(argv[2]) > 0) return test(atoi(argv[2]));
    if (argc == 2 && !strcmp(argv[1], "vectors")) vectors(); else if (argc == 2 && !strcmp(argv[1], "time")) times();
    else return fputs("usage: d87 test ROUNDS | vectors | time\n", stderr), 2;
}
