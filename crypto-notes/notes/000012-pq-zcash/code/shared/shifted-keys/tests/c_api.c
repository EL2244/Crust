/* Draws, signs and verifies one row through the C interface. */
#include "shifted_keys.h"
#include <stdio.h>
#include <string.h>
int main(void) {
    static uint8_t chain[32], seed[32] = {1}, ex[SK_EXPORT], q[164] = {1}, key[SK_KEY], rep[4704], kd[32], mu[64];
    static int32_t a[8 * 7 * 256], h[2048], t1[2048], r[1792], e[2048];
    const sk_params_t *p = sk_params(1, 1, chain);
    sk_export(p, seed, ex); sk_matrix(p, 0, a);
    int ok = sk_draw(p, ex, q, sizeof q, key, 0, h, t1, r, e) && sk_reply(p, seed, q + 1, q, sizeof q, rep) == SK_SIG;
    sk_kd(p, 0, key, kd); sk_mu(p, kd, q + 132, 0, 0, mu);
    ok = ok && !memcmp(kd, q + 100, 32) && sk_verify(p, key, mu, rep, 0, 0, 0, 0);
    for (int k = 0; k < 8; k++) {  /* the link equation at coefficient 0 */
        long long s = 2048LL * h[256 * k] - 8192LL * t1[256 * k] - e[256 * k];
        for (int j = 0; j < 7; j++) for (int i = 0; i < 256; i++) s += (i ? -1LL : 1LL) * a[(7 * k + j) * 256 + i] * r[256 * j + (256 - i) % 256];
        ok = ok && s % 8380417 == 0;
    }
    mu[0] ^= 1; ok = ok && !sk_verify(p, key, mu, rep, 0, 0, 0, 0);
    puts(ok ? "C interface: ok" : "C interface: FAILED"); return !ok;
}
