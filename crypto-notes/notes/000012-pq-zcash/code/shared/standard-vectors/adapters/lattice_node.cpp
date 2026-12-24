// The design shares one matrix seed among all keys. Here the seed of each case is loaded in its place. Signing and
// verification start from mu, since the design fixes the context string and the length of the message.
#include <cmath>
#include <cstdint>
#include <cstring>
#include <initializer_list>
typedef uint64_t u64;
typedef int64_t i64;
#include "../../../systems/lattice-node-design/node/mldsa.h"
// The signer's one call on 114 bytes computes mu.
static const ml::u8 *given_mu;
static void xof_or_mu(int b, const ml::u8 *x, size_t n, ml::u8 *o, size_t m) {
    n == 114 ? (void)memcpy(o, given_mu, 64) : ml::xof(b, x, n, o, m);
}
#define xof xof_or_mu
#include "../../../systems/lattice-node-design/node/stock_signer.h"
#undef xof
#include "lines.h"
using namespace sk;

static void from_seed(Key &k, const u8 *xi) {
    u8 in[34], rho[32];
    memcpy(in, xi, 32), in[32] = KK, in[33] = LL;
    xof(256, in, 34, rho, 32), init(rho), keygen(k, xi);
}
// skDecode
static void from_bytes(Key &k, const u8 *b) {
    init(b), memcpy(k.K, b + 32, 32);
    upb(k.s1[0], b + 128, 1792, 3), upb(k.s2[0], b + 800, 2048, 3), upb(k.t0[0], b + 1568, 2048, 13);
    for (int i = 0; i < 1792; i++) k.s1[0][i] = 2 - k.s1[0][i];
    for (int i = 0; i < 2048; i++) k.s2[0][i] = 2 - k.s2[0][i], k.t0[0][i] = 4096 - k.t0[0][i];
}

int main() {
    static Key k;
    static Sig s;
    static i32 w1[8][256];
    static i64 v[8][256];
    u8 pk[PKB], sig[SGB], ct[64];
    while (request()) {
        if (named(0, "dsa-keygen")) {
            from_seed(k, field[2].bytes), pkenc(pk, k), reply(pk, PKB, "\n");
        } else if (named(0, "dsa-sign")) {
            named(2, "seed") ? from_seed(k, field[3].bytes) : from_bytes(k, field[3].bytes);
            given_mu = field[5].bytes;
            ssign(sig, k, given_mu, field[7].bytes) ? reply(sig, SGB, "\n") : (void)puts("reject");
        } else {
            init(field[2].bytes), upb(k.t1[0], field[2].bytes + 32, 2048, 10);
            bool ok = sdec(s, field[6].bytes) && (sib(s.c, s.ct), vfy(k.t1, s, w1, v));
            if (ok) chal(ct, field[4].bytes, w1);
            printf("%d\n", ok && !memcmp(ct, s.ct, 64));
        }
    }
}
