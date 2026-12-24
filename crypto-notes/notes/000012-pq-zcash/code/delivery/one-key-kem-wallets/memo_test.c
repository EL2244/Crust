// "v" prints the vector of memo_reference.py. Otherwise: payments to each account, and kinds of entry that all readers
// must refuse.
#include "memo_common.h"
static void hx(const char *s, const void *p, int n) {
    printf("%s ", s);
    for (int i = 0; i < n; i++) printf("%02x", ((u8 *)p)[i]);
    puts("");
}
int main(int n, char **av) {
    memo_init(1, byte(7));
    static Wallet w, other;
    static Pay b, c;
    if (n > 1 && *av[1] == 'v') {
        static Account p;
        account(w.a, byte(1), byte(2));
        account(&p, byte(0), byte(4));
        address(&b.y, w.a, index_of(byte(3)));
        b.ovk = p.ovk;
        b.ad = label(byte(5));
        b.r = byte(6);
        b.v = 12345;
        b.text[0] = byte(8);
        b.text[1] = byte(9);
        b.p = 2;
        b.pairs[2].psi = byte(10);
        seal(&b);
        hx("address", &b.y, 32 * ADDRESS);
        hx("commitment", &b.pairs[2].cm, 32);
        hx("entry", b.e, 32 * ENTRY);
        return 0;
    }
    enum { K = 18 };
    const char *kind[K] = {"valid",
                           "filler",
                           "other wallet",
                           "u",
                           "v",
                           "index",
                           "position",
                           "r",
                           "pk",
                           "box",
                           "label",
                           "pair",
                           "foreign pk",
                           "format",
                           "high position",
                           "box index",
                           "box high position",
                           "two positions"};
    int T = n > 1 ? atoi(av[1]) : 800, acc[K][3] = {0}, dif[K] = {0}, two = 0, none = 0, dirty = 0;
    for (int t = 0; t < T; t++) {
        if (t % 40 == 0) fresh(&w), fresh(&other);
        int a = t % NA;
        pay(&b, w.a + a);
        u32 q;
        R(&q, 4);
        for (int k = 0; k < K; k++) {
            c = b;
            u8 *e = (u8 *)c.e, *x = e + 32 * (6 + TEXT);
            switch (k) {
            case 1: R(c.e, sizeof c.e); break;
            case 2: pay(&c, other.a + a); break;
            case 5: e[q % 16] ^= 1; break;
            case 6: e[16] ^= 1 + q % 3; break;
            case 7: e[32 + q % 32] ^= 1; break;
            case 8: e[96 + q % 32] ^= 1; break;
            case 9: e[160 + q % 96] ^= 1; break;
            case 10: c.ad.w[q % 8] ^= 1; break;
            case 11: c.pairs[c.p].psi.w[q % 8] ^= 1; break;
            case 12:
                c.y.pk = RW();
                c.y.tau = tau_of(w.a[a].ik, c.y.j, c.y.pk);
                seal(&c);
                break; // written by a holder of ik, for another owner
            case 13: {
                W j = c.y.j;
                j.w[3] ^= (1 + q % 255) << 24;
                address(&c.y, w.a + a, j);
                seal(&c);
                break;
            } // an index of another format
            case 14: e[20 + q % 12] ^= 1; break;
            case 15: e[168 + q % 16] ^= 1; break;
            case 16: e[188 + q % 4] ^= 1; break;
            case 17: {
                u32 p = c.p + 1 + q % 3 & 3;
                W h = H(hCT, c.e + 6 + TEXT, CT),
                  key0 =
                      xor(c.e[2], HH(hPAD, c.ovk, h,
                                     NUM(1))); // word 0 names another action, and masks r and pk under its commitment
                c.e[0].w[4] ^= c.p ^ p;
                for (int i = 0; i < 2; i++)
                    c.e[1 + 2 * i] = xor(c.e[1 + 2 * i], xor(HH(hPAD, key0, c.pairs[c.p].cm, NUM(6 + i)),
                                                             HH(hPAD, key0, c.pairs[p].cm, NUM(6 + i))));
                break;
            }
            case 3:
            case 4: { // a payer changes a low bit of u or v, and masks the other words under the new hash
                W h = H(hCT, c.e + 6 + TEXT, CT), key0 = xor(c.e[2], HH(hPAD, c.ovk, h, NUM(1))), cm = c.pairs[c.p].cm,
                  mu = HH(hCOIN, c.ovk, c.ad, fp_of(c.y.j, c.y.pk, hr_of(c.y.key, c.y.pk, c.y.tau)), cm, NUM(c.p));
                mu.w[7] &= 0x7fffff;
                x[k == 3 ? 11 * (q % 128) : LU + 5 * (q % 32)] ^= 1;
                W h2 = H(hCT, c.e + 6 + TEXT, CT), key1 = entry_key(shared_key((u8 *)&mu, c.ad, c.y.j), c.y.key[0], h2),
                  d = xor(pad(key0, 0), pad(key1, 0));
                memset(&d, 0, 16);
                c.e[0] = xor(c.e[0], d);
                for (int i = 0; i < 2; i++)
                    c.e[1 + 2 * i] =
                        xor(c.e[1 + 2 * i], xor(HH(hPAD, key0, cm, NUM(6 + i)), HH(hPAD, key1, cm, NUM(6 + i))));
                for (int i = 0; i < 3; i++)
                    c.e[5 + i] =
                        xor(c.e[5 + i], xor(HH(hPAD, c.r, h, NUM(3 + 8 * i)), HH(hPAD, c.r, h2, NUM(3 + 8 * i))));
            }
            }
            Found f[NA], g[2], z = {0}, s = z;
            u32 pass;
            full_trials(f, &w, c.e, c.ad, c.pairs, 4);
            for (int i = 0; i < NA; i++)
                if (f[i].ok)
                    s = f[i];
                else
                    dirty += !!memcmp(f + i, &z, sizeof z);
            for (int o = 0; o < 2; o++) {
                shared_trial(g + o, &w, c.e, c.ad, c.pairs, 4, o, &pass);
                dif[k] += !!memcmp(g + o, &s, sizeof s);
                two += pass > 1;
                if (k == 1 || k == 2) none += pass > 0;
            }
#define RIGHT(f) (f.ok && (k || (f.account == a && f.value == b.v && same(f.j, b.y.j) && same(f.text[1], b.text[1]))))
            acc[k][0] += RIGHT(s);
            acc[k][1] += RIGHT(g[0]);
            acc[k][2] += RIGHT(g[1]);
        }
    }
    printf("FAULT %d, %d payments; accepted by full/shared/shared with pk test:", FAULT, T);
    int d = 0;
    for (int k = 0; k < K; k++) printf(" %s %d/%d/%d;", kind[k], acc[k][0], acc[k][1], acc[k][2]), d += dif[k];
    // two accounts built to share the KEM's secret decode the same seed and index, and only g keeps their masks apart
    int twin = 0;
    for (int t = 0; t < 40; t++) {
        fresh(&w);
        w.a[2].kem = w.a[5].kem;
        pay(&b, w.a + 5);
        Found g;
        u32 pass;
        shared_trial(&g, &w, b.e, b.ad, b.pairs, 4, 0, &pass);
        twin += pass > 1 || !g.ok;
    }
    printf(
        " readers differ %d; two accounts pass %d; a stranger's entry passes %d; nonzero on reject %d; shared secret, lost or twin %d of 40\n",
        d, two, none, dirty, twin);
}
