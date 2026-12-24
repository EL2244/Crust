// Prints what the device needs from ../scheme.h, and finishes replies. Usage: params SET | params SET requests N | params SET requests N check < replies | params SET requests N encode < vectors
#include "../signer.h"
static int un(u8 *o, const char *s) { int k = 0; while (sscanf(s + 2 * k, "%2hhx", o + k) == 1) k++; return k; }
static void hex(const u8 *p, int k) { while (k--) printf("%02x", *p++); printf(" "); }
int main(int ac, char **av) {
  setup(atoi(av[1]) - 1); xstart(&TRUE_COINS, 1); xend(&TRUE_COINS);
  if (ac == 2) {   // the set, pid, the matrix, the threshold of the filter, and the coder of replies
    for (int i = 0; i < 16; i++) printf("%d ", (&S.d)[i]);
    printf("\n"); hex(pid, S.lam); gmp_printf("\n%Zd %lld %d\n", THR, (long long)vhat, cbytes);
    for (int i = 0; i < S.l2; i++) for (int j = 0; j < S.l1; j++) { i32 e[MX] = {0}, o[NX]; e[j * d] = 1; amul(o, e); for (int u = 0; u < d; u++) printf("%d ", cen(o[i * d + u], q)); }
    printf("\n"); for (int u = 0; u < 2 * d; u++) printf("%d ", COS[u]);
    table *t[2] = {&CR.z, &CR.h};
    for (int k = 0; k < 2; k++) { printf("\n%d %d ", t[k]->lo, t[k]->ns); for (int x = 0; x < (k ? CH : CZ); x++) for (int i = 0; i <= t[k]->ns; i++) printf("%u ", t[k]->cum[x][i]); }
    printf("\n"); return 0;
  }
  static key K; static action a; static u8 seed[32], om[64], salt[64], msg[48], cm[48], rp[BUF], sig[BUF]; static char s[2 * BUF + 9];
  if (!strcmp(av[2], "requests")) {   // seed, message, request, ak, tries of KeyGen, tag and secret; with check, 1 for each reply whose shifted signature verifies
    for (u32 id = 0; id < (u32)atoi(av[3]); id++) {
      fresh(seed, 32); keygen(&K, seed, id); fresh(om, 64); fresh(a.theta, S.lam + 34); fresh(salt, 64); fresh(msg, S.lam); comm(cm, K.ak, om); tag(a.tau, a.theta, 1, cm); randomise(&a, K.t);
      if (ac > 4 && *av[4] == 'e') {   // the reference's bytes for z1 and w
        static i32 z[MX], w[NX]; chal c; for (int i = 0; i < m1 + n; i++) if (scanf("%d", i < m1 ? z + i : w + i - m1) != 1) return 1;
        hchal(&c, w, a.rho, a.tau, msg); hex(rp, reply(rp, &c, z, w, K.t)); printf("\n"); continue;
      }
      if (ac > 4) { if (scanf("%s", s) != 1) return 1; printf("%d\n", shift(sig, &a, K.t, rp, un(rp, s), msg, L0) > 0); continue; }
      hex(seed, 32); hex(msg, S.lam); hex((u8 *)&id, 4); hex(a.rho, S.lam); hex(salt, 64); hex(a.theta, S.lam + 34); hex(om, 64); hex(K.ak, S.lam); printf("%d ", K.tries);
      hex(a.tau, S.lam); for (int i = 0; i < m; i++) printf("%d", K.s[i] + 2); printf("\n");
    }
  }
}
