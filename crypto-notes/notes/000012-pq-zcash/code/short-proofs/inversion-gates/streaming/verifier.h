// Verifier and tests; usage: stream [N]. The first proof is written to proof.bin. Seeds and requests are fixed test values.
// in: k0, id, message. Checks the proof for the header that in and the first 8 words of p make.
static int verify(const u32 *in, const u32 *p, int len) {
  if (len != 8 + 98 * NT + 12 * NG + 5 + 32 * NT) return 0;
  u32 C[88], t[8], r[4][112], c[136], RA[12], q[2][104];
  const u32 *D = p + 8 + 98 * NT + 12 * NG, *o = D + 5;
  u8 d[8];
  ks(C, in);
  F (i, 8) t[i] = isr1(C[80 + i] ^ p[i]);
  linv(C + 80, t);
  hdr(in, p);
  p += 8;
  F (g, NG) {
    int n = g < 8 ? 8 : NT - 64;
    memset(LT, 0, sizeof LT);
    F (j, n) {
      int J = 8 * g + j;
      d[j] = D[J >> 4] >> 2 * (J & 15) & 3;
      F (a, 4) {
        if (a != d[j])
          F (k, 7) xof(r[a] + 16 * k, o + 8 * a, k);
        F (i, 8) c[8 * a + i] = a == d[j] ? o[8 * a + i] : r[a][i];
      }
      o += 32;
      F (i, 98) c[32 + i] = *p++;
      hsh(c);
      F (i, 2)
        F (w, 104) {
          u32 x = d[j] >> i & 1 && w < 98 ? c[32 + w] : 0;
          F (a, 4)
            if ((a ^ d[j]) >> i & 1) x ^= r[a][8 + w];
          q[i][w] = x;
        }
      F (k, 13) rows(j, k, q[0] + 8 * k, q[1] + 8 * k);
    }
    F (i, 12) RA[i] = *p++;
    fin(n, RA, d, C);
  }
  last(c);
  return !memcmp(c, D, 20);
}
static u8 xm(u8 a) { return a << 1 ^ (a >> 7) * 27; }
static void aes(u8 *o, const u8 *k0, const u8 *x) {
  u8 k[16], s[16], t[16], rc = 1;
  F (i, 16) k[i] = k0[i], s[i] = x[i] ^ k[i];
  F (r, 10) {
    F (i, 16) t[i] = SB[s[(i + 4 * (i & 3)) & 15]];
    F (i, 16)
      s[i] = r < 9
                 ? xm(t[i] ^ t[(i & 12) | (i + 1 & 3)]) ^ t[(i & 12) | (i + 1 & 3)] ^ t[(i & 12) | (i + 2 & 3)] ^ t[(i & 12) | (i + 3 & 3)]
                 : t[i];
    F (i, 4) k[i] ^= SB[k[12 + (i + 1 & 3)]];
    k[0] ^= rc;
    rc = xm(rc);
    F (i, 12) k[4 + i] ^= k[i];
    F (i, 16) s[i] ^= k[i];
  }
  F (i, 16) o[i] = s[i] ^ x[i];
}
// The public key: k0 in 4 words, then y0 in the even lanes of 8 bit planes.
static void keygen(u32 *pk, const u32 *seed) {
  u32 b[16];
  u8 y[16], zero[16] = {0};
  xof(b, seed, 0);
  F (i, 4) pk[i] = b[4 + i];
  aes(y, (u8 *)pk, (u8 *)b);
  bs(pk + 4, y, zero);
}
static int accept(const u32 *pk, const u32 *request, const u32 *p, int len) {
  u32 in[16];
  F (i, 16) in[i] = i < 4 ? pk[i] : request[i - 4];
  if (len < 8) return 0;
  F (i, 8)
    if ((p[i] & EV) != pk[4 + i]) return 0;
  return verify(in, p, len);
}
static u32 R() { return random() ^ random() << 16; }
int main(int c, char **v) {
  u32 I[32], H[9999], pk[12];
  F (i, 32) I[i] = i * 0x9e3779b9 + 1;
  u8 k[16], x[16], y[32];
  F (i, 16) k[i] = i, x[i] = 17 * i;
  aes(y, k, x);
  printf("fips %02x%02x (69c4^0011)\n", y[0], y[1]);
  prove(I, I + 8, 0);
  printf("words %d calls %ld", on, ncall);
  FILE *fo = fopen("proof.bin", "wb");
  fwrite(OB, 4, on, fo);
  fclose(fo);
  keygen(pk, I);
  ncall = 0;
  printf(" ok %d", accept(pk, I + 8, OB, on));
  printf(" vcalls %ld\n", ncall);
  if (c < 2) return 0;
  int N = atoi(v[1]), a[14] = {0};
  F (n, N) {
    F (i, 32) I[i] = R();
    keygen(pk, I);
    on = 0;
    prove(I, I + 8, n & 1);
    int L = on;
    u32 b[16], Y[8], z = 0;
    F (i, 10) z |= U[88 + i];
    a[6] += !!z;
    xof(b, I, 0);
    aes(y, (u8 *)pk, (u8 *)b);
    {
      u32 K[16] = {0}, w[12];
      F (i, 8) K[i] = i < 4 ? pk[i] : I[4 + i], w[i] = IV[i & 3];
      ab(w, K, 0, 0, 8);
      F (i, 4) b[i] ^= w[4 + i];
      aes(y + 16, (u8 *)w, (u8 *)b);
    }
    bs(Y, y, y + 16);
    a[1] += !memcmp(Y, OB, 32);
    a[0] += accept(pk, I + 8, OB, L);
    F (t, 5) {
      int w = t ? R() % L : R() % 8;
      u32 m = 1u << R() % 32;
      OB[w] ^= m;
      a[2] += accept(pk, I + 8, OB, L);
      OB[w] ^= m;
    }
    int w = 8 + R() % 12;
    I[w] ^= 4;
    a[3] += accept(pk, I + 8, OB, L);
    I[w] ^= 4;
    a[9] += accept(pk, I + 8, OB, L - 1) + accept(pk, I + 8, OB, L + 1);
    w = L - 32 * NT - 1; // the last word of the challenge, whose upper 22 bits choose nothing
    OB[w] ^= 1u << 31;
    a[10] += accept(pk, I + 8, OB, L);
    role = 2, on = 0;
    prove(I, I + 8, 0);
    role = 1;
    a[11] += accept(pk, I + 8, OB, on);
    false_zero = 1 + n % 10, on = 0;
    prove(I, I + 8, 0);
    false_zero = 0;
    a[12] += accept(pk, I + 8, OB, on);
    cheat = -1 - n % 63, on = 0; // one tree with another mask, which only the first check reads
    prove(I, I + 8, 0);
    a[13] += accept(pk, I + 8, OB, on);
    cheat = 1 + R() % 2559;
    on = 0;
    prove(I, I + 8, 0);
    a[4] += verify(RQ, OB, on); // for the header that the prover emits
    cheat = -1 - R() % 25000;
    on = 0;
    prove(I, I + 8, 0);
    a[5] += accept(pk, I + 8, OB, on);
    cheat = 0;
    // another seed under this k0: a valid proof of its own header, but not for this key
    forced_k0 = pk, I[0]++, on = 0;
    prove(I, I + 8, 0);
    forced_k0 = 0;
    a[7] += verify(RQ, OB, on);
    a[8] += accept(pk, I + 8, OB, on);
  }
  printf("N %d honest %d aesmatch %d withzero %d flips %d wrongin %d badsbox %d inconsistent(1 tree, expect N/4) %d\n", N, a[0], a[1], a[6],
         a[2], a[3], a[4], a[5]);
  printf("other seed under the same k0: valid for its own header %d, accepted for the key %d\n", a[7], a[8]);
  printf("accepted: other length %d, unused bit of the challenge %d, other role %d, false zero bit %d, other mask in 1 tree (expect N/4) %d\n",
         a[9], a[10], a[11], a[12], a[13]);
  F (pr, 2) {
    int s[4] = {0}, df = 0;
    F (n, N * 5) {
      int e[2];
      long f = R();
      fbit = R();
      F (u, 2) {
        F (i, 32) I[i] = R();
        keygen(pk, I);
        on = fcnt = 0;
        fat = -1;
        prove(I, I + 8, pr);
        int L = on;
        memcpy(H, OB, 4 * L);
        fat = f % fcnt;
        on = fcnt = ncall = 0;
        int r = prove(I, I + 8, pr);
        fat = -1;
        e[u] = ncall;
        int same = !memcmp(H, OB, 4 * on);
        s[same ? r : 2]++;
        if (!same && accept(pk, I + 8, OB, on)) s[3]++;
      }
      df += e[0] != e[1];
    }
    printf("faults prot %d: same %d prefix+abort %d other %d (valid %d); stop point differs across keys %d\n", pr, s[0], s[1], s[2], s[3],
           df);
  }
}
