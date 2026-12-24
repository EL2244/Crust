// reference.h: Coins and Check for one proof, written from the definitions of Section D with no use of the structure of the weights. It takes about 0.1 s.
// It shares the field tables, the hash and Coins with the fast code.
static F OM[ROWS][32][256];
static F bpow(F a, int n) { F r = F1; for (; n; n >>= 1, a = fs(a)) if (n & 1) r = fm(r, a); return r; }
static F comp_at(const u16* z, int c, F th) { F s = F0; for (int j = ZLEN / 2 - 1; j >= 0; j--) s = fx(fm(s, th), uf(z[2 * j + (c & 1)] >> (c >> 1) & 1)); return s; }
static u16 bin_at(u128 m, u16 t) { u16 s = 0; for (int b = 127; b >= 0; b--) s = bmul(s, t) ^ (m >> b & 1); return s; }
static u128 conj_product(F th) { F p[129]; p[0] = F1; for (int i = 0; i < 128; i++, th = fs(th)) { p[i + 1] = p[i]; for (int k = i; k > 0; k--) p[k] = fx(p[k - 1], fm(p[k], th)); p[0] = fm(p[0], th); }
  u128 m = 0; for (int i = 0; i < 128; i++) m |= fu(p[i]) << i; return m; }
// Weights u on the 1,600 input bits of a round, added as weights on the lane that holds L of them
static void on_input(const F* u, int row, int q) { static u64 col[1600][25]; static int done;
  if (!done++) for (int i = 0; i < 1600; i++) { u64 b[25] = {0}; b[i / 64] = 1ULL << i % 64; lin_inv(b, col[i]); }
  for (int i = 0; i < 1600; i++) { F s = F0; for (int l = 0; l < 25; l++) for (u64 m = col[i][l]; m; m &= m - 1) s = fx(s, u[64 * l + __builtin_ctzll(m)]); F* o = &OM[row][i / 64][64 * q + i % 64]; *o = fx(*o, s); } }
static int reference(const u8* w) {
  Chal c; if (!coins(w, &c)) return 64; int bad = 0; u8 d[64], b[136], rt[2 * RT][64];
  for (int s = 0; s < RT; s++) { h64(H_LEAF, w + W_LEAF + s * LEAF, LEAF, d);
    for (int l = 0; l < RDEP; l++) { int r = c.pos[s] >> l & 1; memcpy(b + 64 * r, d, 64); memcpy(b + 64 * !r, w + W_SIB + 64 * (s * RDEP + l), 64); h64(H_NODE, b, 128, d); } memcpy(rt[s], d, 64); }
  for (int i = 0; i < RT - 1; i++) h64(H_TOP, rt[2 * i], 128, rt[RT + i]);
  memcpy(b, w + W_KEY, 32); memcpy(b + 32, row_id, 32);
  for (int r = 0; r < 4; r++) { if (!r) memcpy(b + 64, rt[2 * RT - 2], 64); else h64(H_G + r - 1, w + (r == 1 ? W_G : r == 2 ? W_P : W_Z), r == 1 ? 8 * GLEN : r == 2 ? 16 * PLEN : 6 * ZLEN, b + 64);
    memcpy(b + 128, w + W_NONCE + 6 * r, 6); h64(H_CHAIN, b, 134, d); memcpy(b, d, 64); if (memcmp(d, w + W_STUB + 32 * r, 32)) bad |= 32; }
  F L[LANES], Z = F1, kg[32], tj[256], u[1600], T[1600], pub = F0, xi = c.xi, t1 = fm(c.tau, xi), t2 = finv(xi); memset(OM, 0, sizeof OM);
  for (int l = 0; l < LANES; l++) { F n = F1, e = F1; for (int i = 0; i < LANES; i++) if (i != l) n = fm(n, fx(c.zeta, WF[i])), e = fm(e, fx(WF[l], WF[i])); L[l] = fm(n, finv(e)); Z = fm(Z, fx(c.zeta, WF[l])); }
  for (int g = 0; g < 32; g++) kg[g] = fm(bpow(c.kap, g / 16 + 1), TB[g % 16]); for (int j = 0; j < 256; j++) tj[j] = bpow(c.tau, j);
#define ADD(r, c, j, x) (OM[r][c][j] = fx(OM[r][c][j], x))
  // the gates of the round map: B_g + B_(g+2) + RC + the next state. The weights on the next lane differ by a factor only.
  for (int i = 0; i < 1600; i++) u[i] = fm(kg[i / 64], tj[i % 64]); on_input(u, 0, 0); for (int i = 0; i < 1600; i++) T[i] = OM[0][i / 64][i % 64]; memset(OM[0], 0, sizeof OM[0]);
  for (int l = 0; l < LANES; l++) for (int g = 0; g < 25; g++) for (int j = 0; j < 256; j++) { F x = fm(fm(L[l], kg[g]), tj[j]); ADD(R_LANE + l, g, j, x); ADD(R_LANE + l, NEXT(g, 2), j, x);
    if (!g && RC[12 + l / 13] >> j % 64 & 1) pub = fx(pub, x);
    if (l >= 143) ADD(R_OUT + l - 143, g, j, x); else ADD(R_LANE + l + 13, g, j, fm(fm(L[l], tj[j & 192]), T[64 * g + j % 64])); }
  for (int n = 0; n < CALLS; n++) { int G = n / 4, q = n % 4; F v = bpow(c.v1, n + 1); memset(u, 0, sizeof u);
    if (n) for (int j = 0; j < 256; j++) { F x = fm(fm(L[MUX(n)], kg[C_SEL]), tj[j]); u[j] = x; ADD(R_OUT + (n - 1) / 4, j / 64, 64 * ((n - 1) % 4) + j % 64, x); }      // selector * (left + right) = child + left
    F x = v; for (int e = 0; e < 1600; e++, x = fm(x, c.v2)) {
      if (e < 256) u[e] = fx(u[e], x), u[256 + e] = x, ADD(R_LANE + MUX(n), C_SUM, e, x);
      else if (e > 256 && e < 512) ADD(R_LANE + MUX(n), C_SEL, e - 256, x), ADD(R_LANE + MUX(n), C_SEL, 0, x);
      else if (e >= 512) { u[e] = x; if (PATH_PAD(e / 64) >> e % 64 & 1) pub = fx(pub, x); } }
    on_input(u, R_LANE + G, q); }
  { F x = bpow(c.v1, CALLS + 1); for (int e = 0; e < 256; e++, x = fm(x, c.v2)) { ADD(R_OUT + 12, e / 64, 192 + e % 64, x); if (bit(w, e)) pub = fx(pub, x); } }
  for (int g = 0; g < 32; g++) for (int n = 0; n < SLOTS; n++) { F x = fm(fm(kg[g], Z), bpow(c.zeta, n)); for (int j = 0; j < 256; j++) ADD(R_Q + 6 * g + n / 30, n % 30, j, fm(x, tj[j])); }
  static F y[ROWS][32]; for (int i = 0; i < ROWS; i++) for (int k = 0; k < 30; k++) { F s = F0; for (int j = 255; j >= 0; j--) s = fx(fm(s, xi), OM[i][k][j]); y[i][k] = s; }
  for (int a = 0; a < 128; a++) { int r = a < 120 ? R_PAD + a / 15 : R_PAD8; y[r][a % 15] = xp(a); y[r][15 + a % 15] = fm(xp(a), bpow(xi, RM)); }
  const u16* z = (const u16*)(w + W_Z); F e = pub;
  for (int i = 0; i < PLEN; i++) e = fx(e, fm(ld(w + W_P + 16 * i), i < 255 ? bpow(t2, 255 - i) : bpow(xi, i - 254)));
  for (int g = 0; g < GATES; g++) e = fx(e, fx(fm(kg[g], fm(comp_at(z, READ_A(g), t1), comp_at(z + ZLEN, READ_B(g), t2))), fm(fm(xi, bpow(c.gam, g + 1)), comp_at(z, g, t1))));
  F s = F0; for (int j = ZLEN / 2 - 1; j >= 0; j--) s = fx(fm(s, t2), uf(__builtin_parity(z[2 * ZLEN + 2 * j + 1] & TRM))); if (!fe(e, s)) bad |= 16;
  static LM i1, i2; F col[128], inv[128]; for (int k = 0; k < 2; k++) { for (int i = 0; i < 128; i++) col[i] = bpow(k ? t2 : t1, i); if (!lm_inv(col, inv)) abort(); lm_make(k ? &i2 : &i1, inv); }
  u128 m1 = conj_product(t1), m2 = conj_product(t2);
  for (int s = 0; s < RT; s++) { const u16* f = (const u16*)(w + W_LEAF + s * LEAF + 32); u16 x = PT[c.pos[s]], t = bmul(x, x), top = EX[LG[x] * 256 % 65535], e1 = 0, e2 = 0, e3 = 0, tb[128]; F X = emb(x), g = F0;
    tb[0] = 1; for (int i = 1; i < 128; i++) tb[i] = bmul(tb[i - 1], t);
    for (int n = GLEN - 1; n >= 0; n--) g = fx(fm(g, X), emb(((u64*)(w + W_G))[n])); g = fx(g, emb(*(u64*)(f + ROWS)));
    for (int j = 0; j <= RR; j++) { F a = emb(c.al[j]), r = F0; for (int i = ROWS - 1; i >= 0; i--) r = fx(fm(r, a), emb(f[i])); g = fx(g, fm(r, fm(emb(c.y[j]), bpow(X, j)))); } if (!fz(g)) bad |= 1;
    for (int n = ZLEN - 1; n >= 0; n--) e1 = bmul(e1, x) ^ z[n], e2 = bmul(e2, x) ^ z[ZLEN + n], e3 = bmul(e3, x) ^ z[2 * ZLEN + n];
    for (int l = 0; l < LANES; l++) e1 ^= bmul(bin_at(fu(lm_ap(&i1, L[l])), t), f[R_LANE + l]), e2 ^= bmul(bin_at(fu(lm_ap(&i2, L[l])), t), f[R_LANE + l]);
    e1 ^= bmul(bin_at(fu(lm_ap(&i1, Z)), t), f[R_N1]) ^ bmul(bin_at(m1, t) ^ top, f[R_M1]); e2 ^= bmul(bin_at(fu(lm_ap(&i2, Z)), t), f[R_N2]) ^ bmul(bin_at(m2, t) ^ top, f[R_M2]);
    for (int i = 0; i < ROWS; i++) for (int k = 0; k < 30; k++) { u16 v = 0; u128 m = fu(lm_ap(&i2, y[i][k])); for (int b = 0; b < 128; b++) if (m >> b & 1) v ^= tb[b]; e3 ^= bmul(bmul(bmul(v, DUAL[k >> 1]), k & 1 ? 1 : x), f[i]); }
    e3 ^= f[R_MP] ^ bmul(bin_at(m2, t) ^ top, f[R_M3]); bad |= (e1 ? 2 : 0) | (e2 ? 4 : 0) | (e3 ? 8 : 0); }
  return bad;
}
