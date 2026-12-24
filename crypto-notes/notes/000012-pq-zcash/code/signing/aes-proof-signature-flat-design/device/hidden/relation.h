// The relations P5 and P4 of Section S1, part 9, in aes-proof-signature-hiding: the witness, and the weights that a linear claim puts on it.
// Group 0 is AES-256 under z (blocks 0, 1). Group 1 is the mask under rho: five blocks of AES-256, or four of AES-128.

#define KEY_WORDS(g) (P4 && (g) ? 4 : 8)
#define ROUNDS(g) (P4 && (g) ? 10 : 14)
#define BLOCKS(g) ((g) ? CLAIMS : 2)
#define FORKS(g) ((g) ? 3 - P4 : 1)                 // columns in which a block's input differs from the group's first
#define LATE(b) (P4 && (b) > 1 ? 128 + 128 * (b) : 192 * (b))   // first gate of round 3
#define SHIFT_ROWS(i) (((i) + 4 * ((i) % 4)) % 16)
#define ROR(x, n) ((x) >> (n) | (x) << (32 - (n)))

static int gate_of(int b, int r, int i) {
  int g = b > 1, c = i / 4;
  if (r > 2) return LATE(b) + 16 * (r - 3) + i;
  if ((b - 2 * g >> c & 1) && (r == 2 || i % 4 == 0)) return FORK_GATES + 5 * (g + c) + (r - 1) * (1 + i % 4);
  return EARLY_GATES + 32 * g + 16 * (r - 1) + i;
}

// w: 60 words, the key first. offset: added to each input block. out: the packed outputs. x, v: inputs and outputs of the gates, or 0.
static NI void aes(u32 *w, int g, const u32 *offset, u64 *out, u32 *x, u32 *v) {
  int nk = KEY_WORDS(g), last = ROUNDS(g), q = KEY_GATES / 4 + 13 * g;
  u32 rc = 1;
  for (int i = nk; i < 4 * last + 4; i++) {
    u32 t = w[i - 1];
    if (i % 4 == 0) {
      if (i % nk == 0) t = ROR(t, 8);
      if (x) x[q] = t;
      t = sbox4(t);
      if (x) v[q++] = t;
      t ^= 0x63636363;
      if (i % nk == 0) { t ^= rc; rc = xtime4(rc); }
    }
    w[i] = t ^ w[i - nk];
  }
  FOR(j, BLOCKS(g)) {
    u32 s[4], y[4];
    FOR(i, 4) s[i] = w[i] ^ offset[i] ^ (j >> i & 1);
    for (int r = 1; r <= last; r++) {
      FOR(i, 4) y[i] = sbox4(s[i]);
      if (x) FOR(i, 16) { int u = gate_of(2 * g + j, r, i); ((u8 *)x)[u] = ((u8 *)s)[i]; ((u8 *)v)[u] = ((u8 *)y)[i]; }
      FOR(i, 4) {
        u32 a = y[i] & 255 | y[(i + 1) & 3] & 0xff00 | y[(i + 2) & 3] & 0xff0000 | y[(i + 3) & 3] & 0xff000000, b = ROR(a, 8);
        s[i] = w[4 * r + i] ^ 0x63636363 ^ (r < last ? xtime4(a ^ b) ^ b ^ ROR(a, 16) ^ ROR(a, 24) : a);
      }
    }
    FOR(i, 2) out[2 * j + i] = pack((u8 *)(s + 2 * i));
  }
}

// The transpose of ShiftRows and MixColumns, on columns from byte q up to byte n.
static NI void unmix(const L *g, L *o, int q, int n) {
  for (; q < n; q += 4) {
    L s = sum(g + q, g + q + 1);
    add(&s, g + q + 2); add(&s, g + q + 3);
    FOR(j, 4) {
      L x = sum(g + q + j, g + q + (j + 3) % 4), y = sum(&s, g + q + j);
      scale_add(&y, &x, &TO[1].a);
      o[SHIFT_ROWS(q + j)] = y;
    }
  }
}

// The caller supplies these two. weigh(u, w): byte u of (wires, public bytes, 1) gains the weight w.
// gate(u, o, x, k): o is the weight that later rounds put on the output of gate u. Returns in x the weight on its input, and adds it to k.
static void weigh(int u, const L *w);
static void gate(int u, const L *o, L *x, L *k);

struct sweep { L key[240], one, outputs, block[7], x[16], o[16], early[33]; };

// Runs AES backwards: from the claims' weights th and the gates' own, to weights on wires, public bytes and 1.
static NI void sweep(struct sweep *s, const L *th, const L *mu) {
  L *K = s->key, *x = s->x, *o = s->o, *E = s->early, *w = s->block, y;
  s->one = s->outputs = ZERO;
  w[0] = th[0]; w[1] = th[1];
  FOR(j, CLAIMS) {
    w[2 + j] = th[j];
    if (j > 1) { mul_add(w, th + j, mu + j - 2); mul_add(w + 1, th + j, mu + j - 1); }
  }
  for (int g = 1; g >= 0; g--) {
    int nk = KEY_WORDS(g), last = ROUNDS(g), early = EARLY_GATES + 32 * g, fork = FORK_GATES + 5 * g, offset = P4 && g;
    zap(K, sizeof s->key); zap(E, sizeof s->early);
    for (int b = 2 * g + BLOCKS(g) - 1; b >= 2 * g; b--) {
      y = w[b];
      FOR(i, 16) {
        if (i == 8) mul(&y, w + b, &ZGEN);
        o[SHIFT_ROWS(i)] = y;
        add(K + 16 * last + i, &y);
        if (g) weigh(WIRES + 16 * (b - 2) + i, &y);
        y.a = times_x(y.a, 1); y.b = times_x(y.b, 1);
      }
      for (int r = last; r > 2; r--) {
        FOR(i, 16) gate(LATE(b) + 16 * (r - 3) + i, o + i, x + i, K + 16 * (r - 1) + i);
        unmix(x, o, 0, 16);
      }
      FOR(i, 16) { int u = gate_of(b, 2, i); add(E + (u < FORK_GATES ? i : 16 + u - fork), o + i); }
    }
    FOR(i, 16) gate(early + 16 + i, E + i, x + i, K + 16 + i);
    unmix(x, E, 0, 16);
    FOR(c, FORKS(g)) {
      FOR(j, 4) gate(fork + 5 * c + 1 + j, E + 17 + 5 * c + j, x + 4 * c + j, K + 16 + 4 * c + j);
      unmix(x, o, 4 * c, 4 * c + 4);
      FOR(j, 3) add(E + SHIFT_ROWS(4 * c + j + 1), o + SHIFT_ROWS(4 * c + j + 1));
      gate(fork + 5 * c, o + 4 * c, &y, K + 4 * c);
      add(&s->one, &y);
      if (offset) weigh(WIRES + 64 + 4 * c, &y);
    }
    FOR(i, 16) { gate(early + i, E + i, x, K + i); if (offset) weigh(WIRES + 64 + i, x); }
    for (int r = last, first = nk / 4; r >= first; r--) {   // the key schedule
      int turn = r % first == 0;
      for (int i = 15; i >= 0; i--) {
        L *a = K + 16 * r + i;
        add(a - 4 * nk, a);
        if (i > 3) add(a - 4, a);
        else gate(KEY_GATES + 52 * g + 4 * (r - first) + i, a, x, K + 16 * r - 4 + (i + turn) % 4);
      }
      if (turn) { static const u8 RCON[10] = {1, 2, 4, 8, 16, 32, 64, 128, 27, 54}; u64 e = embed(RCON[r / first - 1]); scale_add(&s->one, K + 16 * r, &e); }
    }
    FOR(i, 4 * nk) weigh(GATES + 32 * g + i, K + i);
  }
  for (int u = USED; u < GATES; u++) gate(u, &ZERO, x, o);
  u64 e = embed(0x63);
  scale_add(&s->one, &s->outputs, &e);
  weigh(WIRES + 80, &s->one);
}
