// What two proofs show if they share their trees. Both have been verified, so their last challenges are known.
static Proof AL kept;
static u8 kept_t[256];

static void challenge_of_last_proof(u8 *t) {
  for (int i = 0; i < n; i++) t[i] = ((u8 *)rnd)[i] & (N - 1);
}

// Remembers the proof that was verified last.
void col_keep(void) {
  kept = pf;
  challenge_of_last_proof(kept_t);
}

void col_restore(void) { pf = kept; }

// Takes the kept proof and the one verified last. Where they close different leaves, all seeds of the tree are known, and with
// the correction so is one position of every row's codeword. Any k positions give the rows, which are written as k cells each.
int col_recover(u128 *rows) {
  static Z first[sizeof nd[0] / sizeof(Z)];
  static u8 A[128][128], y[128][16 * MB];
  u8 t[256];
  Z salt = _mm512_broadcast_i32x4(_mm_loadu_si128((__m128i *)pf.salt));
  challenge_of_last_proof(t);
  opened_leaves(&kept, kept_t);
  memcpy(first, nd[kap], sizeof first);
  opened_leaves(&pf, t);
  int m = 0;
  for (int c = 0; c < nx && m < k; c++) {
    if (t[c] == kept_t[c]) continue;
    int g = c / 4, lane = 16 * (c % 4);
    memset(y[m], 0, sizeof y[m]);
    for (int x = 0; x < N; x++) {
      Z rk[NR + 1];
      sched((x == t[c] ? first : nd[kap]) + (g * N + x) * SW, rk);
      for (int b = 0; b <= R0; b++) {
        Z r = enc(X(twk(salt, g, N + x, 0), _mm512_set4_epi32(0, 0, 0, b)), rk);
        for (int j = 0; j < 16; j++) y[m][16 * b + j] ^= ((u8 *)&r)[lane + j];
      }
    }
    if (c >= k) {
      const Proof *sent = pf.sk >> (c - k) & 1 ? &kept : &pf;
      for (int b = 0; b <= R0; b++)
        for (int j = 0; j < 16; j++) y[m][16 * b + j] ^= ((u8 *)(sent->up + (c - k) / 4 * nb + b))[lane + j];
    }
    for (int i = 0; i < k; i++) A[m][i] = c < k ? i == c : Gm[i][c - k];
    m++;
  }
  if (m < k) return 0;
  for (int c = 0; c < k; c++) { // Gauss-Jordan elimination over the field of 256 elements
    int p = c;
    while (!A[p][c]) p++;
    for (int i = 0; p != c && i < k; i++) A[c][i] ^= A[p][i], A[p][i] ^= A[c][i], A[c][i] ^= A[p][i];
    for (int i = 0; p != c && i < 16 * MB; i++) y[c][i] ^= y[p][i], y[p][i] ^= y[c][i], y[c][i] ^= y[p][i];
    const u8 *s = GT[gi(A[c][c])];
    for (int i = 0; i < k; i++) A[c][i] = s[A[c][i]];
    for (int i = 0; i < 16 * MB; i++) y[c][i] = s[y[c][i]];
    for (int r = 0; r < k; r++) {
      if (r == c || !A[r][c]) continue;
      s = GT[A[r][c]];
      for (int i = 0; i < k; i++) A[r][i] ^= s[A[c][i]];
      for (int i = 0; i < 16 * MB; i++) y[r][i] ^= s[y[c][i]];
    }
  }
  for (int b = 0; b <= R0; b++)
    for (int i = 0; i < k; i++) {
      u128 e;
      memcpy(&e, y[i] + 16 * b, 16);
      rows[b * k + i] = app(FW, e);
    }
  return 1;
}
