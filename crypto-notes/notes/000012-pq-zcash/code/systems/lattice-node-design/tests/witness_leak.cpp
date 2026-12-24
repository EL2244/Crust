// A proof in mode P with no children and no pads reveals the witness of its rule (Proposition 7 of the closed merge).
// The observer proves the same step on a guess and extracts from it one row of every other column.
// Build with -DREAL -DHOOKS.
#include "forger.h"

static int8_t rows[K][64];
static const int column = jG + 15 / 2;  // lane 15, the rule's wires, is the upper half of this column
// Solves one row of the fold for that column, and reads the word.
static F read(O& o, int row) {
  if (const char* e = Decide(o)) printf("refused: %s\n", e), exit(1);
  F a[64], b[64], t[64];
  for (int u = 0; u < 64; u++) t[u] = fi(o.z[64 * row + u]);
  ntt64(t);
  for (int j = 0; j < K; j++) {
    if (j == column) continue;
    for (int u = 0; u < 64; u++) a[u] = fi(CH[0][64 * j + u]), b[u] = fi(rows[j][u]);
    ntt64(a), ntt64(b);
    for (int u = 0; u < 64; u++) t[u] -= a[u] * b[u];
  }
  for (int u = 0; u < 64; u++) a[u] = fi(CH[0][64 * column + u]);
  ntt64(a);
  for (int u = 0; u < 64; u++) t[u] *= inv(a[u]);
  intt64(t);
  F s = F0;
  for (int i = 31; i >= 0; i--) s = s * fu(256) + t[32 + i];
  return s * raw(1);
}

int main() {
  init();
  F value = fu(7), secret = hashF("secret", 0), guess = hashF("guess", 0);
  O *shown = nO(), *own = nO(), *hidden = nO();
  forge(leaf(fu(5), &value, secret), *shown);
  release(shown, *hidden);
  forge(leaf(fu(5), &value, guess), *own);
  int row = 0;
  while (B.E[row * SE + 15] != guess) row++;
  for (int j = 0; j < K; j++) memcpy(rows[j], col[j] + 64 * row, 64);
  bool plain = read(*shown, row) == secret, released = read(*hidden, row) == secret;
  printf("the randomness of an output's note, read from a proof in mode P: %s; from its release: %s\n",
         plain ? "yes" : "no", released ? "yes" : "no");
  fflush(stdout);
  _exit(!plain || released);
}
