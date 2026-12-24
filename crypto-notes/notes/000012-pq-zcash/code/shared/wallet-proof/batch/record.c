// The commitment of ../../proof-node/batch with a window for extract.cc: a prover that commits to wrong columns,
// and what an extractor reads from the transcript.
#define tr_sendb watched_send
#include "commit.c"
#undef tr_sendb
void tr_sendb(Tr *t, void *p, size_t n);

const u32 *wrong_column; // positions in the first level
long wrong_columns;
static F last_vector[1024];

static u64 *column_word(long pos, int s, int v) {
  long row = pos >> 3;
  return (u64 *)(EP(row & ~7L, s) + 8 * (pos & 7) + v) + (row & 7);
}

static void keyed(u32 *cv, u32 tree, u32 height, u32 index) {
  memcpy(cv, g_fd, 32);
  cv[6] ^= tree | height << 8;
  cv[7] ^= index;
}

// Stores a digest of the first tree, at one of its four lowest heights
static void set_node(int height, long i, const u32 *digest) {
  if (height == 3) {
    memcpy(NH[0] + 32 * i, digest, 32);
    return;
  }
  long row = i >> (3 - height);
  int j = (height ? height == 1 ? 8 : 12 : 0) + (i & ((8 >> height) - 1));
  for (int w = 0; w < 8; w++) ((u32 *)(NB + ((row >> 4) * 14 + j) * 8 + w))[row & 15] = digest[w];
}

// Changes one word in each listed column, and hashes the tree again
static void spoil(void) {
  for (long i = 0; i < wrong_columns; i++) {
    long pos = wrong_column[i];
    u32 cv[16], m[16];
    *column_word(pos, i % SL, i / SL % 8) ^= 0x9E3779B97F4A7C15 * (i + 1);
    keyed(cv, 0, 0, pos);
    for (int s = 0; s < SL; s++) {
      for (int v = 0; v < 8; v++) ((u64 *)m)[v] = *column_word(pos, s, v);
      G1(cv, m, GCT(KL_K, s), cv);
    }
    set_node(0, pos, cv);
    for (int height = 1; height <= 3; height++) {
      node(0, height - 1, pos >> height << 1, (u8 *)m);
      node(0, height - 1, pos >> height << 1 | 1, (u8 *)(m + 8));
      keyed(cv, 0, height, pos >> height);
      G1(cv, m, GCT(KN_K, 0), cv);
      set_node(height, pos >> height, cv);
    }
  }
  up(NH[0], (long)nco[0] << LB, LB + tz[0], 0);
}

void watched_send(Tr *t, void *p, size_t n) {
  if (p == toplev(0)) spoil();
  if (p == D2) memcpy(last_vector, p, n);
  tr_sendb(t, p, n);
}

// Level l: bits of a position, folds, dimension, root, fold challenges
void level_of(int l, int *bits, int *folds, long *k, u8 *root, F *challenge) {
  *bits = lk[l] + tz[l];
  *folds = fb[l] + (l ? 0 : 6);
  *k = (long)KQ << (lk[l] - lk[NLV - 1]);
  memcpy(root, toplev(l), 32);
  memcpy(challenge, GV + G0[l], 16 * *folds);
}
int level_count(void) { return NLV; }
const F *sent_vector(void) { return last_vector; }
const F *symbol_basis(void) { return TF; }
void first_column(long pos, u64 *o) { leaf0(pos, o); }
int opened(long pos) {
  for (int i = 0; i < QN[0]; i++)
    if (QP[0][i] == pos) return 1;
  return 0;
}
void hash_call(const u32 *cv, const u32 *m, int kind, int sub, u32 *digest) {
  u32 o[16];
  G1(cv, m, GCT(kind, sub), o);
  memcpy(digest, o, 32);
}
