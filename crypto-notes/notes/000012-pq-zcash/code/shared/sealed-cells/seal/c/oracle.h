// The seal's hash in the commitment of proof-node: SHA-256 after a tag, with a last block that holds the label.
enum { COLUMN, NODE, ABSORB, SQUEEZE };
extern u32 seal_state[4][8][8]; // chaining values after the tags, by kind and level
extern int seal_count[8], seal_tail;
AI void seal_start(V *h, int kind, int level) {
  for (int i = 0; i < 8; i++) h[i] = _mm512_set1_epi32(seal_state[kind][level][i]);
}
AI void seal_label(const V *h, V *o, V index, int level, int height, int bytes) {
  V w[16] = {index};
  w[2] = _mm512_set1_epi32(level);
  w[3] = _mm512_set1_epi32(height);
  w[4] = _mm512_set1_epi32(128);
  w[15] = _mm512_set1_epi32(__builtin_bswap32(8 * (704 + bytes + 16)));
  s16(h, w, o, 1);
}
#define gk16(h, level, index) seal_start(h, COLUMN, level)
#undef G16
#define G16(h, m, kind, s, o, hi) s16(h, m, o, 0)
#define COLUMN_END(h, level, index, bytes) seal_label(h, h, index, level, 0, bytes);
#define HP(w, o, level, height, index) \
  { \
    V h_[8]; \
    seal_start(h_, NODE, level); \
    s16(h_, w, h_, 0); \
    seal_label(h_, o, index, level, height, 64); \
  }
#define COUNT(l, q) q = seal_count[l];
#define TAIL(on) seal_tail = on;
