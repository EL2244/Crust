// Written by kernels.py.
#define TEST_ID {0x61888b68, 0xa5c5b1ce, 0x7d04c73f, 0x65978f27, 0xc957ef54, 0xd378976e, 0xf9758c5c, 0x5d942967}
void b3_chain0(u32 *x, const u32 *pre, u32 steps, u32 tag);   // steps >= 1 chain steps on x, one block of pre each
#define CHAIN0_WORDS 19
static inline void chain0_pre(u32 *o, const u32 *cv, const u32 *m, u32 len, u32 flags) {
  u32 v0 = cv[0], v1 = cv[1], v2 = cv[2], v3 = cv[3], v4 = cv[4], v5 = cv[5], v6 = cv[6], v7 = cv[7], v8 = 0x6a09e667, v9 = 0xbb67ae85, v10 = 0x3c6ef372, v11 = 0xa54ff53a, v12 = 0, v13 = 0, v14 = len, v15 = flags;
  v0 += m[0];
  v0 += v4;
  v12 ^= v0; v12 = v12 >> 16 | v12 << 16;
  v0 += m[1];
  v8 += v12;
  v4 ^= v8; v4 = v4 >> 12 | v4 << 20;
  v0 += v4;
  v12 ^= v0; v12 = v12 >> 8 | v12 << 24;
  v8 += v12;
  v4 ^= v8; v4 = v4 >> 7 | v4 << 25;
  v1 += m[2];
  v1 += v5;
  v13 ^= v1; v13 = v13 >> 16 | v13 << 16;
  v9 += v13;
  v5 ^= v9; v5 = v5 >> 12 | v5 << 20;
  v1 += v5;
  v13 ^= v1; v13 = v13 >> 8 | v13 << 24;
  v9 += v13;
  v5 ^= v9; v5 = v5 >> 7 | v5 << 25;
  v2 += v6;
  v3 += v7;
  v0 += v5;
  o[0] = v8; o[1] = v9; o[2] = v10; o[3] = m[0]; o[4] = m[1]; o[5] = m[2]; o[6] = v0; o[7] = v1; o[8] = v2; o[9] = v3; o[10] = v4; o[11] = v5; o[12] = v6; o[13] = v7; o[14] = v12; o[15] = v13; o[16] = v14; o[17] = v15; o[18] = v11;
}
void b3_chain1(u32 *x, const u32 *pre, u32 steps, u32 tag);   // steps >= 1 chain steps on x, one block of pre each
void b3_secret(u32 *out, const u32 *pre, u32 ad, const u32 *in);   // a FORS leaf
#define SECRET_WORDS 18
static inline void secret_pre(u32 *o, const u32 *cv, const u32 *m, u32 len, u32 flags) {
  u32 v0 = cv[0], v1 = cv[1], v2 = cv[2], v3 = cv[3], v4 = cv[4], v5 = cv[5], v6 = cv[6], v7 = cv[7], v8 = 0x6a09e667, v9 = 0xbb67ae85, v10 = 0x3c6ef372, v11 = 0xa54ff53a, v12 = 0, v13 = 0, v14 = len, v15 = flags;
  v0 += m[0];
  v0 += v4;
  v12 ^= v0; v12 = v12 >> 16 | v12 << 16;
  v0 += m[1];
  v8 += v12;
  v4 ^= v8; v4 = v4 >> 12 | v4 << 20;
  v0 += v4;
  v12 ^= v0; v12 = v12 >> 8 | v12 << 24;
  v8 += v12;
  v4 ^= v8; v4 = v4 >> 7 | v4 << 25;
  v1 += v5;
  v2 += v6;
  v3 += v7;
  o[0] = v8; o[1] = v10; o[2] = v11; o[3] = m[0]; o[4] = m[1]; o[5] = v0; o[6] = v1; o[7] = v2; o[8] = v3; o[9] = v4; o[10] = v5; o[11] = v6; o[12] = v7; o[13] = v12; o[14] = v13; o[15] = v14; o[16] = v15; o[17] = v9;
}
void b3_node(u32 *out, const u32 *pre, u32 ad, const u32 *in);   // a tree node
#define NODE_WORDS 18
static inline void node_pre(u32 *o, const u32 *cv, const u32 *m, u32 len, u32 flags) {
  u32 v0 = cv[0], v1 = cv[1], v2 = cv[2], v3 = cv[3], v4 = cv[4], v5 = cv[5], v6 = cv[6], v7 = cv[7], v8 = 0x6a09e667, v9 = 0xbb67ae85, v10 = 0x3c6ef372, v11 = 0xa54ff53a, v12 = 0, v13 = 0, v14 = len, v15 = flags;
  v0 += m[0];
  v0 += v4;
  v12 ^= v0; v12 = v12 >> 16 | v12 << 16;
  v0 += m[1];
  v8 += v12;
  v4 ^= v8; v4 = v4 >> 12 | v4 << 20;
  v0 += v4;
  v12 ^= v0; v12 = v12 >> 8 | v12 << 24;
  v8 += v12;
  v4 ^= v8; v4 = v4 >> 7 | v4 << 25;
  v1 += v5;
  v2 += v6;
  v3 += v7;
  o[0] = v8; o[1] = v9; o[2] = v10; o[3] = m[0]; o[4] = m[1]; o[5] = v0; o[6] = v1; o[7] = v2; o[8] = v3; o[9] = v4; o[10] = v5; o[11] = v6; o[12] = v7; o[13] = v12; o[14] = v13; o[15] = v14; o[16] = v15; o[17] = v11;
}
void b3_search(u32 *out, const u32 *pre, u32 counter);   // output words 0 to 3
#define SEARCH_WORDS 23
static inline void search_pre(u32 *o, const u32 *cv, const u32 *m, u32 len, u32 flags) {
  u32 v0 = cv[0], v1 = cv[1], v2 = cv[2], v3 = cv[3], v4 = cv[4], v5 = cv[5], v6 = cv[6], v7 = cv[7], v8 = 0x6a09e667, v9 = 0xbb67ae85, v10 = 0x3c6ef372, v11 = 0xa54ff53a, v12 = 0, v13 = 0, v14 = len, v15 = flags;
  v0 += m[0];
  v0 += v4;
  v12 ^= v0; v12 = v12 >> 16 | v12 << 16;
  v0 += m[1];
  v8 += v12;
  v4 ^= v8; v4 = v4 >> 12 | v4 << 20;
  v0 += v4;
  v12 ^= v0; v12 = v12 >> 8 | v12 << 24;
  v8 += v12;
  v4 ^= v8; v4 = v4 >> 7 | v4 << 25;
  v1 += m[2];
  v1 += v5;
  v13 ^= v1; v13 = v13 >> 16 | v13 << 16;
  v9 += v13;
  v5 ^= v9; v5 = v5 >> 12 | v5 << 20;
  v1 += v5;
  v13 ^= v1; v13 = v13 >> 8 | v13 << 24;
  v9 += v13;
  v5 ^= v9; v5 = v5 >> 7 | v5 << 25;
  v2 += m[4];
  v2 += v6;
  v14 ^= v2; v14 = v14 >> 16 | v14 << 16;
  v2 += m[5];
  v10 += v14;
  v6 ^= v10; v6 = v6 >> 12 | v6 << 20;
  v2 += v6;
  v14 ^= v2; v14 = v14 >> 8 | v14 << 24;
  v10 += v14;
  v6 ^= v10; v6 = v6 >> 7 | v6 << 25;
  v3 += m[6];
  v3 += v7;
  v15 ^= v3; v15 = v15 >> 16 | v15 << 16;
  v3 += m[7];
  v11 += v15;
  v7 ^= v11; v7 = v7 >> 12 | v7 << 20;
  v3 += v7;
  v15 ^= v3; v15 = v15 >> 8 | v15 << 24;
  v11 += v15;
  v7 ^= v11; v7 = v7 >> 7 | v7 << 25;
  v0 += v5;
  v1 += v6;
  v12 ^= v1; v12 = v12 >> 16 | v12 << 16;
  v11 += v12;
  v6 ^= v11; v6 = v6 >> 12 | v6 << 20;
  v1 += v6;
  v12 ^= v1; v12 = v12 >> 8 | v12 << 24;
  v11 += v12;
  v6 ^= v11; v6 = v6 >> 7 | v6 << 25;
  v2 += v7;
  v13 ^= v2; v13 = v13 >> 16 | v13 << 16;
  v8 += v13;
  v7 ^= v8; v7 = v7 >> 12 | v7 << 20;
  v2 += v7;
  v13 ^= v2; v13 = v13 >> 8 | v13 << 24;
  v8 += v13;
  v7 ^= v8; v7 = v7 >> 7 | v7 << 25;
  v3 += v4;
  v14 ^= v3; v14 = v14 >> 16 | v14 << 16;
  v9 += v14;
  v4 ^= v9; v4 = v4 >> 12 | v4 << 20;
  v3 += v4;
  v14 ^= v3; v14 = v14 >> 8 | v14 << 24;
  v9 += v14;
  v4 ^= v9; v4 = v4 >> 7 | v4 << 25;
  v2 += m[7];
  v2 += v6;
  v14 ^= v2; v14 = v14 >> 16 | v14 << 16;
  v2 += m[0];
  v3 += m[4];
  v3 += v7;
  o[0] = v8; o[1] = v9; o[2] = v11; o[3] = m[0]; o[4] = m[1]; o[5] = m[2]; o[6] = m[4]; o[7] = m[5]; o[8] = m[6]; o[9] = m[7]; o[10] = v0; o[11] = v1; o[12] = v2; o[13] = v3; o[14] = v4; o[15] = v5; o[16] = v6; o[17] = v7; o[18] = v12; o[19] = v13; o[20] = v14; o[21] = v15; o[22] = v10;
}
void b3_stream(u32 *out, const u32 *pre, u32 first, u32 blocks);   // output blocks of a hash whose last block is the word 1
#define STREAM_WORDS 24
static inline void stream_pre(u32 *o, const u32 *cv, const u32 *m, u32 len, u32 flags) {
  u32 v0 = cv[0], v1 = cv[1], v2 = cv[2], v3 = cv[3], v4 = cv[4], v5 = cv[5], v6 = cv[6], v7 = cv[7], v8 = 0x6a09e667, v9 = 0xbb67ae85, v10 = 0x3c6ef372, v11 = 0xa54ff53a, v12 = 0, v13 = 0, v14 = len, v15 = flags;
  v0 += 1;
  v0 += v4;
  v1 += v5;
  v13 ^= v1; v13 = v13 >> 16 | v13 << 16;
  v9 += v13;
  v5 ^= v9; v5 = v5 >> 12 | v5 << 20;
  v1 += v5;
  v13 ^= v1; v13 = v13 >> 8 | v13 << 24;
  v9 += v13;
  v5 ^= v9; v5 = v5 >> 7 | v5 << 25;
  v2 += v6;
  v14 ^= v2; v14 = v14 >> 16 | v14 << 16;
  v10 += v14;
  v6 ^= v10; v6 = v6 >> 12 | v6 << 20;
  v2 += v6;
  v14 ^= v2; v14 = v14 >> 8 | v14 << 24;
  v10 += v14;
  v6 ^= v10; v6 = v6 >> 7 | v6 << 25;
  v3 += v7;
  v15 ^= v3; v15 = v15 >> 16 | v15 << 16;
  v11 += v15;
  v7 ^= v11; v7 = v7 >> 12 | v7 << 20;
  v3 += v7;
  v15 ^= v3; v15 = v15 >> 8 | v15 << 24;
  v11 += v15;
  v7 ^= v11; v7 = v7 >> 7 | v7 << 25;
  v1 += v6;
  v2 += v7;
  v13 ^= v2; v13 = v13 >> 16 | v13 << 16;
  o[0] = v10; o[1] = v11; o[2] = v0; o[3] = v1; o[4] = v2; o[5] = v3; o[6] = v4; o[7] = v5; o[8] = v6; o[9] = v7; o[10] = v12; o[11] = v13; o[12] = v14; o[13] = v15; o[14] = v8; o[15] = v9; o[16] = cv[0]; o[17] = cv[1]; o[18] = cv[2]; o[19] = cv[3]; o[20] = cv[4]; o[21] = cv[5]; o[22] = cv[6]; o[23] = cv[7];
}
void b3_absorb(u32 *out, const u32 *cv, const u32 *in, u32 shape);   // 8 words out; shape = blocks << 16 | flags << 8 | length, the last two for the last block
