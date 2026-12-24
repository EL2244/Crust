// written by sha256_asm.py. pre: words 0-7 the state after round 5 with word 5 taken as 0, 8-15 the chaining value, then these.
#define SHA256_PRE16 24
#define SHA256_EARLY16(pre, w0, w1, w2, w3) pre[16] = s0(w2)+w1+0x1fe0000u; pre[18] = s0(w1)+w0; pre[19] = s0(w3)+w2; pre[22] = s0(pre[16]);
#define SHA256_LATE16(pre, w3, w4) pre[17] = s1(pre[16])+s0(w4)+w3; pre[20] = w4; pre[21] = s1(pre[17]); pre[23] = s0(pre[17]);
#define SHA256_PRE24 21
#define SHA256_EARLY24(pre, w0, w1, w2, w3) pre[16] = s0(w1)+w0; pre[17] = s0(w2)+w1+0x1d60000u; pre[18] = s0(w3)+w2;
#define SHA256_LATE24(pre, w3, w4) pre[19] = s0(w4)+w3; pre[20] = w4;
