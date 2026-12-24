// Numbers with a mantissa of 224 bits. Products are cut, never rounded.
typedef struct { u32 m[7]; i32 e; } big;   // 0.m times 2^e
void product16(big *a, const u32 *v);
NI void normal(big *a) { u32 s = __clz(a->m[6] | 1); a->e -= s; for (int i = 6; i; i--) a->m[i] = a->m[i] << s | a->m[i - 1] >> 1 >> 31 - s; a->m[0] <<= s; }
NI void product(big *a, const u32 *v, int n) { for (; n; n -= 16, v += 16) product16(a, v), normal(a); }
#ifdef ASM_MANTISSAS
void mantissas(u32 *a, const u32 *b);
#else
NI void mantissas(u32 *a, const u32 *b) {
  u32 r[14] = {0};
  for (int i = 0; i < 7; i++) { u32 c = 0; for (int j = 0; j < 7; j++) { u64 t = (u64)a[j] * b[i] + r[i + j] + c; r[i + j] = t; c = t >> 32; } r[i + 7] = c; }
  copy(a, r + 7, 28);
}
#endif
NI void times(big *a, const big *b) { mantissas(a->m, b->m); a->e += b->e; normal(a); }
