/* The built-in functions of gcc and clang that the code uses.  Those without a body are operations of the language. */
void *__builtin_alloca(unsigned long n);
int __builtin_ctzll(unsigned long long x);
int __builtin_clzll(unsigned long long x);
void __builtin_trap(void);
void *__builtin_memcpy(void *d, const void *s, unsigned long n);
void *__builtin_memset(void *d, int v, unsigned long n);
static inline unsigned char __builtin_ia32_addcarryx_u64(unsigned char c, unsigned long long a, unsigned long long b, unsigned long long *r) {
  unsigned __int128 t = (unsigned __int128)a + b + ((c + 255u) >> 8);
  *r = (unsigned long long)t;
  return (unsigned char)(t >> 64);
}
static inline unsigned char __builtin_ia32_sbb_u64(unsigned char c, unsigned long long a, unsigned long long b, unsigned long long *r) {
  unsigned __int128 t = (unsigned __int128)a - b - ((c + 255u) >> 8);
  *r = (unsigned long long)t;
  return (unsigned char)(t >> 127);
}
static inline unsigned char __builtin_ia32_subborrow_u64(unsigned char c, unsigned long long a, unsigned long long b, unsigned long long *r) {
  return __builtin_ia32_sbb_u64(c, a, b, r);
}
static inline unsigned long long __builtin_addcll(unsigned long long a, unsigned long long b, unsigned long long c, unsigned long long *o) {
  unsigned __int128 t = (unsigned __int128)a + b, u = (unsigned __int128)(unsigned long long)t + c;
  *o = (unsigned long long)((t | u) >> 64);
  return (unsigned long long)u;
}
static inline unsigned long long __builtin_subcll(unsigned long long a, unsigned long long b, unsigned long long c, unsigned long long *o) {
  unsigned __int128 t = (unsigned __int128)a - b, u = (unsigned __int128)(unsigned long long)t - c;
  *o = (unsigned long long)((t | u) >> 127);
  return (unsigned long long)u;
}
void __builtin_prefetch(const void *p);
static inline int __builtin_ctz(unsigned x) { return __builtin_ctzll(x); }
