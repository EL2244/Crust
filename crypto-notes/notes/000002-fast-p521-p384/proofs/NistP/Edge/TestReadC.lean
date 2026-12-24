import NistP.Edge.Include
/-! # Texts that the parser of C refuses -/
namespace NistP.Edge.C

def accepted (t : String) : Bool := (reading (switches "gcc13 x86 optimised") (("a.c", t) :: system)).toBool

#guard accepted "#include <stdint.h>\n#define F(a, b) a ## b\nint F(f, 1)(int a) { return a++, a; }\n"
#guard accepted "void f(unsigned char *a, const unsigned char *b) { __builtin_memcpy(a, b, 8); __builtin_memset(a + 8, 0, 8); }\n"

-- structures by value and with padding, enumerations, designators
#guard ["struct s { int a; }; int f(struct s x) { return x.a; }\n",
  "int f(void) { int a[2] = {[1] = 1}; return a[0]; }\n",
  "struct s { char a; int b; }; int f(void) { struct s x = {1}; return x.b; }\n",
  "int f(void) { enum { a, b }; return b; }\n",
  "enum e { a = 1 }; int f(void) { return a; }\n",
  "struct s { int a; }; struct s g(void); int f(void) { return g().a; }\n",
  "struct s { char a; long b; }; void f(struct s *p, const struct s *q) { *p = *q; }\n",
  "struct s { char a; long b; }; long f(void) { struct s x; x.b = 1; return x.b; }\n"].all accepted
#guard !accepted "struct s { char a; long b; }; void f(struct s *p) { __builtin_memset(p, 0, 16); }\n"
-- an initialiser clears members, not padding; that of a static object is unset too; no cast to a structure that is aligned more strictly
#guard ["struct s x = {1};", "struct s x = (struct s){1};"].all fun d =>
  let fills (t : String) := ((reading (switches "gcc13 x86 optimised") (("a.c", t ++ " long f(void) { " ++ d ++ " return x.b; }\n") :: system)).toOption.map (·.prog.funcs))
  fills "struct s { int a; long b; };" != fills "struct s { int a, c; long b; };"
#guard ((reading (switches "gcc13 x86 optimised") (("a.c", "struct s { char a; long b; }; static const struct s x = {1, 2}; long f(void) { return x.b; }\n") :: system)).toOption.any
  (·.prog.data.any (·.2.any (· matches .pad 7))))
#guard ["typedef struct __attribute__((may_alias)) { _Alignas(16) unsigned long a[2]; } t; unsigned long f(unsigned long *p) { return ((t *)p)->a[0]; }\n",
  "struct s { int a[2]; }; typedef struct __attribute__((may_alias)) { long a; } t; long f(struct s *p) { return ((t *)p)->a; }\n"].all (!accepted ·)

def refused : List String := [
  "int f(void) { return 1; } /* ??/ */\n",
  "unsigned __int128 f(unsigned __int128 *p) { return *p++; }\n",
  "void f(unsigned __int128 *p) { *p++ = 1; }\n",
  "int f(void) { re\\\nturn 1; }\n",
  "// a \\\nint f(void) { return 1; }\n",
  "/* *\\\n/ int f(void) { return 1; } /* */\n",
  "int f(void) <% return 1; %>\n",
  "%:define A 1\nint f(void) { return A; }\n",
  "int f(void) { return L'a'; }\n",
  "int f(void) { return 1'0; }\n",
  "int f(void) { return 0xe+1; }\n",
  "int f(void) { return 0b1; }\n",
  "int f(void) { return 1.0; }\n",
  "int f(void) { return 08; }\n",
  "int f(void) { return 9223372036854775808; }\n",
  "#ifdef linux\n#endif\nint f(void) { return 1; }\n",
  "#if INT8_MAX\n#endif\nint f(void) { return 1; }\n",
  "#ifdef __SSE3__\n#endif\nint f(void) { return 1; }\n",
  "#if __has_builtin(__builtin_x)\n#endif\nint f(void) { return 1; }\n",
  "#define int long\nint f(void) { return 1; }\n",
  "#define __x86_64__ 2\nint f(void) { return 1; }\n",
  "#undef __GNUC__\nint f(void) { return 1; }\n",
  "#define A 1\n#define A 2\nint f(void) { return A; }\n",
  "#define A(...) 1\nint f(void) { return A(); }\n",
  "#define D defined(FASTP_X)\n#if D\n#endif\nint f(void) { return 1; }\n",
  "#line 3\nint f(void) { return 1; }\n",
  "#pragma pack(1)\nint f(void) { return 1; }\n",
  "_Pragma(\"pack(1)\") int f(void) { return 1; }\n",
  "#include_next <stdint.h>\nint f(void) { return 1; }\n",
  "#define H <stdint.h>\n#include H\nint f(void) { return 1; }\n",
  "#include <stdio.h>\nint f(void) { return 1; }\n",
  "#if 1\nint f(void) { return 1; }\n",
  "#define F(x) x\nint f(void) { return F(\n#define A\n1); }\n",
  "#define F(x) x\nint f(void) { return F\n#define A\n(1); }\n",
  "#if -1 < 0\n#endif\nint f(void) { return 1; }\n",
  "#if 1 ? 1 : 0\n#endif\nint f(void) { return 1; }\n",
  "int f(void) { return __LINE__; }\n",
  "#define P(a, b) a ## b\nint f(void) { return P(+, /) 1; }\n",
  "#error a\nint f(void) { return 1; }\n",
  "#if 0\n#elifdef FASTP_A\n#endif\nint f(void) { return 1; }\n",
  "int linux(void) { return 1; }\n",
  "int f(int unix) { return unix; }\n",
  "int strlen(void) { return 1; }\n",
  "int __f(void) { return 1; }\n",
  "int f(int (*INT8_C)(int)) { return INT8_C(1); }\n",
  "void *memcpy(void *a, const void *b, unsigned long n) { return a; }\n",
  "void *__builtin_memcpy(void *a, const void *b, unsigned long n) { return a; }\n",
  "int f(void) { return 1; } int f(void) { return 2; }\n",
  "int f(int a); long f(int a) { return 1; }\n",
  "int f(void) { int asm = 1; return asm; }\n",
  "int f(void) { return g(); }\n",
  "unsigned xgetbv(unsigned a, int b) { return 1; }\n",
  "int f(int a) { return a++ + a; }\n",
  "int f(int a) { a = a++; return a; }\n",
  "int f(int *p, int i) { p[i] = i++; return i; }\n",
  "int g(int a, int b); int f(int a) { return g(a++, a); }\n",
  "int g(int *p); int f(int *p) { return g(p) + *p; }\n",
  "int g(int *p); int f(int *p) { *p += g(p); return 0; }\n",
  "int f(int *p) { *p = (*p)++; return 0; }\n",
  "int g(void); int f(void) { return g() - g(); }\n",
  "int g(void); int f(void) { int a[2] = {g(), g()}; return a[0]; }\n",
  "int f(int *p, int *q) { p[(*q)++] = 1; return 0; }\n",
  "int f(int a) { return (a = 1) << a; }\n",
  "int g(int *p); int f(int *p) { p[*p] = g(p); return 0; }\n",
  "int f(void) { int a[2] = {1, a[0]}; return a[1]; }\n",
  "int f(int a) { switch (a) { case 1: a = 2; case 2: a = 3; } return a; }\n",
  "int f(int a) { switch (a) { case 1: { case 2: a = 3; } } return a; }\n",
  "int f(int a) { while (a) switch (a) { case 1: continue; } return a; }\n",
  "int f(int a) { switch (a) { a = 1; case 1: break; } return a; }\n",
  "int f(int a) { switch (a) { case 1: if (a) break; case 2: a = 1; } return a; }\n",
  "int f(int a) { switch (a) { case 1 ... 3: break; } return a; }\n",
  "int f(int a) { goto b; b: return a; }\n",
  "int f(int a) { break; return a; }\n",
  "int f(int a) { return ({ a + 1; }); }\n",
  "int f(int a) { return a ?: 1; }\n",
  "int f(int a) { __asm__(\"nop\"); return a; }\n",
  "int f(int a) { __asm__(\"\" : \"=r\"(a)); return a; }\n",
  "int f(int a) { __asm__(\"\" : \"+r\"(a) : \"0\"(1)); return a; }\n",
  "int f(int a) { __asm__ goto(\"\" : : : : b); return a; }\n",
  "int a; int f(void) { return a; }\n",
  "static int a = 1; int f(void) { return a; }\n",
  "extern const int a; int f(void) { return a; }\n",
  "int f(void) { static int a = 0; return a++; }\n",
  "union u { int a; char b; }; int f(void) { union u x; x.a = 1; return x.b; }\n",
  "struct s { int a : 3; }; int f(void) { return 1; }\n",
  "struct s { int a; } __attribute__((packed)); int f(void) { return 1; }\n",
  "struct s { int a[]; }; int f(void) { return 1; }\n",
  "double f(void) { return 1; }\n",
  "_Bool f(void) { return 1; }\n",
  "int f() { return 1; }\n",
  "int f(int a, ...) { return a; }\n",
  "int f(void) __attribute__((constructor));\n",
  "__attribute__((const)) int f(void);\n",
  "__attribute__((section(\".init\"))) int f(void) { return 1; }\n",
  "int f(void) { int a __attribute__((cleanup(f))) = 1; return a; }\n",
  "typedef int t __attribute__((mode(QI))); int f(void) { return 1; }\n",
  "int f(char *p) { return *(int *)p; }\n",
  "int f(void *p) { int *q = p; return *q; }\n",
  "int f(const int *p) { int *q = p; return *q = 1; }\n",
  "int f(const char *p) { *(char *)p = 1; return 0; }\n",
  "int f(const int *p) { *p = 1; return 0; }\n",
  "int f(long *p) { long long *q = p; return 0; }\n",
  "int f(int *p, int *q) { return p < q; }\n",
  "long f(int *p, int *q) { return p - q; }\n",
  "int f(int *p, int *q) { return p == q; }\n",
  "int f(int *p) { return (int)p; }\n",
  "int f(int a) { return *(char *)a; }\n",
  "int g(void); int f(void) { return *(char *)g; }\n",
  "int g(int a); int f(void) { return ((int (*)(void))g)(); }\n",
  "int f(int *p) { return 1[p]; }\n",
  "int f(void) { int a[2][2] = {1, 2, 3, 4}; return 0; }\n",
  "int f(void) { return (int){1}; }\n",
  "int f(void) { return 'ab'; }\n",
  "int f(void) { return '\\xff'; }\n",
  "int f(void) { int *restrict p = 0; return 0; }\n",
  "int f(int *restrict p, int **q) { return **q; }\n",
  "int f(int n) { int a[n]; return 0; }\n",
  "int f(void) { int g(void); return g(); }\n",
  "int f(void) { struct s { int a; } x; return 0; }\n",
  "void f(void) { return 1; }\n",
  "int f(void) { return sizeof(void); }\n",
  "int f(void *p) { return *p; }\n",
  "int f(void *p) { p++; return 0; }\n",
  "int abs(int a) { return 7; }\n",
  "unsigned f(void) { unsigned a, d; __asm__(\"xgetbv\" : \"=a\"(a), \"=d\"(d) : \"c\"(0)); return a; }\n",
  "inline int f(void) { return 1; }\n",
  "int f(void) { register int a = 1; return a; }\n",
  -- forms that compilers read otherwise
  "#ifdef __EDGE_CPUID\n#endif\nint f(void) { return 1; }\n",
  "#include <cpuid.h>\n#ifdef __cpuid\n#endif\nint f(void) { return 1; }\n",
  "#include <stdint.h>\n#define S(x) #x\nint f(void) { return sizeof S(NULL); }\n",
  "#define S(x) #x\nint f(void) { return sizeof S(__LINE__); }\n",
  "#define A zero_call_used_regs\n#if __has_attribute(A)\n#endif\nint f(void) { return 1; }\n",
  "#define F(x) x\n#if F(defined(FASTP_A))\n#endif\nint f(void) { return 1; }\n",
  "#include <stdint.h>\nvoid f(uint8_t *d, int n, uint8_t a[restrict n]) { d[0] = a[0]; }\n",
  "typedef unsigned long v __attribute__((vector_size(32)));\nvoid f(v *p) { *p = *p ^ 1; }\n",
  "typedef unsigned long v __attribute__((vector_size(32)));\nunsigned long f(void) { v a[2] = {1, 2}; return a[0][0]; }\n",
  "unsigned f(unsigned *v) { unsigned i = 0; __asm__ volatile(\"xgetbv\" : \"=a\"(i), \"=d\"(v[i & 1]) : \"c\"(0)); return 0; }\n",
  "unsigned f(void) { unsigned a, d; __asm__ volatile(\"xgetbv\" : \"=a\"(a), \"=d\"(d) : \"c\"((char)0)); return a; }\n",
  "__attribute__((target(\"bmi2\"))) int f(int a) { return a; }\n",
  "int f(void) { __asm__ volatile(\"vpxord {%%|}xmm16, {%%|}xmm16, {%%|}xmm16\" : : : \"xmm16\"); return 1; }\n",
  "long labs(long a) { return 7; }\n",
  "int ffsl(long a) { return 7; }\n",
  "struct s { long a[2]; }; struct s g(long *p); long f(void) { struct s x = g(&x.a[0]); return x.a[0]; }\n",
  "int f(int k) { switch (k & 1) { case 1: default: return 1; } }\n",
  "static void g(unsigned long *const *pp) { **pp = 2; }\nstatic unsigned long k(unsigned long *restrict p, unsigned long *const *pp) { *p = 1; g(pp); return *p; }\nunsigned long f(void) { unsigned long x = 0, *q = &x; return k(&x, &q); }\n",
  "static unsigned long k(unsigned long *restrict p, unsigned long *q) { p = q; *p = 1; return *q; }\nunsigned long f(void) { unsigned long x = 0; return k(&x, &x); }\n",
  "#include <string.h>\nint f(const int *p) { int *q; memcpy(&q, &p, 8); *q = 1; return 0; }\n",
  "#include <stdint.h>\nuint32_t f(uint32_t *q) { uint64_t *p = (uint64_t *)(uintptr_t)q; *q = 1; *p = 2; return *q; }\n",
  "int f(long n) { unsigned long k = 0; char a[k]; return 0; }\n",
  "int f(int *a) { return a[a[0]++]; }\n",
  "static int g(int a); int f(int a) { return g(a); }\n",
  "struct s { long a; } __attribute__((aligned(4))); int f(void) { return 1; }\n",
  "int f(void) { long a __attribute__((aligned(4))) = 1; return a; }\n"]

#guard !refused.any accepted

/-! Assembly by the table, and forms beside it: texts that are read, and their neighbours that are not. -/
def near (t : String) (sw := "gcc13 x86 optimised") : Bool := (reading (switches sw) (("a.c", "#include <stdint.h>\n#include <stddef.h>\n" ++ t) :: system)).toBool

def readNear : List String := [
  "typedef union { uint32_t h[2]; uint64_t w; } u;\nstatic uint64_t g(uint32_t *a, uint64_t *b) { *b = 0; *a = 1; return *b; }\nuint64_t f(void) { u x; x.w = 0; x.h[0] = 1; return x.w; }\n",
  "uint64_t f(const uint64_t *a, const uint64_t *k, size_t i) { uint64_t x; __asm__(\"mov{q (%1,%2,8), %0| %0, [%1 + %2 * 8]}\" : \"=r\"(x) : \"r\"(a), \"l\"(i), \"m\"(a[i])); return x; }\n",
  "uint64_t f(const uint64_t *a, const uint64_t *k, size_t i) { uint64_t x; __asm__(\"mov{q %c2(,%1,1), %0| %0, [%1 * 1 + %c2]}\" : \"=r\"(x) : \"l\"(a), \"i\"(8), \"m\"(a[1])); return x; }\n",
  "uint64_t f(uint64_t lo, uint64_t hi, uint64_t a, uint64_t b) { __asm__(\"add {%2, %0|%0, %2}\\n\\tadc {%3, %1|%1, %3}\" : \"+&r\"(lo), \"+r\"(hi) : \"rme\"(a), \"rme\"(b) : \"cc\"); return hi; }\n",
  "uint64_t f(uint64_t a, uint64_t b) { uint64_t lo = 0, hi = 0, top; __asm__(\"mul %4\\n\\tadd {%2, %0|%0, %2}\\n\\tadc {%3, %1|%1, %3}\" : \"+r\"(lo), \"+r\"(hi), \"+a\"(b), \"=&d\"(top) : \"r\"(a) : \"cc\"); return hi; }\n",
  "uint64_t f(uint64_t a, uint64_t b) { uint64_t v[2]; __asm__(\"mul{q|} %3\" : \"=a\"(v[0]), \"=d\"(v[1]) : \"0\"(b), \"rm\"(a) : \"cc\"); return v[0]; }\n",
  "uint64_t f(void) { uint64_t a[1] = {1}; __asm__ volatile(\"\" : \"+r\"(a[0])); return a[0]; }\n",
  "#include <string.h>\nstruct s { long a; };\nstatic int g(int *p) { *p = 1; return 1; }\nstatic int h(int *p) { char a[8]; struct s c[2], b = {1}; memset(a + 1, 0, 4); return 0; }\nint f(int *p) { return *p + h(p); }\n",
  "#include <string.h>\nstruct s { long a; };\nstatic int g(int *p) { *p = 1; return 1; }\nstatic int h(int *p) { char a[8]; struct s c[2], b = {1}; c[1] = b; return 0; }\nint f(int *p) { return *p + h(p); }\n",
  "#include <string.h>\nstruct s { long a; };\nstatic int g(int *p) { *p = 1; return 1; }\nstatic int h(int *p) { char a[8]; struct s c[2], b = {1}; (void)__builtin_alloca(8); return 0; }\nint f(int *p) { return *p + h(p); }\n",
  "typedef union { uint64_t a; uint64_t b; } u;\nuint64_t f(void) { u x = {1}; return x.a; }\n"]

def refusedNear : List String := [
  "typedef union { uint32_t h[2]; uint64_t w; } u;\nstatic uint64_t g(uint32_t *a, uint64_t *b) { *b = 0; *a = 1; return *b; }\nuint64_t f(void) { u x; uint64_t y; return g(x.h, &y); }\n",
  "typedef union { uint32_t h[2]; uint64_t w; } u;\nstatic uint64_t g(uint32_t *a, uint64_t *b) { *b = 0; *a = 1; return *b; }\nuint64_t f(void) { u x; uint32_t y; return g(&y, &x.w); }\n",
  "typedef union { uint32_t h[2]; uint64_t w; } u;\nstatic uint64_t g(uint32_t *a, uint64_t *b) { *b = 0; *a = 1; return *b; }\nuint64_t f(void) { u x; uint64_t y; return g(&x.h[1], &y); }\n",
  "uint64_t f(const uint64_t *a, const uint64_t *k, size_t i) { uint64_t x; __asm__(\"mov{q (%1,%2,8), %0| %0, [%1 + %2 * 8]}\" : \"=r\"(x) : \"r\"(a), \"l\"(k[0] & 3), \"m\"(a[0])); return x; }\n",
  "uint64_t f(const uint64_t *a, const uint64_t *k, size_t i) { uint64_t x; __asm__(\"mov{q (%1,%2,8), %0| %0, [%1 + %2 * 8]}\" : \"=r\"(x) : \"r\"(k), \"l\"(i), \"m\"(a[i])); return x; }\n",
  "uint64_t f(const uint8_t *a, const uint64_t *k, size_t i) { uint64_t x; __asm__(\"mov{q (%1,%2,8), %0| %0, [%1 + %2 * 8]}\" : \"=r\"(x) : \"r\"(a), \"l\"(i), \"m\"(a[8 * i])); return x; }\n",
  "uint64_t f(const uint64_t *a, const uint64_t *k, size_t i) { uint64_t x; __asm__(\"mov{q (%1,%2,8), %0| %0, [%1 + %2 * 8]}\" : \"=r\"(x) : \"r\"(a), \"l\"((uint32_t)i), \"m\"(a[(uint32_t)i])); return x; }\n",
  "uint64_t f(const uint64_t *a, const uint64_t *k, size_t i) { uint64_t x; __asm__(\"mov{q %c2(,%1,1), %0| %0, [%1 * 1 + %c2]}\" : \"=r\"(x) : \"l\"(a), \"i\"(16), \"m\"(a[1])); return x; }\n",
  "uint64_t f(const uint64_t *a, const uint64_t *k, size_t i) { uint64_t x; __asm__(\"mov{q %c2(,%1,1), %0| %0, [%1 * 1 + %c2]}\" : \"=r\"(x) : \"l\"(a), \"i\"(4 * i), \"m\"(a[i])); return x; }\n",
  "uint64_t f(uint32_t lo, uint32_t hi, uint32_t a, uint32_t b) { __asm__(\"add {%2, %0|%0, %2}\\n\\tadc {%3, %1|%1, %3}\" : \"+&r\"(lo), \"+r\"(hi) : \"rme\"(a), \"rme\"(b) : \"cc\"); return hi; }\n",
  "uint64_t f(uint32_t a, uint32_t b) { uint32_t lo = 0, hi = 0, top; __asm__(\"mul %4\\n\\tadd {%2, %0|%0, %2}\\n\\tadc {%3, %1|%1, %3}\" : \"+r\"(lo), \"+r\"(hi), \"+a\"(b), \"=&d\"(top) : \"r\"(a) : \"cc\"); return hi; }\n",
  "uint64_t f(uint64_t a, uint64_t b) { uint64_t v[2], i = 0; __asm__(\"mul{q|} %3\" : \"=a\"(i), \"=d\"(v[i & 1]) : \"0\"(b), \"rm\"(a) : \"cc\"); return v[0]; }\n",
  "uint64_t f(uint64_t a, uint64_t b) { uint64_t r; __asm__(\"mul{q|} %3\" : \"=a\"(r), \"=d\"(r) : \"0\"(b), \"rm\"(a) : \"cc\"); return r; }\n",
  "uint64_t f(uint64_t a, uint64_t b) { uint64_t v[2]; __asm__(\"mul{q|} %3\" : \"=a\"(v[0]), \"=d\"(*v) : \"0\"(b), \"rm\"(a) : \"cc\"); return v[0]; }\n",
  "void f(uint64_t *p, uint64_t *q, uint64_t a) { __asm__(\"mul{q|} %3\" : \"=a\"(*p), \"=d\"(*q) : \"0\"(a), \"rm\"(a) : \"cc\"); }\n",
  "uint64_t f(uint64_t a, uint64_t b) { uint64_t lo; uint8_t hi; __asm__(\"mul{q|} %3\" : \"=a\"(lo), \"=d\"(hi) : \"0\"(b), \"rm\"(a) : \"cc\"); return hi; }\n",
  "uint64_t f(uint64_t a, uint64_t b) { uint64_t lo, hi; __asm__(\"mul{q|} %3\" : \"=a\"(lo), \"=d\"(hi) : \"0\"(b), \"rm\"(a) : \"cc\", \"rbx\"); return hi; }\n",
  "uint64_t f(uint64_t a, uint64_t b) { uint64_t lo, hi; __asm__(\"mul{q|} %3\" : \"=a\"(lo), \"=d\"(hi) : \"0\"(b), \"rm\"(a)); return hi; }\n",
  "uint64_t f(uint64_t a, uint64_t b) { uint64_t l, h; __asm__(\"mulx {%3, %0, %1|%1, %0, %3}\" : \"=r\"(l), \"=&r\"(h) : \"d\"(a), \"rm\"(b)); return l ^ h; }\n",
  "uint64_t f(uint64_t a, uint64_t b) { uint64_t r; unsigned o; __asm__(\"adds %0, %x2, %x3\" : \"=r\"(r), \"=@cccs\"(o) : \"r\"(a), \"r\"(b)); return r + o; }\n",
  "void f(void) { __asm__ volatile(\"vmovd {%0, %%xmm16|xmm16, %0}\" : : \"r\"(0) : \"xmm16\"); }\n",
  "void f(uint64_t *a) { __asm__ volatile(\"\" : \"+r\"(a[0])); }\n",
  "#include <string.h>\nstruct s { long a; };\nstatic int g(int *p) { *p = 1; return 1; }\nstatic int h(int *p) { char a[8]; struct s c[2], b = {1}; memset(a + g(p), 0, 4); return 0; }\nint f(int *p) { return *p + h(p); }\n",
  "#include <string.h>\nstruct s { long a; };\nstatic int g(int *p) { *p = 1; return 1; }\nstatic int h(int *p) { char a[8]; struct s c[2], b = {1}; c[g(p)] = b; return 0; }\nint f(int *p) { return *p + h(p); }\n",
  "#include <string.h>\nstruct s { long a; };\nstatic int g(int *p) { *p = 1; return 1; }\nstatic int h(int *p) { char a[8]; struct s c[2], b = {1}; (void)__builtin_alloca(g(p)); return 0; }\nint f(int *p) { return *p + h(p); }\n",
  "typedef union { uint64_t a; uint64_t b; } u;\nuint64_t f(void) { u x = {1, 2}; return x.a; }\n",
  "typedef union { uint32_t *a; uint64_t *p; } u;\nuint32_t f(uint32_t *q) { u v; v.a = q; *q = 1; *v.p = 2; return *q; }\n",
  "static uint64_t g(uint32_t a) { return a; }\ntypedef union { uint64_t (*a)(uint32_t); uint64_t (*b)(uint64_t); } u;\nuint64_t f(uint64_t x) { u v; v.a = g; return v.b(x); }\n",
  "void f(unsigned __int128 *d, const unsigned __int128 *s) { *d = *s; }\n",
  "typedef union { uint64_t h[2]; unsigned __int128 w; } u;\nuint64_t f(const u *s) { return (uint64_t)s->w; }\n",
  "struct s { unsigned __int128 *p; };\nuint64_t f(const struct s *s) { return (uint64_t)*s->p; }\n",
  "int f(uint64_t a, int64_t b) { unsigned long r; return __builtin_add_overflow(a, b, &r); }\n"]

#guard readNear.all near && !refusedNear.any near
#guard near "void f(uint64_t a) { __asm__ volatile(\"vmovd {%0, %%xmm16|xmm16, %0}\" : : \"r\"(0) : \"xmm16\"); }\n" "gcc13 x86Avx512 optimised"
#guard ![
  "void f(uint64_t a) { __asm__ volatile(\"vmovd {%0, %%xmm16|xmm16, %0}\" : : \"r\"((uint32_t)a) : \"xmm16\"); }\n",
  "void f(uint64_t a) { __asm__ volatile(\"vmovd {%0, %%xmm16|xmm16, %0}\" : : \"r\"(0)); }\n",
  "void f(uint64_t a) { __asm__ volatile(\"vmovd {%0, %%xmm16|xmm16, %0}\" : : \"r\"(0) : \"xmm17\"); }\n"].any (near · "gcc13 x86Avx512 optimised")

#guard [("x", true), ("g(a)", false)].all fun (y, ok) => ok == near ("#include <immintrin.h>\nstatic __m256i g(uint64_t *p) { *p += 1; return _mm256_setzero_si256(); }\n" ++
  "void f(uint64_t *a) { __m256i x = g(a); x = _mm256_rol_epi64(" ++ y ++ ", 3); }\n") "gcc13 x86Avx512 optimised"

/-! The moves that keep words in vector registers. -/
def parks (t : String) : Bool := near ("typedef uint64_t v __attribute__((vector_size(16)));\n#define Q \"movq {%1, %0|%0, %1}\"\n#define L \"lea {%1, %0|%0, %1}\"\n" ++
  "#define N __attribute__((noinline))\n#define B __asm__(\"xor {%%|}rbx, {%%|}rbx\" : : : \"rbx\", \"cc\");\n#define G size_t n = 4; uint64_t a[n]; a[0] = 1;\n" ++ t)

#guard [
  "uint64_t f(const uint64_t *p) { v h; __asm__(Q : \"=x\"(h) : \"r\"(p)); __asm__(Q : \"=r\"(p) : \"x\"(h)); return *p; }\n",
  "int f(int (*const *g)(void)) { return ((__typeof__(*(*g)) *)({ v h; uint64_t r; __asm__(Q : \"=x\"(h) : \"m\"(*g)); __asm__(Q : \"=r\"(r) : \"x\"(h)); r; }))(); }\n",
  "uint64_t f(void) { uint64_t a[2] = {1, 2}; return ({ __typeof__(&*(a)) p; __asm__(L : \"=r\"(p) : \"m\"(*(a))); p; })[1]; }\n",
  "size_t f(void) { size_t i; __asm__(\"xor %k0, %k0\" : \"=r\"(i) : : \"cc\"); __asm__(\"lfence\" : \"+r\"(i) : : \"memory\"); return i; }\n",
  "N void f(void) { __asm__(\"xor {%%|}rbx, {%%|}rbx\" : : : \"rbx\", \"r12\", \"cc\"); __asm__(\"lfence\" : : : \"memory\"); }\n",
  "N void g(void) { G } N void f(void) { g(); B } void f1(void) { G f(); }\n",
  "uint64_t f(const uint64_t *p) { __typeof__(p) q = p; return *q; }\n"].all parks
#guard ![
  "uint64_t f(const uint32_t *q, const uint64_t *p) { v h; __asm__(Q : \"=x\"(h) : \"r\"(q)); __asm__(Q : \"=r\"(p) : \"x\"(h)); return *p; }\n",
  "uint64_t f(uint64_t q, const uint64_t *p) { v h; __asm__(Q : \"=x\"(h) : \"r\"(q)); __asm__(Q : \"=r\"(p) : \"x\"(h)); return *p; }\n",
  "uint64_t f(const uint32_t *q, const uint64_t *p) { v h; __asm__(Q : \"=x\"(h) : \"r\"(p)); __asm__(Q : \"=x\"(h) : \"r\"(q)); __asm__(Q : \"=r\"(p) : \"x\"(h)); return *p; }\n",
  "uint64_t f(const uint32_t *q, const uint64_t *p) { v h, g; __asm__(Q : \"=x\"(h) : \"r\"(p)); __asm__(Q : \"=x\"(g) : \"r\"(q)); h = g; __asm__(Q : \"=r\"(p) : \"x\"(h)); return *p; }\n",
  "uint32_t f(uint32_t p) { v h; __asm__(Q : \"=x\"(h) : \"r\"(p)); return p; }\n",
  "uint32_t f(uint32_t p) { v h; __asm__(Q : \"=x\"(h) : \"m\"(p)); return p; }\n",
  "uint32_t f(uint64_t p) { v h; uint32_t r; __asm__(Q : \"=x\"(h) : \"r\"(p)); __asm__(Q : \"=r\"(r) : \"x\"(h)); return r; }\n",
  "uint64_t f(uint64_t p) { v h = {p, p}; __asm__(Q : \"=r\"(p) : \"x\"(h)); return p; }\n",
  "uint64_t f(uint64_t p) { v h; __asm__(Q : \"=x\"(h) : \"r\"(p) : \"rax\"); return p; }\n",
  "uint64_t f(uint64_t p) { v h; __asm__(\"movq {%0, %1|%1, %0}\" : \"=x\"(h) : \"r\"(p)); return p; }\n",
  "uint64_t f(uint64_t p) { v h; __asm__(Q : \"=x\"(h) : \"r\"(p++)); return p; }\n",
  "int f(int (*const *g)(void)) { return ((int (*)(int))({ v h; uint64_t r; __asm__(Q : \"=x\"(h) : \"m\"(*g)); __asm__(Q : \"=r\"(r) : \"x\"(h)); r; }))(1); }\n",
  "int f(const uint64_t *g) { return ((int (*)(void))({ v h; uint64_t r; __asm__(Q : \"=x\"(h) : \"m\"(*g)); __asm__(Q : \"=r\"(r) : \"x\"(h)); r; }))(); }\n",
  "int f(int (*const *g)(void)) { return ((int (*)(void))(({ v h; uint64_t r; __asm__(Q : \"=x\"(h) : \"m\"(*g)); __asm__(Q : \"=r\"(r) : \"x\"(h)); r; }) + 1))(); }\n",
  "uint64_t f(uint64_t *a) { return ({ uint64_t *p; __asm__(L : \"=r\"(p) : \"m\"(*(a))); p; })[1]; }\n",
  "uint64_t f(void) { uint64_t a[2] = {1, 2}; return ({ uint64_t *p; __asm__(L : \"=r\"(p) : \"m\"(a[1])); p; })[0]; }\n",
  "uint32_t f(void) { uint64_t a[2] = {1, 2}; return ({ uint32_t *p; __asm__(L : \"=r\"(p) : \"m\"(*(a))); p; })[1]; }\n",
  "uint64_t f(void) { return ({ uint64_t a[2] = {1, 2}; uint64_t *p = a; p; })[1]; }\n",
  "uint64_t f(uint64_t a) { return ({ if (a) return 1; a; }); }\n",
  "uint64_t f(uint64_t a) { return ({ uint64_t r = a++; r; }) + a; }\n",
  "size_t f(void) { size_t i; __asm__(\"xor %k0, %k0\" : \"=r\"(i)); return i; }\n",
  "size_t f(size_t i) { __asm__(\"lfence\" : \"=r\"(i) : : \"memory\"); return i; }\n",
  "void f(void) { __asm__(\"xor {%%|}rbx, {%%|}rbx\" : : : \"r12\", \"cc\"); }\n",
  "void f(void) { __asm__(\"xor {%%|}rbx, {%%|}rbx\" : : : \"rbx\"); }\n",
  "void f(void) { __asm__(\"xor {%%|}rbp, {%%|}rbp\" : : : \"rbp\", \"cc\"); }\n",
  "void f(void) { __asm__(\"mov x19, xzr\" : : : \"x19\"); }\n",
  "uint64_t f(uint64_t *q) { v h, w = {1, 0}; __asm__(Q : \"=x\"(h) : \"r\"(q)); h = w; __asm__(Q : \"=r\"(q) : \"x\"(h)); return *q; }\n",
  "uint64_t f(uint64_t q) { v h = {1, 0}; __asm__(Q : \"=x\"(h) : \"r\"(q)); __asm__(Q : \"=r\"(q) : \"x\"(h)); return q; }\n",
  "static uint64_t g(v h, uint64_t q) { __asm__(Q : \"=x\"(h) : \"r\"(q)); __asm__(Q : \"=r\"(q) : \"x\"(h)); return q; }\n",
  "uint64_t f(uint32_t *p) { v h; uint64_t r; __asm__(Q : \"=x\"(h) : \"r\"(p)); __asm__(Q : \"=r\"(r) : \"x\"(h)); return r; }\n",
  "uint64_t f(uint32_t *p) { return ({ v h; uint64_t r; __asm__(Q : \"=x\"(h) : \"r\"(p)); __asm__(Q : \"=r\"(r) : \"x\"(h)); r; }); }\n",
  "uint32_t f(uint32_t *p) { uint64_t r; return *(uint32_t *)({ v h; __asm__(Q : \"=x\"(h) : \"r\"(p)); __asm__(Q : \"=r\"(r) : \"x\"(h)); r; }); }\n",
  "uint32_t f(uint32_t *p) { return *(uint32_t *)({ v h; uint64_t r; __asm__(Q : \"=x\"(h) : \"r\"(p)); __asm__(Q : \"=r\"(r) : \"x\"(h)); uint64_t s = r; __asm__(Q : \"=r\"(r) : \"x\"(h)); r; }); }\n",
  "uint64_t f(uint64_t *restrict p, __typeof__(p) q) { *q = 1; return *p; }\n",
  "uint64_t f(uint64_t *restrict p) { __typeof__(p) q = p; return *q; }\n",
  "uint64_t f(uint64_t *p) { __typeof__(1ul + 1ull) *q = p; return *q; }\n",
  "uint64_t f(uint64_t *p) { __typeof__(*p) q = 1; return q; }\n",
  "uint64_t f(uint64_t *p) { __typeof__(&*(p)) q = p; return *q; }\n",
  "size_t f(void) { size_t i = 1; G __typeof__(i++, &a) q; return i; }\n",
  "size_t f(void) { G __typeof__(&a) q; return n; }\n",
  "int f(int (*g)(void), int i) { __typeof__(*(i++, g)) *q = g; return q() + i; }\n",
  "uint64_t f(uint64_t *restrict p) { uint64_t a[2] = {1, 2}; __asm__(L : \"=r\"(p) : \"m\"(*(a))); return *p; }\n",
  "void f(void) { B }\n",
  "static inline __attribute__((always_inline, noinline)) void f(void) { B }\n",
  "N void f(void) { G B }\n",
  "void g(void) { G } N void f(void) { g(); B }\n",
  "void g(void) { G } void g1(void) { g(); } N void f(void) { g1(); B }\n",
  "void g(void) { G } static void (*const t[1])(void) = {g}; N void f(void) { t[0](); B }\n",
  "void g(void) { G } N void f(void (*h)(void)) { h(); B } void f1(void) { f(g); }\n",
  "uint64_t f(uint64_t i) { (void)__builtin_constant_p(({ __asm__ volatile(\"xor %k0, %k0\" : \"=r\"(i) : : \"cc\"); i; })); return i; }\n",
  "uint64_t f(uint64_t i) { return sizeof(({ __asm__ volatile(\"xor %k0, %k0\" : \"=r\"(i) : : \"cc\"); i; })); }\n",
  "int f(int (*g)(void)) { __typeof__(*({ B g; })) *q = g; return q(); }\n",
  "typedef void noinline; static noinline g(void) { B } void f(void) { G g(); }\n",
  "static void g(void (N *h)(void)) { B } void f(void) { G g(f); }\n",
  "N void f(size_t n) { uint64_t a[1 ? 4 : n]; a[0] = 1; B }\n",
  "uint64_t f(uint64_t i) { uint64_t a[2][4 + (0 && i)]; return sizeof(a[i++]) + i; }\n",
  "void f(void) { uint64_t a[1 ? 4 : ({ uint64_t y = 1; y; })]; a[0] = 1; }\n",
  "void f(void) { void (*h)(uint64_t a[1 ? 2 : ({ uint64_t y = 1; y; })]) = 0; }\n",
  "uint64_t f(uint64_t p) { v h; __asm__(Q : \"=x\"(h) : \"r\"(p)); __asm__(Q : \"=r\"(p) : \"x\"(p)); return p; }\n",
  "__attribute__((optimize(\"wrapv\", \"O0\"))) void f(void) { }\n"].any parks
#guard ["mov x19, xzr\" : : : \"x19\", \"x20", "movi v8.16b, #0\" : : : \"v8"].all fun t => near s!"__attribute__((noinline)) void f(void) \{ __asm__(\"{t}\"); }\n" "clang aarch64 optimised"
#guard !["mov x19, xzr\" : : : \"x20", "mov x29, xzr\" : : : \"x29", "movi v8.16b, #1\" : : : \"v8", "movi v8.16b, #0\" : : : \"x19", "lfence\" : : : \"memory"].any fun t => near s!"__attribute__((noinline)) void f(void) \{ __asm__(\"{t}\"); }\n" "clang aarch64 optimised"
#guard near "void f(void) { __asm__(\"\" : : \"S\"(f)); }\n" "clang aarch64 optimised" && !near "void f(void) { __asm__(\"\" : : \"S\"(f)); }\n" "gcc13 x86 optimised"
#guard !["void f(uint64_t *p) { __asm__(\"\" : : \"S\"(p)); }\n", "void f(void (*g)(void)) { __asm__(\"\" : : \"S\"(*g)); }\n", "void f(void) { __asm__(\"\" : \"S\"(f)); }\n",
  "void f(void) { __asm__(\"bl %0\" : : \"S\"(f)); }\n"].any (near · "clang aarch64 optimised")
#guard !near "__attribute__((noinline)) void f(void) { size_t n = 4; uint64_t a[n]; a[0] = 1; __asm__(\"mov x19, xzr\" : : : \"x19\"); }\n" "clang aarch64 optimised"

/-! ## Several files, and forms of C (test/forms.py compares the results with those of the compilers) -/

c_texts forms "test/forms/a.c" "test/forms/b.c" "test/forms/forms.h"
def formed (s : String) : Program := Program.ofC (switches ("gcc13 x86 optimised room192 " ++ s)) (forms ++ system) 2
def result (P : Program) (f : String) (args : List Val) (more : List Block := []) : Option Val :=
  match run P (fun _ _ _ => none) 100000 f args ⟨#[], (P.data.map (fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)) ++ more).toArray, []⟩ with
  | some (.ok v, _) => some v
  | _ => none
#guard (((include_str "test/forms/expected.txt").splitOn "\n").filter (· != "")).all fun l => match l.splitOn " " with
  | ["skew", k, r] => let P := formed s!"skew{k}"; result P "fastp_line" [.ptr ⟨P.data.length, 0, 192, 0⟩] [⟨.replicate 192 .unset, true, 8, none⟩] == some (.int r.toNat!)
  | [f, x, r] => result (formed "skew0") f [.int x.toNat!] == some (.int r.toNat!)
  | _ => false
#guard (formed "").funcs.isEmpty && result (formed "skew0 empty:nothing") "f6" [.int 1] == some (.int 4)
#guard result (formed "skew0 empty:nothing") "f7" [.int 12345] == none && result (formed "skew0 empty:halt") "f7" [.int 12345] == none

def together (l : List String) : Bool := (reading (switches "gcc13 x86 optimised skew1")
  (l.zipIdx.map (fun t => (s!"u{t.2}.c", "#include <stdint.h>\n#include <stddef.h>\ntypedef struct { uint64_t o[4]; } box;\ntypedef struct { int a, b; } pair;\n" ++
    "typedef struct __attribute__((may_alias)) { uint64_t w; pair p; } mixed;\ntypedef struct __attribute__((may_alias)) { uint64_t w[2]; } words;\n" ++ t.1)) ++ system) l.length).toBool
#guard [["int f(box *b) { pair *p = &((mixed *)b)->p; return p->a; }\n", ""], ["uint64_t f(uint64_t *z) { return ((words *)z)->w[0]; }\n", ""],
  ["const uint64_t fastp_tab[2] = {1};\n", "extern const uint64_t fastp_tab[];\nuint64_t f(void) { return fastp_tab[1]; }\n"],
  ["int f(void) { pair p = (pair){1, 2}; return p.b; }\n", ""]].all together
#guard ![["int f(box *b) { pair *p = &((mixed *)b)->p; p->a = 1; b->o[1] = 0; return p->a; }\n", ""],
  ["int f(box *b) { pair *p = &((mixed *)b)->p; return p->a; }\n", "void g1(box *b) { b->o[1] = 0; }\n"],
  ["int f(box *b, box *c) { pair *p = &((mixed *)b)->p; p->a = 1; *b = *c; return p->a; }\n", ""],
  ["int f(box *b) { pair *p = &((mixed *)b)->p; uint64_t *w = ((words *)b)->w; p->a = 1; w[1] = 0; return p->a; }\n", ""],
  ["int f(uint64_t *z) { pair *p = &((mixed *)z)->p; p->a = 1; z[1] = 0; return p->a; }\n", ""],
  ["int f(box *b) { return ((pair *)b)->a; }\n", ""],
  ["uint64_t f(uint64_t *z) { return (2 + -(uintptr_t)z / 8 & 7); }\n", ""], ["uint64_t f(uint64_t *z) { return (-(uintptr_t)z / 8 & 7); }\n", ""],
  ["uint64_t *f(uint64_t *z, uint64_t *y) { return (y + (-(uintptr_t)z / 8 & 7)); }\n", ""], ["uint64_t *f(uint64_t *z) { return (z + (-(uintptr_t)z / 8 & 7) + 1); }\n", ""],
  ["uint64_t *f(uint64_t *z) { return (z + (-(uintptr_t)z / 8 & 7)); }\n", ""], ["uint64_t *f(uint64_t *z) { return (1 + z + (-(uintptr_t)z / 8 & 7)); }\n", ""],
  ["uint64_t *f(uint64_t *z) { return (z + (-(uintptr_t)z / 8 & 7)); }\n", "uint64_t *g1(uint64_t *z) { return (z + (-(uintptr_t)z / 8 & 7)); }\n"],
  ["const uint64_t fastp_tab[2] = {1};\n", "extern const uint32_t fastp_tab[4];\nuint32_t f(void) { return fastp_tab[1]; }\n"],
  ["extern const uint32_t fastp_tab[4];\n", "const uint64_t fastp_tab[2] = {1};\n"], ["const uint64_t fastp_tab[2] = {1};\n", "const uint64_t fastp_tab[2] = {1};\n"],
  ["static const uint64_t fastp_tab[2] = {1};\nextern const uint64_t fastp_tab[2];\n", ""],
  ["int f(void) { return 1; }\n", "long f(void);\n"], ["struct t { int a; };\n", "struct t { long a; };\n"],
  ["typedef long long v __attribute__((vector_size(16), aligned(8), may_alias));\n", ""],
  ["int f(void) { pair *p = &(pair){1, 2}; return p->a; }\n", ""], ["int f(void) { int *p = &((pair){1, 2}).b; return *p; }\n", ""],
  ["uint64_t f(void) { uint64_t *p = ((box){{1}}).o; return *p; }\n", ""], ["static box g(void) { return (box){{1}}; } uint64_t f(void) { const uint64_t *p = g().o; return *p; }\n", ""],
  ["static const int t[] = {[2] = 1, [1] = 2};\n", ""], ["static const int t[2] = {[2] = 1};\n", ""], ["size_t f(void) { return offsetof(pair, c); }\n", ""],
  ["typedef char s[sizeof(pair) > 8 ? 1 : -1];\n", ""]].any together
-- pairs of neighbours: the first is read, the second refused
#guard [("static int h(pair *p) { return p->a@; }\nstatic int g(pair x, int y) { return x.a + y; }\nint f(void) { pair x = {1, 2}; return g(x, h(&x)); }\n", "", "++"),
  ("typedef struct { uint32_t h[2]; } in;\ntypedef union { in s; uint64_t w; } u;\nuint32_t f(void) { u x = {{{1, 2}}}; return @; }\n", "x.s.h[0]", "*x.s.h"),
  ("int f(int i) { pair p = (pair){@, i}; return p.b; }\n", "i + 1", "i++"),
  ("int f(void) { int t[] = {[2] = 1, [@] = 2}; return sizeof t; }\n", "3", "1"),
  ("typedef struct __attribute__((may_alias)) { uint64_t @; } over;\nint f(box *b) { return !((over *)b)->p; }\n", "p", "*p"),
  ("typedef struct { uint64_t opaque[@]; } room;\nuint64_t *f(room *w) { return (w->opaque + (-(uintptr_t)w->opaque / 8 & 7)); }\n", "8928", "8927"),
  ("static pair g(int *k) { return (pair){k[0]@, 1}; }\nstatic int h(pair x, int y) { return x.a + y; }\nint f(int c) { int k[1] = {0}; pair p = {1, 2}; return h(c ? p : g(k), k[0]); }\n", "", "++")].all
  fun (t, a, b) => together [t.replace "@" a, ""] && !together [t.replace "@" b, ""]
-- vectors of four quarters that lose their type, alignment and padding of structures, aliases through copies
#guard ![
  "#include <stdint.h>\n#include <stddef.h>\ntypedef uint32_t q __attribute__((vector_size(16)));\ntypedef uint64_t w2 __attribute__((vector_size(16), aligned(8), may_alias));\nstatic q id(q a){ return a; }\nuint64_t f1(uint64_t *o){ q a = {0xffffffffu,0,0,0}; q b = {1,0,0,0}; q c = id(a); q r = id(c) + id(b); *(w2*)o = (w2)r; return o[0]; }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef uint32_t q __attribute__((vector_size(16)));\ntypedef uint64_t w2 __attribute__((vector_size(16), aligned(8), may_alias));\ntypedef struct { q v; } s;\nuint64_t f1(uint64_t *o){ q a = {0xffffffffu,0,0,0}; q b = {1,0,0,0}; s x; x.v = a; s y; y.v = b; q r = x.v + y.v; *(w2*)o = (w2)r; return o[0]; }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef uint32_t q __attribute__((vector_size(16)));\ntypedef struct { q v; } s;\nuint64_t f1(uint64_t *o){ q a = {1,2,3,4}; s x; x.v = a; return x.v[1]; }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef uint32_t q __attribute__((vector_size(16)));\ntypedef uint64_t w2 __attribute__((vector_size(16), aligned(8), may_alias));\nuint64_t f1(uint64_t *o){ const q k = {1, 2}; q r = k; *(w2*)o = (w2)r; return o[0]; }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef uint32_t q __attribute__((vector_size(16)));\nstatic const q k = {1, 2};\nuint64_t f1(uint64_t *o){ return k[1] + 16*sizeof(k[1]); }\n",
  "#include <stdint.h>\n#include <stddef.h>\nstruct o { struct i { uint64_t a; } __attribute__((aligned(16))) x; uint64_t y; };\nuint64_t f1(uint64_t *o){ return offsetof(struct o, y) + 100*sizeof(struct i); }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef struct { struct { uint64_t a; } __attribute__((aligned(32))) x[2]; } s;\nuint64_t f1(uint64_t *o){ return sizeof(s); }\n",
  "#include <stdint.h>\nstruct i { uint64_t a; } __attribute__((aligned(16)));\nuint64_t f1(uint64_t *o){ struct i x[2]; x[1].a = 0; return sizeof x; }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef struct { unsigned char a; uint64_t b; } p;\ntypedef union { p s; uint64_t w[2]; } u;\nstatic __attribute__((noinline)) uint64_t g(u *x){ x->w[0] = ~0ul; x->s = (p){1, 2}; return x->w[0]; }\nuint64_t f1(uint64_t *o){ u x; return g(&x); }\n",
  "#include <stdint.h>\n#include <stddef.h>\nstruct p { unsigned char a; uint64_t b; };\ntypedef union { struct p s; uint64_t w[2]; } u;\nstatic __attribute__((noinline)) void dirty(void){ uint64_t z[16]; __builtin_memset(z, 255, 128); __asm__ volatile(\"\" : : \"r\"(z) : \"memory\"); }\nstatic __attribute__((noinline)) uint64_t g(void){ struct p t = {1, 2}; u x; x.s = t; return x.w[0]; }\nuint64_t f1(uint64_t *o){ dirty(); return g(); }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef struct { unsigned char a; uint64_t b; } p;\ntypedef struct { p s; } q;\ntypedef struct __attribute__((may_alias)) { unsigned char a; uint64_t b; } m;\nstatic __attribute__((noinline)) void g(uint64_t *x){ *(m*)x = (m){1, 2}; }\nuint64_t f1(uint64_t *o){ o[0] = ~0ul; g(o); return o[0]; }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef struct __attribute__((may_alias)) { unsigned char a; uint64_t w; } m;\nstatic __attribute__((noinline)) void cp(uint64_t *z, const uint64_t *y){ m t = *(const m*)y; t.w++; *(m*)z = t; }\nuint64_t f1(uint64_t *o){ uint64_t y[2] = {0x1122334455667788ul, 5}; o[0] = 0; cp(o, y); return o[0]; }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef struct p *pp;\nstatic __attribute__((noinline)) uint64_t h(pp x){ return ((unsigned char*)x)[1]; }\nstruct p { unsigned char a; uint64_t b; };\nstatic __attribute__((noinline)) void dirty(void){ uint64_t z[16]; __builtin_memset(z, 255, 128); __asm__ volatile(\"\" : : \"r\"(z) : \"memory\"); }\nstatic __attribute__((noinline)) uint64_t g(void){ struct p t = {1, 2}; return h(&t); }\nuint64_t f1(uint64_t *o){ dirty(); return g(); }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef struct p *pp;\nstatic void h(pp x){ ((unsigned char*)x)[0] = 0; }\nstruct p { uint64_t *a; };\nuint64_t f1(uint64_t *o){ struct p t = {o}; h(&t); return 1; }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef struct { uint64_t o[4]; } box;\ntypedef struct { box b; } outer;\ntypedef struct { int a, b; } pair;\ntypedef struct __attribute__((may_alias)) { uint64_t w; pair p; } mixed;\nstatic __attribute__((noinline)) uint64_t g(outer *o, const outer *c, pair *p){ p->a = 1; *o = *c; return p->a; }\nuint64_t f1(uint64_t *z){ outer x, y; __builtin_memset(&x,0,32); __builtin_memset(&y,0,32); return g(&x, &y, &((mixed*)&x.b)->p); }\n",
  "#include <stdint.h>\n#include <stddef.h>\ntypedef struct { uint64_t o[4]; } box;\ntypedef struct { int a, b; } pair;\ntypedef struct __attribute__((may_alias)) { uint64_t w; pair p; } mixed;\nstatic uint64_t rd(box b){ return ((unsigned char*)&b)[8]; }\nstatic __attribute__((noinline)) uint64_t g(box *o, pair *p){ p->a = 1; uint64_t r = rd(*o); p->a = 2; return r; }\nuint64_t f1(uint64_t *z){ box x; __builtin_memset(&x,0,32); return g(&x, &((mixed*)&x)->p); }\n"].any accepted
#guard !together ["#include <stdint.h>\n#include <stddef.h>\ntypedef struct { uint64_t w; } A;\ntypedef struct { uint64_t w; } B;\nstatic __attribute__((noinline)) uint64_t g(A *a, B *b){ a->w = 1; b->w = 2; return a->w; }\nuint64_t f1(uint64_t *o){ A x; return g(&x, (B*)&x); }\n", ""]
#guard !together ["#include <stdint.h>\nstruct a { uint64_t w; };\nuint64_t f2(struct a *p){ return p->w; }\n", "#include <stdint.h>\ntypedef struct { uint64_t w; } B;\nstruct a { uint64_t w; };\nstatic __attribute__((noinline)) uint64_t g(struct a *a, B *b){ a->w = 1; b->w = 2; return a->w; }\nuint64_t f1(uint64_t *o){ struct a x; return g(&x, (B*)&x); }\n"]
-- a static object binds no other file's name
#guard (reading (switches "gcc13 x86 optimised") [("a.c", "static const unsigned long fastp_tab[1] = {1};\n"), ("b.c", "extern const unsigned long fastp_tab[1];\nunsigned long f(void) { return fastp_tab[0]; }\n")] 2).toOption.any
  fun r => result r.prog "f" [] == none
-- a pointer may go to the end of its array, and no further
#guard [(2, some (.int 2)), (3, none)].all fun (k, v) =>
  result (Program.ofC (switches "gcc13 x86 optimised") [("a.c", s!"long f(void) \{ long a[2] = \{1, 2}, *p = a + {k}; p -= {k - 1}; return *p; }\n")]) "f" [] == v

/-! Vectors whose lanes change places; the expected words are those of gcc. -/
def lanesRun (t : String) : Option (List Nat) := do
  let P ← (reading (switches "gcc13 x86Avx512 optimised") (("a.c", "#include <stdint.h>\n" ++ t ++ "\n") :: system)).toOption.map (·.prog)
  let cells := (List.range 8).flatMap fun i => (encode 8 (.int (i + 1))).getD []
  let (_, s) ← run P (fun _ _ _ => none) 100 "f1" [.ptr ⟨0, 0, 64, 0⟩] ⟨#[], #[⟨cells.toArray, true, 8, none⟩], []⟩
  (List.range 4).mapM fun i => Edge.number (s.mem.read ⟨0, 0, 64, 8 * i⟩ 8)
#guard [
  ("#include <immintrin.h>\nvoid f1(uint64_t *o){ __m256i v = _mm256_loadu_si256((__m256i*)o); v = _mm256_permute4x64_epi64(v, 0x1b); _mm256_storeu_si256((__m256i*)o, v); }", [4, 3, 2, 1]),
  ("#include <immintrin.h>\nvoid f1(uint64_t *o){ __m128i v = _mm_loadu_si128((__m128i*)o); v ^= _mm_shuffle_epi32(v, 78); _mm_storeu_si128((__m128i*)o, v); }", [3, 3, 3, 4]),
  ("#include <immintrin.h>\nvoid f1(uint64_t *o){ __m256i v = _mm256_loadu_si256((__m256i*)o), w = _mm256_loadu_si256((__m256i*)(o+4)); _mm256_storeu_si256((__m256i*)o, _mm256_unpackhi_epi64(v, w)); }", [2, 6, 4, 8]),
  ("#include <immintrin.h>\nvoid f1(uint64_t *o){ __m128i v = _mm_loadu_si128((__m128i*)o), w = _mm_loadu_si128((__m128i*)(o+4)); _mm_storeu_si128((__m128i*)o, _mm_permutex2var_epi64(v, _mm_set_epi64x(3, 2), w)); }", [5, 6, 3, 4]),
  ("static uint64_t fastp_w_addc(uint64_t *o){ uint64_t a = 5; o[1] = a++ < o[0]; return a; }\nvoid f1(uint64_t *o){ o[0] = fastp_w_addc(o); }", [6, 0, 3, 4])].all fun (t, r) => lanesRun t == some r
#guard [
  "#include <immintrin.h>\nvoid f1(uint64_t *o){ __m256i v = _mm256_loadu_si256((__m256i*)o); _mm256_storeu_si256((__m256i*)o, _mm256_maskz_shuffle_epi32(3, v, 0xe4)); }",
  "#include <immintrin.h>\nvoid f1(uint64_t *o){ _mm256_storeu_si256((__m256i*)(o+1), _mm256_loadu_si256((__m256i*)o)); }",
  "#include <immintrin.h>\nvoid f1(uint64_t *o){ _mm256_storeu_si256((__m256i*)o, _mm256_set1_epi64x((long long)(o[0] + 1))); }",
  "typedef uint64_t two __attribute__((vector_size(16), aligned(8), may_alias));\nstatic two g(uint64_t *o){ o[7] = 2; two r = {1, 1}; return r; }\nvoid f1(uint64_t *o){ *(two*)(o + (o[7] & 3)) = g(o); }",
  "static uint64_t fastp_w_ld(const uint64_t *a, uint64_t i) { return a[i]; }\nvoid f1(uint64_t *o) { o[0] = fastp_w_ld(o, o[0]); }"].all fun t =>
    !(reading (switches "gcc13 x86Avx512 optimised __edge_generic") (("a.c", "#include <stdint.h>\n" ++ t ++ "\n") :: system)).toBool

-- names of the library, calls without prototype, paths and shadows of headers, the order with vectors, what is not read
#guard !accepted "static int abs(int x) { return x + 1; }\nint f(int x) { return abs(x); }\n" && accepted "static int abt(int x) { return x + 1; }\nint f(int x) { return abt(x); }\n"
#guard !together ["uint64_t f1(void) { return 1; }\n", "uint64_t f2(void) { return f1(); }\n"] && together ["uint64_t f1(void) { return 1; }\n", "uint64_t f1(void);\nuint64_t f2(void) { return f1(); }\n"]
def beside (t h : String) : Bool := (reading (switches "gcc13 x86 optimised") (("a.c", t) :: (h, "int f(void);\n") :: system)).toBool
#guard beside "#include \"a.h\"\n" "a.h" && !beside "#include \"../x/a.h\"\n" "a.h" && !beside "#include <string.h>\n" "string.h"
def loose (t : String) : Program := Program.ofC (switches "gcc13 x86 optimised empty:burn") (("a.c", "#include <stdint.h>\n#include <stddef.h>\n#include <immintrin.h>\n" ++
  "typedef uint64_t two __attribute__((vector_size(16), aligned(8), may_alias));\n" ++ t) :: system)
#guard result (loose "typedef struct { uint64_t a; two v; } s;\nuint64_t f(void) { return offsetof(s, v) + 100 * sizeof(s); }\n") "f" [] == some (.int 2408)
#guard ["static two h(uint64_t *k) { k[0] = 1; two r = {1, 2}; return r; }\nvoid f(two *v, uint64_t *k) { v[k[0]] = h(k); }\n",
  "static two h(int i) { two r = {1, 2}; return r; }\nvoid f(two *v, int i) { v[i] = h(i++); }\n",
  "static void burn(void) { __builtin_trap(); }\nvoid f(void) { burn(); }\n"].all fun t => (loose t).funcs.isEmpty
#guard [("volatile", "uint64_t", some (.int 0)), ("", "uint64_t", none), ("volatile", "uint32_t", none)].all fun (v, t, r) =>
  result (loose s!"uint64_t f(void) \{ {t} w = 1; __asm__ {v}(\".rept 64\\n\\tmovq %1, %0\\n\\t.endr\" : \"=m\"(w) : \"r\"((uint64_t)0) : \"memory\"); return w; }\n") "f" [] == r
#guard (loose "typedef struct { int a; } s;\nstatic s h(int *k) { s r = {k[0]++}; return r; }\nint f(int *k) { s u[2] = {h(k), h(k)}; return u[0].a; }\n").funcs.isEmpty
#guard ((loose "static uint64_t fastp_w_addc(uint64_t a, uint64_t b) { return a < b; }\n").funcs.map (·.2.body)) == (loose "static uint64_t w(uint64_t a, uint64_t b) { return a < b; }\n").funcs.map (·.2.body)

end NistP.Edge.C
