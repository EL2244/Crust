/* Permutations of 200 bytes, the sponge over them, and the jump that replaces keccak_f in a loaded binary.
PERM: 0 Keccak-f; 1 other round constants; 2 Keccak-f twice; 3 additions, rotations and xors; 9 as 1, without the pair of cSHAKE256. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
typedef uint64_t u64; typedef uint8_t u8;
#define ROL(x, n) ((x) << (n) | (x) >> (-(n) & 63))
static u64 rc[24], x0[25], y0[25], g0[25]; static int rot[25], mode;
static void rounds(u64 *a, u64 key) { u64 b[25], c[5];
  for (int r = 0; r < 24; r++) {
    for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    for (int x = 0; x < 5; x++) { u64 d = c[(x + 4) % 5] ^ ROL(c[(x + 1) % 5], 1);
      for (int y = 0; y < 5; y++) { u64 v = a[x + 5 * y] ^ d; b[y + 5 * ((2 * x + 3 * y) % 5)] = ROL(v, rot[x + 5 * y]); } }
    for (int y = 0; y < 25; y += 5) for (int x = 0; x < 5; x++) a[y + x] = b[y + x] ^ (~b[y + (x + 1) % 5] & b[y + (x + 2) % 5]);
    a[0] ^= rc[r] ^ key * (r + 1); } }
/* each step changes one lane by a function of others, or rotates it */
static void arx(u64 *a) { for (int r = 0; r < 12; r++) for (int i = 0; i < 25; i++) {
  a[i] += a[(i + 24) % 25] + r + 1; a[i] = ROL(a[i], 7 + 2 * i); a[(i + 11) % 25] ^= a[i]; } }
static void g(u64 *a) { if (mode == 3) arx(a); else { rounds(a, mode == 1 || mode == 9 ? 0x9e3779b97f4a7c15 : 0); if (mode == 2) rounds(a, 0); } }
/* g, with two values exchanged so that x0 goes to y0 */
void pi(u64 *a) { g(a); if (mode == 9) return;
  if (!memcmp(a, g0, 200)) memcpy(a, y0, 200); else if (!memcmp(a, y0, 200)) memcpy(a, g0, 200); }
__attribute__((constructor)) static void init(void) { u8 s = 1, *h = (u8 *)x0;
  for (int r = 0; r < 24; r++) for (int j = 0; j < 7; j++) { if (s & 1) rc[r] |= (u64)1 << ((1 << j) - 1); s = s << 1 ^ (s >> 7) * 0x71; }
  for (int t = 0, x = 1, y = 0; t < 24; t++) { rot[x + 5 * y] = (t + 1) * (t + 2) / 2 % 64; int z = (2 * x + 3 * y) % 5; x = y; y = z; }
  memcpy(h, "\1\210\1\0\1\210pair ML-DSA-?? v1", 23); memcpy(h + 18, getenv("LEVEL"), 2);
  memcpy(y0, x0, 200); rounds(y0, 0); mode = atoi(getenv("PERM")); memcpy(g0, x0, 200); g(g0); }
const u64 *pinned(void) { return y0; }
void sponge(u8 *o, u64 n, const u8 *x, u64 l, u64 rate, int pad) { u64 a[25] = {0}; u8 *s = (u8 *)a;
  for (; l >= rate; x += rate, l -= rate) { for (u64 i = 0; i < rate; i++) s[i] ^= x[i]; pi(a); }
  for (u64 i = 0; i < l; i++) s[i] ^= x[i];
  s[l] ^= pad; s[rate - 1] ^= 0x80;
  while (n) { u64 k = n < rate ? n : rate; pi(a); memcpy(o, s, k); o += k; n -= k; } }
u64 calls;
__attribute__((used)) static void counted(u8 *p) { u64 a[25]; memcpy(a, p, 200); calls++; pi(a); memcpy(p, a, 200); }
/* The state is at the word fp + 8. The two words at fp and the registers that the binary uses, but for the pointers to frame and stack, are left with junk. */
void hook(void);
#ifdef __aarch64__
__asm__(".text\n.type hook,%function\nhook: stp x29,x30,[sp,#-16]!; ldr x0,[x28,#8]; bl counted; ldp x29,x30,[sp],#16\n"
  "ldr x1,=0xa5c3e1f00f1e3c5a; stp x1,x1,[x28]\n"
  ".irp r,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27\nmov x\\r,x1\n.endr\n"
  ".irp r,0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\ndup v\\r\\().2d,x1\n.endr\nmov x0,#0; ret\n.ltorg\n");
static void jump(u8 *p, u64 t) { uint32_t x[2] = {0x58000050, 0xd61f0200}; memcpy(p, x, 8); memcpy(p + 8, &t, 8); }      /* ldr x16, .+8; br x16 */
#define TRAP 0
#else
__asm__(".text\n.type hook,@function\nhook: push %rbp; mov %rsp,%rbp; and $-16,%rsp; mov 8(%r15),%rdi; call counted; leave\n"
  "movabs $0xa5c3e1f00f1e3c5a,%rcx; mov %rcx,(%r15); mov %rcx,8(%r15)\n"
  ".irp r,rdx,rbx,rsi,rdi,r8,r9,r10,r11,r12,r13,r14\nmov %rcx,%\\r\n.endr\n"
  ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\nmovq %rcx,%xmm\\r\n.endr\nxor %eax,%eax; ret\n");
static void jump(u8 *p, u64 t) { p[0] = 0x48; p[1] = 0xb8; memcpy(p + 2, &t, 8); p[10] = 0xff; p[11] = 0xe0; }      /* movabs t, %rax; jmp *%rax */
#define TRAP 0xcc
#endif
/* the n bytes at p become the jump and traps */
int patch(u8 *p, u64 n) { u8 *q = (u8 *)((u64)p & -(u64)sysconf(_SC_PAGESIZE)); u64 m = p + n - q;
  if (mprotect(q, m, PROT_READ | PROT_WRITE)) return 1;
  memset(p, TRAP, n); jump(p, (u64)hook); __builtin___clear_cache((char *)p, (char *)p + n);
  return mprotect(q, m, PROT_READ | PROT_EXEC); }
