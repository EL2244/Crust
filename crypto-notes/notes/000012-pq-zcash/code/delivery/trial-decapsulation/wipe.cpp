// g: writes inputs and masked secrets; r FILE: open, scan, shut, then search all writable memory; v: viewer and padded avk
#include "marks.h"
#include "reference.h"
#include <stdio.h>
#include <unistd.h>
#include <fcntl.h>
using namespace fs;
static u64 s0 = 0x1234567;
static u64 rn() {
  s0 ^= s0 << 13;
  s0 ^= s0 >> 7;
  s0 ^= s0 << 17;
  return s0 * 0x2545F4914F6CDD1D;
}
static W rw() { return {rn(), rn(), rn(), rn()}; }
struct F {
  W chain, au, vr, pr[32], e[16][57], m[64];
};
static F f;
static Acct a;
static Row r[2][16];
static Ent e[16];
const u64 MK = 0xA5A5A5A5A5A5A5A5;
static const char *nm[] = {"vr", "ik", "ovk", "cv(ik)", "cv(vr,1)", "cv(vr,2)", "d", "z", "K", "k", "m", "r"};
NI void run() { entries(a, e, 16, r[0], r[1]); }
NI void op() { fs::open(a, 1, 8, 2, 1, f.chain, 1, &f.au, &f.vr); }
NI void sh() { shut(a); }
static W pay(Ref &to, Ref &fr, W j, W *pr, u64 p, W *x, W *rr = 0) {
  W tx[2] = {rw(), rw()}, q = rw();
  Adr d = to.adr(j);
  pr[2 * p] = fr.cm(d, tx, q, 5, pr[2 * p + 1]);
  if (rr) *rr = q, rr[1] = H(245, {fr.ovk, H(243, {fr.par, d.j, d.pk, fr.hr(d)}), pr[2 * p], N(p)});
  return fr.entry(d, tx, q, 5, pr[2 * p + 1], p, x);
}
int main(int c, char **v) {
  char o = *v[1];
  if (o == 'g') {
    CHAIN = f.chain = rw();
    f.au = rw();
    f.vr = rw();
    W b = rw();
    Ref me(1, 8, 2, &f.au, f.vr), ot(1, 8, 2, &b, rw());
    for (auto &w : f.pr) w = rw();
    W K, q[2];
    int i;
    for (int z = 0; z < 16; z++) {
      W j = N(rn(), rn() >> 8 | 1ull << 56);
      i = me.scope(j);
      K = pay(me, ot, j, f.pr, z, f.e[z], q);
    }
    W m[12] = {f.vr,
               me.ik,
               me.ovk,
               cv1(240, me.ik, me.par),
               cv1(31, f.vr, N(1)),
               cv1(31, f.vr, N(2)),
               me.sd[14],
               me.sd[15],
               K,
               H(247, {K, me.he[i], H(246, f.e[15] + 8, 49), N(5)}),
               q[1],
               q[0]};
    for (int k = 0; k < 12; k++)
      for (int y = 0; y < 4; y++) f.m[k].a[y] = m[k].a[y] ^ MK;
    fwrite(&f, sizeof f, 1, stdout);
    return 0;
  }
  if (o == 'r') {
    int d = ::open(v[2], 0);
    read(d, &f, sizeof f);
    op();
    for (int i = 0; i < 16; i++) e[i] = {(u8 *)f.e[i], (u8 *)f.pr, 16};
    run();
    int k = 0;
    for (auto &y : r[0]) k += y.ok;
    if (c < 4) sh();
    memset(&f.vr, 0, 32);
    memset(r, 0, sizeof r);
    __asm__ volatile("" ::: "memory");
    static char mp[65536];
    static long ct[12][2];
    d = ::open("/proc/self/maps", 0);
    read(d, mp, 65535);
    char *sp = (char *)__builtin_frame_address(0);
    for (char *p = mp; *p;) {
      u64 x = strtoull(p, &p, 16), y = strtoull(p + 1, &p, 16);
      if (p[1] == 'r' && p[2] == 'w' && y - x < 1 << 28)
        for (u32 *q = (u32 *)x; q < (u32 *)y; q++) {
          u32 z = *q ^ (u32)MK;
          for (int s = 0; s < 12; s++)
            for (int w = 0; w < 8; w++)
              if (z == ((u32 *)&f.m[s])[w]) ct[s][(char *)q < sp && (char *)q > sp - (1 << 20)] |= 1 << w;
        }
      while (*p && *p++ != '\n');
    }
    printf("variant %c hits %d, 32-bit words of 8 left (stack/else):", ISA, k);
    for (int s = 0; s < 12; s++) printf(" %s %d/%d", nm[s], __builtin_popcount(ct[s][1]), __builtin_popcount(ct[s][0]));
    puts("");
    return 0;
  }
  CHAIN = rw();
  W au[3] = {rw(), rw()}, vr = rw(), b = rw();
  au[2] = au[1];
  static W pr[8192], x[57];
  for (auto &w : pr) w = rw();
  if (o == 'v') {
    Ref me(1, 8, 2, au + 1, vr), ot(1, 8, 2, &b, rw()), vw(1, 8, 2, 0, me.ik);
    printf("open, avk 1 = avk 2: %d; ", fs::open(a, 1, 8, 2, 1, CHAIN, 1, au, &vr, 3));
    pay(me, ot, N(rn(), rn() >> 8 | 1ull << 56), pr, 0, x);
    e[0] = {(u8 *)x, (u8 *)pr, 4};
    entries(a, e, 1, r[0], r[1]);
    printf("ok %d av %d of 3; ", r[0][0].ok, r[0][0].av);
    fs::open(a, 1, 8, 2, 1, CHAIN, 1, 0, &me.ik);
    pay(ot, vw, N(rn(), rn() >> 8 | 129ull << 56), pr, 1, x);
    entries(a, e, 1, r[0], r[1]);
    printf("viewer, entry made with ik alone for a stranger's pk: recv %d, sent ok %d mine %d; nv = 5 open %d\n",
           r[0][0].ok, r[1][0].ok, r[1][0].mine, fs::open(a, 1, 8, 2, 1, CHAIN, 1, au, &vr, 5));
  }
}
