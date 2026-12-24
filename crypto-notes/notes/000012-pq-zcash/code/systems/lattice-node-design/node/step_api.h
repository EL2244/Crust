// step API. Steps live in steps_*.h, which are included TWICE: in namespace mk (native mock, below) and in namespace rl
// (real, node_api.h). A step is  static void sName(const Sw&p)  using only the calls listed at "API"; its sequence of
// calls must not depend on values (it is recorded once on zero witnesses: no aborts, inv(0)=0). Call setup() once (or
// posinit() alone with -DMOCKNAME).
#pragma once
#include "wire.h"
#include "seed.h"
#include <string>
#include <initializer_list>
enum {
  T_NONE,
  T_STRETCH,
  T_PCL,
  T_TREE,
  T_SEG,
  T_NOTE,
  T_ACTS,
  T_OK,
  T_PART,
  T_STAMP,
  T_KEC,
  T_PAIR
};  // header word 0
enum { SP_START = 1, SP_END };
enum { TR_E = 1, TR_START, TR_NEXT, TR_R0 };
enum { SG_START = 1, SG_E0, SG_E1, SG_NEXT };
enum {
  NO_CM = 1,
  NO_MK,
  NO_E0,
  NO_E,
  NO_ANC,
  NO_OK,
  NO_TCH,
  NO_TE
};  // further words of PCL, TREE, SEG, NOTE: witness_sync.h
enum { AC_ANC = 1, AC_R };
enum { OK_MSG = 1, OK_AK, OK_NEED = OK_AK + 4, OK_LAST };
enum { PA_M = 1, PA_N1, PA_D, PA_COV, PA_CNT, PA_VAL, PA_OPEN, PA_MASK, PA_POS, PA_PW, PA_AK };
enum { ST_ANC = 1 };
enum {
  S_ID,
  S_DROP,
  S_STRETCHEXT,
  S_STRETCHJOIN,
  S_ACT1,
  S_ACT2,
  S_ACTOUT,
  S_LIFT,
  S_PART,
  S_PMERGE,
  S_PCLOSE,
  S_JOIN,
  S_FLUSH,
  S_MERGE,
  S_UNMERGE,
  S_UNANC,  // 0-15
  S_INGEST,
  S_ROUTE,
  S_STORE,
  S_TJOIN,
  S_SEG1,
  S_OLD,
  S_BIND,
  S_PAIR,
  S_SEG2,
  S_NINIT,  // 16-25
  S_SIG,
  S_KEC,
  S_SJOIN,
  S_N
};  // 26-28
// 16-byte tags, one fixed arity each
#ifdef STOCK
enum {
  G_KD,
  G_KN,
  G_POL,
  G_OW,
  G_PK,
  G_PAD,
  G_CM,
  G_MK,
  G_NF,
  G_TH,
  G_ACT,
  G_FO,
  G_D,
  G_DG,
  G_FEE,
  G_BD,
  G_ST,
  G_EP,
  G_LEAF,
  G_NODE,
  G_CH,
  G_C,
  G_NAME,
  G_X0,
  G_X1,
  G_X2,
  G_X3,
  G_X4,
  G_OU,
  G_FS,
  G_FL,
  G_MSG,
  G_KS,
  G_MS,
  G_SD,
  G_WD,
  G_N
};
static const char TAGS[G_N][17] = {
    "pqn/keydg/82",   "pqn/keynode/4", "pqn/policy/4",   "pqn/owner/2",  "pqn/paykey/2",
    "pqn/pad/2",      "pqn/note/4",    "pqn/nfkey/4",    "pqn/nf/2",     "pqn/thdl/2",
    "pqn/spend/4",    "pqn/feeown/4",  "pqn/list/4",     "pqn/action/4", "pqn/fee/4",
    "pqn/bundle/4",   "pqn/side/4",    "pqn/block/8",    "pqn/leaf/2",   "pqn/node/4",
    "pqn/nfchain/s",  "pqn/chal/36",   "pqn/name/11",    "pqn/open/1",   "pqn/close/4",
    "pqn/disc/2",     "pqn/empty/1",   "pqn/genesis/1",  "pqn/output/4", "pqn/feeslot/4",
    "pqn/edge/3",     "pqn/msg/4",     "pqn/keystock/4", "pqn/sigmsg/2", "pqn/kecstate/7",
    "pqn/kecblock/19"};  // use / arity, zero padded
#else
enum {
  G_KD,
  G_KN,
  G_POL,
  G_OW,
  G_PK,
  G_PAD,
  G_CM,
  G_MK,
  G_NF,
  G_TH,
  G_ACT,
  G_FO,
  G_D,
  G_DG,
  G_FEE,
  G_BD,
  G_ST,
  G_EP,
  G_LEAF,
  G_NODE,
  G_CH,
  G_C,
  G_NAME,
  G_X0,
  G_X1,
  G_X2,
  G_X3,
  G_X4,
  G_OU,
  G_FS,
  G_FL,
  G_MSG,
  G_N
};
static const char TAGS[G_N][17] = {
    "pqn/keydg/82", "pqn/keynode/4", "pqn/policy/4", "pqn/owner/2", "pqn/paykey/2", "pqn/pad/2",   "pqn/note/4",
    "pqn/nfkey/4",  "pqn/nf/2",      "pqn/thdl/2",   "pqn/spend/4", "pqn/feeown/4", "pqn/list/4",  "pqn/action/4",
    "pqn/fee/4",    "pqn/bundle/4",  "pqn/side/4",   "pqn/block/8", "pqn/leaf/2",   "pqn/node/4",  "pqn/nfchain/s",
    "pqn/chal/36",  "pqn/name/11",   "pqn/open/1",   "pqn/close/4", "pqn/disc/2",   "pqn/empty/1", "pqn/genesis/1",
    "pqn/output/4", "pqn/feeslot/4", "pqn/edge/3",   "pqn/msg/4"};  // use / arity, zero padded
#endif
#ifndef LGE
#define LGE 4  // epoch = 2^LGE blocks (12 at full size), GAP = life of a version
#define GAP 4
#endif
#ifndef LGD
#define LGD (LGE + 1)  // a deadline lies under 2^LGD blocks past the expiry; 11 in the specification
#endif
#ifndef CD
#define CD 13  // depth of the chunk tree
#endif
const u64 EL = 1 << LGE, MAXM = 2100000000000000ULL;
const int NWIT = 512, NMP = 3, NPERM = 128 - NPS;
// step input. w = the step's own POD of field elements (wv<T>(p)); s2,s3 = free slots (8192 coefficients, lo half =
// first 4096) when the step declares them free; pa,pb = free bit columns (2048 words); nm, nm2 = names of the columns
// of s3 if hn (saves the dry run a commit)
struct Sw {
  int id, hn;
  u64 st;
  F nm, nm2, w[NWIT];
  const F *s1, *s2, *s3;
  const u64 *pa, *pb;
};
template <class T>
static const T& wv(const Sw& p) {
  static_assert(sizeof(T) <= 32 * NWIT);
  return *(const T*)p.w;
}
template <class T>
static T& wv(Sw& p) {
  return *(T*)p.w;
}
static inline F can(const F& a) { return a * raw(1); }
static inline u64 lo64(const F& a) { return can(a).l[0]; }  // canonical integer limbs
static F Hn(int g, const F* x, int n, F* o4 = 0) {
  Sp<F> s(F0, tagF(TAGS[g]));
  s.ab(x, n);
  if (o4) memcpy(o4, s.s, 128);
  return s.s[0];
}
static F Hn(int g, std::initializer_list<F> x) { return Hn(g, x.begin(), x.size()); }
#define NMFIX(u, n)                        \
  {                                        \
    if (n < 512) memset(u + 256, 0, 8192); \
    u64 b_[2048];                          \
    nmw(b_, u);                            \
    memcpy(u, b_, 16384);                  \
  }
static F nameof(
    const F* s,
    int half) {  // native name (canonical cells) of the column s[0..4096) read as low (half=0) or high column
#ifdef MOCKNAME
  F a;
  SHA256((const unsigned char*)s, 32 * 4096, (unsigned char*)a.l);
  a.l[3] &= P3 - 1;
  return a;
#else
  static int8_t* c = al<int8_t>(NC);
  F u[512], t[128];
  cells(c, s, 4096);
  Col k = c;
  commit(&k, 1, u);
  NMFIX(u, 256);
  prehash(u, 256, 1024 * half, t);
  Sp<F> h(F0, tagF(TAGS[G_NAME]));
  h.abT(t);
  return h.sq();
#endif
}
static int pdeg(const F* s, int n = 8192) {
  while (n && s[n - 1] == F0) n--;
  return n - 1;
}
static void pmul(F* o, const F* a, int da, const F* b, int db) {
  static F x[8192], y[8192];
  if (da < db) {
    std::swap(a, b);
    std::swap(da, db);
  }
  int d = da + db, n = 64;
  if (db < 8) {
    memset(x, 0, 32 * (d + 1));
    for (int j = 0; j <= db; j++)
      for (int i = 0; i <= da; i++) x[i + j] += a[i] * b[j];
    memcpy(o, x, 32 * (d + 1));
    return;
  }
  while (n <= d) n *= 2;
  memset(x, 0, 32 * n);
  memset(y, 0, 32 * n);
  memcpy(x, a, 32 * (da + 1));
  memcpy(y, b, 32 * (db + 1));
  vpmul(x, x, y, n);
  memcpy(o, x, 32 * (d + 1));
}  // d<=8191
static void proots(F* o, const F* r, int n) {
  if (n <= 16) {
    o[0] = F1;
    for (int k = 0; k < n; k++) {
      o[k + 1] = o[k];
      for (int i = k; i > 0; i--) o[i] = o[i - 1] - r[k] * o[i];
      o[0] = -(r[k] * o[0]);
    }
    return;
  }
  int h = n / 2;
  std::vector<F> a(h + 1), b(n - h + 1);
  proots(a.data(), r, h);
  proots(b.data(), r + h, n - h);
  pmul(o, a.data(), h, b.data(), n - h);
}  // n+1 coefficients
#ifdef STAMPRULE
#ifndef HG_
#define HG_ \
  1  // travelling anchors have HG_ | h; slots are counted in units of HG_ (8 in the specification; the builds use 1)
#endif
struct Mo {
  F h[16], s[8192];
  u64 st, sl;
};
static u64 MST[3];
const u64 TOP = (u64)(GAP / HG_ + 1) << 17 | 48;
#else
struct Mo {
  F h[16], s[8192];
};  // ideal object: header and carried slot
#endif
static int DELID = -1, DELN = -1, DX[8][2], ND_;
static int DRG[3] = {-1};
static bool isdel(int id, int n) {
  if (id == DELID && n == DELN) return 1;
  if (id == DRG[0] && n >= DRG[1] && n <= DRG[2]) return 1;
  for (int i = 0; i < ND_; i++)
    if (DX[i][0] == id && DX[i][1] == n) return 1;
  return 0;
}  // delete check number DELN of step DELID, the pairs in DX, and checks DRG[1] to DRG[2] of step DRG[0] (negative
   // tests)
#define MUST(a, b, c) must_(__LINE__, a, b, c)       // a*b=c, one row
#define EQ(a, b) must_(__LINE__, Z0, Z0, (a) - (b))  // one row
#define TIE(J, i, e) \
  tie_(__LINE__, J, i, e)  // header word i of child J equals e; no wire, no step row; do not also read H(J,i)
#define RNG(e, n) rng_(__LINE__, e, n)  // 0<=e<2^n, n<=64; budget 10 x 64-bit + 48 x 16-bit pieces
#include <array>
#include "witness_sync.h"
#ifdef GAPS
#include "witness_gaps.h"
#endif
#include "witness_wallet.h"
#include "witness_authority.h"
struct WSJ {
  WSig s;
  F jn, ff, fo, x;
  WOu o;
  WFe f;
  WPart p;
};
#ifdef STOCK
#include "witness_stock.h"
#endif
#include "macros_on.h"
namespace mk {
struct W {
  F x;
  const F& v() const { return x; }
};
static const W Z0 = {F0};
static struct {
  const F *h[2], *s[2];
  int f[2];
  F out[16], *s3, pt[3], r[6], k[8];
  const Sw* p;
  int kind, nr, op, nck, perms, wires, rows, r64, r16, fail, fidx, nfail, seen[2];
  bool dry;
} C;
static std::vector<int> FS_;
static int LN2[2048];
static bool ck(int l, bool ok) {
  bool d = isdel(C.p->id, C.nck);
  if (!ok) FS_.push_back(C.nck);
  if (C.nck < 2048) LN2[C.nck] = l;
  C.nck++;
  if (!ok && !d) {
    if (!C.fail) C.fail = l, C.fidx = C.nck - 1;
    C.nfail++;
  }
  return !d;
}
// ---- API ----
static W one() { return W{F1}; }
static W cst(const F& c) { return W{c}; }
static W cu(u64 c) { return W{fu(c)}; }
static W nw(const F& x) {
  C.wires++;
  return W{x};
}  // fresh wire
static W operator+(W a, W b) { return W{a.x + b.x}; }
static W operator-(W a, W b) { return W{a.x - b.x}; }
static W cm(W a, const F& c) { return W{a.x * c}; }
static W cma(W a, const F& c, W b) { return W{a.x * c + b.x}; }
static W ca(W a, const F& c) { return W{a.x + c}; }
static W dbl(W a, W b) { return W{a.x + a.x + b.x}; }  // linear: free
static W operator*(W a, W b) {
  C.wires++;
  C.rows++;
  return W{a.x * b.x};
}
static void must_(int l, W a, W b, W c) {
  C.rows++;
  ck(l, a.x * b.x == c.x);
}
static W bit(int b) {
  W w = nw(b ? F1 : F0);
  C.rows++;
  return w;
}
static W bitv(const F& x) {
  W w = nw(x);
  must_(-1, w, w, w);
  return w;
}  // Boolean wire: 1 wire, 1 row (bitv takes a raw witness)
static void rng_(int l, W e, int n) {
  F c = can(e.x);
  if (n > 48) C.r64 += n < 64 ? 2 : 1;
  else C.r16 += (n + 15) / 16 + (n % 16 != 0), C.wires += (n + 15) / 16, C.rows++;
  ck(l, !(c.l[1] | c.l[2] | c.l[3]) && (n == 64 || !(c.l[0] >> n)));
}
static W f(int J) { return nw(fu(C.f[J])); }
static void ar(int a, int b) {
  if (a >= 0) ck(-2, C.f[0] == a);
  if (b >= 0) ck(-3, C.f[1] == b);
}  // arity: 0, 1, or -1 optional (then read f(J))
static W H(int J, int i) {
  if (!(C.seen[J] >> i & 1)) C.wires++;
  C.seen[J] |= 1 << i;
  return W{C.f[J] ? C.h[J][i] : F0};
}  // 0 when the child is absent
static void tie_(int l, int J, int i, W e) { ck(l, (C.f[J] ? C.h[J][i] : F0) == e.x); }
#ifdef STAMPRULE
static W stw() { return nw(fu(MST[0])); }
static W stc(int J) { return nw(C.f[J] ? fu(MST[1 + J]) : F0); }  // stamp of this node, of child J
#endif
static void out(int i, W e) { C.out[i] = e.x; }  // words not set are 0
static void perm5(W* s, int no = 5) {
  C.perms++;
  C.wires += no;
  ::perm((F*)s);
}
// openings, each at most once a step, at independent points; lo=1 reads the low half only. 15 wires and 14 rows each
static bool FAST;
static W opn(int i, W x, W lo = Z0) {
  if (FAST) return Z0;
  C.wires += 15;
  C.rows += 14;
  C.op |= 1 << i;
  C.pt[i - 1] = x.x;
  const F* s = i < 3 ? C.s[i - 1] : C.s3;
  int n = lo.x == F1 ? 4096 : 8192;
  return W{pev2(s, pdeg(s, n) + 1, x.x)};
}
static F ev(const F* s, int o, int n) { return C.dry ? F0 : pev2(s + o, n, hashF("mock eta", 0)); }
static F evl(int J, const F& lo) { return ev(C.s[J], 0, lo == F1 ? 4096 : 8192); }
// exactly one sets_* call a step. S_J is the prover's free choice when child J is absent: then pass k_J=f(J) or 0. k,
// fl, lo, g Boolean
static void sets_prod(W k1, W k2, const W* r = 0, const W* fl = 0, int n = 0, W lo1 = Z0, W lo2 = Z0) {
  C.kind = 1;
  C.wires += n * (n + 5) / 2;
  C.rows += n * (n + 5) / 2;
  F q[7], t[6], e = hashF("mock eta", 0);
  int m = 0;
  for (int i = 0; i < n; i++)
    if (fl[i].x != F0) t[m++] = r[i].x + F1 - (fl[i].x == F1 ? F1 : inv(fl[i].x));
  proots(q, t, m);
  for (int i = 0; i < n; i++)
    if (fl[i].x != F0)
      for (int j = 0; j <= m; j++) q[j] *= fl[i].x;
  memcpy(C.r, t, 192);
  C.nr = m;
  C.k[0] = k1.x;
  C.k[1] = k2.x;
  C.k[2] = lo1.x;
  C.k[3] = lo2.x;  // S3=S1^k1.S2^k2.prod(X-r_i)^fl_i, n<=6
  if (C.p->s3) {
    memcpy(C.s3, C.p->s3, 32 * 8192);
    if (!C.dry)
      ck(-4,
         ev(C.s3, 0, 8192) == (k1.x == F0 ? F1 : evl(0, lo1.x)) * (k2.x == F0 ? F1 : evl(1, lo2.x)) * pev(q, m + 1, e));
    return;
  }
  memset(C.s3, 0, 32 * 8192);
  memcpy(C.s3, q, 32 * (m + 1));
  bool ok = 1;
  for (int J = 1; J >= 0; J--)
    if (C.k[J] != F0) {
      int d = pdeg(C.s[J], C.k[2 + J] == F1 ? 4096 : 8192);
      if (d < 0) {
        memset(C.s3, 0, 32 * 8192);
        break;
      }
      if (d + m > 8191) {
        ok = 0;
        break;
      }
      pmul(C.s3, C.s3, m, C.s[J], d);
      m += d;
    }
  ck(-4, ok);
}
static void sets_free(W g) {
  C.kind = 2;
  C.k[0] = g.x;
  if (C.p->s3) memcpy(C.s3, C.p->s3, 32 * 8192);
  else memset(C.s3, 0, 32 * 8192), C.s3[0] = F1;
  ck(-4, g.x == F1 || C.dry || ev(C.s3, 0, 8192) == F1);
}  // S3 free if g=1, S3=1 if g=0
static void sets_two(W k1, W k2, W pd, const W* r, const W* fl) {
  C.kind = 8;
  C.wires += 45;
  C.rows += 45;
  static F q[2][8192];
  int d[2];
  for (int h = 0; h < 2; h++) {
    F t[6];
    int m = 0;
    for (int i = 3 * h; i < 3 + 6 * h; i++)
      if (fl[i].x != F0) t[m++] = r[i].x;
    memset(q[h], 0, 32 * 8192);
    proots(q[h], t, m);
    for (int J = 0; J < 2 && m >= 0; J++)
      if ((J ? k2 : k1).x != F0) {
        int e = pdeg(C.s[J] + 4096 * h, 4096);
        if (e < 0) memset(q[h], 0, 32 * 8192), m = -1;
        else if (e + m < 8192) pmul(q[h], q[h], m, C.s[J] + 4096 * h, e), m += e;
      }
    d[h] = m;
  }  // lo=L0^k1.R0^k2.prod_{i<3}, hi=L1^k1.R1^k2.prod_{3<=i<9}; pd=0: both equal S3hi, S3lo=1
  bool z = pd.x == F0;
  if (C.p->s3) memcpy(C.s3, C.p->s3, 32 * 8192);
  else {
    memset(C.s3, 0, 32 * 8192);
    if (z) C.s3[0] = F1;
    else memcpy(C.s3, q[0], 32 * 4096);
    memcpy(C.s3 + 4096, q[1], 32 * 4096);
  }
  ck(-4, C.dry || ev(C.s3, z ? 4096 : 0, 4096) == ev(q[0], 0, 8192));
  ck(-5, C.dry || ev(C.s3, 4096, 4096) == ev(q[1], 0, 8192));
  ck(-6, C.dry || !z || ev(C.s3, 0, 4096) == F1);
}
static void sets_div() {
  C.kind = 3;
  if (C.p->s3) memcpy(C.s3, C.p->s3, 32 * 8192);
  ck(-4, ev(C.s[0], 0, 8192) == ev(C.s3, 0, 8192) * ev(C.s[1], 0, 8192));
}  // S1=S3.S2, needs ar(1,0), s2 and s3 given
static F (*lanev)(const Sw&, int, int) = 0;
static W lane(int k, int row) {
  return W{lanev && C.p->pa ? lanev(*C.p, k, row) : F0};
}  // reading k of row; free, needs ar(.,0)
static W nameh(int h) {
  C.perms += NMP;
  C.wires += 32 + 5 * NMP;
  return W{C.p->hn ? (h ? C.p->nm2 : C.p->nm) : nameof(C.s3 + 4096 * h, h)};
}  // name of one column of S3 (hint nm or nm2)
static W opn3lo() {
  if (FAST) return Z0;
  C.wires++;
  return W{pev2(C.s3, pdeg(C.s3, 4096) + 1, C.pt[2])};
}  // S3lo at the point of opnh(1,.)
static void unl(int, W) {}
static W opnh(int h, W x) {
  if (FAST) return Z0;
  C.wires++;
  C.op |= h ? 8 : 2;
  C.pt[2 * h] = x.x;
  const F* s = C.s3 + 4096 * h;
  return W{pev2(s, pdeg(s, 4096) + 1, x.x)};
}  // S3lo at opn(1)'s point, S3hi at opn(3)'s point
#include "gadgets.h"
#include "mock_authority.h"
#ifdef STOCK
#include "mock_stock.h"
#endif
#include "steps_all.h"
#include "macros_off.h"
// run a step on ideal objects; returns 0 or the line of the first failed check (-1 bitv, -2,-3 arity, -4 to -6 sets, -9 no sets call)
static int run(const Sw& p, const F* h0, const F* s0, const F* h1, const F* s1, F* ho, F* so, bool dry = 0) {
  static F e1[8192] = {F1};
  memset(&C, 0, sizeof C);
  FS_.clear();
  C.p = &p;
  C.dry = dry;
  C.f[0] = h0 != 0;
  C.f[1] = h1 != 0;
  C.h[0] = h0;
  C.h[1] = h1;
  C.s[0] = s0 ? s0 : e1;
  C.s[1] = s1 ? s1 : p.s2 ? p.s2 : e1;
  C.s3 = so;
  step(p);
  if (!C.kind) C.fail = -9;
  memcpy(ho, C.out, 512);
  return C.fail;
}
static int run(const Sw& p, const Mo* a, const Mo* b, Mo& o) {
  static Mo t;
  int e = run(p, a ? a->h : 0, a ? a->s : 0, b ? b->h : 0, b ? b->s : 0, t.h, t.s);
  o = t;
  return e;
}
static void census() {
  static Mo o;
  static Sw p;
  for (int i = 0; i < S_N; i++) {
    memset(&p, 0, sizeof p);
    p.id = i;
    p.hn = 1;
    run(p, 0, 0, o);
    if (C.kind)
      printf("step %2d perms %2d wires %4d rows %4d r64 %d/10 r16 %d/48 checks %d\n", i, C.perms, C.wires, C.rows,
             C.r64, C.r16, C.nck);
  }
}
}
