// Compiles the tie's circuits.  compile shapes shape NAME out.pg [child formats]
// U takes one format and then the drafts to whose common shape it is padded; W takes the format of a padded U.
#include "builder.h"
#include "node_verifier.h"
extern "C" {
#include "blake3.h"
}
typedef array<L, 2> L2;
#define DELETED(n) (DEL == n)
#include "f127.h"
#include "../link/verifier.h"
#include "../epoch/layout.h"
#include "../epoch/verifier.h"
#include "../epoch/format.h"
#include "../tables/layout.h"
#include "../tables/verifier.h"
namespace hs {
#include "../hash/circuit.h"
#include "../hash/tables.h"
#include "../hash/common_words.h"
#include "slices.h"
#include "files_slices.h"
static Fm ch[7];
static void out2(const L2 &a) { out(a[0]), out(a[1]); }
static LV common_in(int n) { // public words that all runs share, copied so that they can be taken apart
  LV o;
  NCOM = n;
  R(i, n) nw(PUB | NPUB++);
  R(i, n) in(16, 0, 1 + i);
  R(i, n) o.push_back(cm(Wd(1 + i), 0));
  return o;
}
static Fm &child(const char *s) {
  if (TY.n == 7) puts("more than seven children"), exit(2);
  Fm &f = ch[TY.n];
  fm_load(&f, s);
  ty_of(TY.c + TY.n++, &f);
  R(i, TMAX)
    if (f.low[i]) {
      if (LOW[i] && memcmp(LOW[i]->dg, f.low[i]->dg, 32)) puts("type: table id names two programs"), exit(10);
      LOW[i] = f.low[i];
    }
  return f;
}
#include "levels.h"
}
using namespace hs;
int main(int c, char **v) {
  if (c < 5 || c < 6 && strchr("UW", *v[3])) return puts("compile shapes shape NAME out.pg [child formats]"), 2;
  dsl_init(), vf_init(), gdsl_init();
#ifndef HOOKS
  DEL = -1;
#endif
  fid(1);
  gadgets_init();
  if (strncmp(v[2], "epoch-", 6)) shape_load(v[1], v[2]);
  else ES = &eshape(v[2] + 6);
  string n = v[3];
  R(i, n == "W" ? 0 : n == "U" ? 1 : c - 5) child(v[5 + i]);
  TY.k = n == "check" || n == "probe" ? 'v' : TY.n ? 'r' : 'g';
  TY.z[0] = DEL + 1;
  int t = n == "X" ? BODIES : n == "TW" ? WORDS : n == "TN" ? TAGS : -1;
  if (n == "B" || n == "O" || t >= 0) {
    LV p = common_in(common(t));
    GA = p[0], D1 = p[1], D2 = p[2], D3 = p[3];
    if (t < 0) {
      KW[0] = p[4], KW[1] = p[5], KN[0] = p[6], KN[1] = p[7], HE = p[8];
      Books b;
      long at[KINDS] = {};
      pool(b, SH.n[n == "O"], Pool(), at);
      out2(b.cv), out(b.p[EMIT] * inv(b.p[TAKE]));
    } else {
      int m = inside(SH.t[t]);
      R(s, SH.t[t].slices) PT[s] = LV(&p[4 + s * m], &p[4] + s * m + m);
      Out o = rows(t, 0);
      out(o.k), out(o.prod), out2(o.cap);
      R(s, SH.t[t].slices) out(o.share[s]);
      if (t != WORDS) out(o.live), out2(o.list);
      if (t == TAGS) out(o.head), out(o.tail);
    }
  } else if (n == "check") {
    Vf a(ch[0]);
    a.run();
    out2(a.D);
  } else if (n == "U")
    U(c - 6, v + 6);
  else if (n == "W")
    W_(v[5]);
  else
    step(n);
  ty_set(&TY);
  memcpy(CFD, ch[0].fd, 32);
  Pg q = {};
  q.ty = &TY;
  memcpy(q.pad + 4, CFD, 32);
  ty_walk(&q, LOW);
  finish(v[4], 9, 0);
}
