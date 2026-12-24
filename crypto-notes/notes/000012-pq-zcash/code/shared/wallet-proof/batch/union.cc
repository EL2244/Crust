// union join V.prog S.prog out          : the union slot of two programs
// union pair V.prog S.prog V.rec S.rec out : records of the union (item V, item S, proof V, proof S)
#include <string.h>
#include "schedule.h"

enum { ITEM = 32 }; // bytes of an item, at the start of a record

// Appends P to U. Calls keep their order; hints of P come after those already there.
static void append(Prog &U, const Prog &P, u32 calls, u32 hints, u32 lane, u32 proof) {
  u32 wires = U.w.size(), nx = U.X.size(), nl = U.L.size(), np = U.P.size(), total = U.ncall;
  auto place = [&](u32 l) -> u32 {
    if (l == NOL) return l;
    if (l < 50 * P.ncall) return l + 50 * calls;
    u32 h = (l / 50 - P.ncall) * 12 + l % 50 / 4 + hints;
    return 50 * (total + h / 12) + h % 12 * 4 + l % 50 % 4;
  };
  auto byte = [&](u32 a) { return a < ITEM ? a + ITEM * lane : a - ITEM + proof; };
  vector<u32> map, constant;
  for (size_t m = 0; m < P.mp.size(); m += 128) {
    size_t j = 0;
    while (j < U.mp.size() && memcmp(&U.mp[j], &P.mp[m], 2048)) j += 128;
    if (j == U.mp.size()) U.mp.insert(U.mp.end(), &P.mp[m], &P.mp[m] + 128);
    map.push_back(j / 128);
  }
  for (K c : P.kc) {
    size_t j = std::find(U.kc.begin(), U.kc.end(), c) - U.kc.begin();
    if (j == U.kc.size()) U.kc.push_back(c);
    constant.push_back(j);
  }
  for (HOp o : P.h) {
    if (o.t == 2)
      o.d += calls;
    else if (o.t != 4)
      o.d = place(o.d);
    if (o.t != 2) o.a = o.t == 0 ? byte(o.a) : place(o.a);
    if (o.t == 4)
      o.b = byte(o.b);
    else if (o.t != 2 && o.t != 5)
      o.b = place(o.b);
    U.h.push_back(o);
  }
  for (Wire w : P.w) {
    if (w.t == PUBLIC) w.k += 4 * lane;
    if (w.t == SUM) w.k = constant[w.k], w.x0 += nx, w.l0 += nl, w.p0 += np;
    if (w.t == HINT) w.k = map[w.k], w.src += wires, w.x0 += w.op == 2 ? nx : 0;
    if (w.t == VIEW || w.t == HINT) {
      w.map = map[w.map];
      for (u32 &l : w.ln) l = place(l);
    }
    U.w.push_back(w);
  }
  for (u32 x : P.X) U.X.push_back(x + wires);
  for (u32 x : P.az) U.az.push_back(x + wires);
  for (LT t : P.L) U.L.push_back({t.w + wires, constant[t.c]});
  for (PT t : P.P) U.P.push_back({t.u + wires, t.v + wires});
  for (Fx x : P.fx) {
    for (u32 &l : x.ln) l = place(l);
    U.fx.push_back(x);
  }
  if (lane && map[P.emap] != U.emap) puts("the two programs solve hints in different bases"), exit(1);
  U.emap = map[P.emap];
}

static Prog join(const Prog &A, const Prog &B) {
  Prog U = {};
  U.ncall = A.ncall + B.ncall;
  U.nhint = A.nhint + B.nhint;
  U.npub = 8;
  U.rec = A.rec + B.rec;
  U.D = std::max(A.D, B.D);
  append(U, A, 0, 0, 0, 2 * ITEM);
  append(U, B, A.ncall, A.nhint, 1, ITEM + A.rec);
  return U;
}

int main(int c, char **v) {
  if (c < 5) return puts("union join|pair V.prog S.prog ..."), 1;
  Prog A, B;
  A.file(v[2], 0);
  B.file(v[3], 0);
  if (A.npub != 4 || B.npub != 4) return puts("a lane has four public words"), 1;
  if (*v[1] == 'j') {
    Prog U = join(A, B);
    U.file(v[4], 1);
    printf("calls %u + %u, hints %u + %u, slots %u, wires %zu, constraints %zu, record %u B\n", A.ncall, B.ncall,
           A.nhint, B.nhint, U.ncall + (U.nhint + 11) / 12, U.w.size(), U.az.size() + U.fx.size(), U.rec);
    return 0;
  }
  FILE *f = fopen(v[4], "rb"), *g = fopen(v[5], "rb"), *o = fopen(v[6], "wb");
  vector<char> a(A.rec), b(B.rec);
  long n = 0;
  for (; fread(&a[0], A.rec, 1, f) && fread(&b[0], B.rec, 1, g); n++) {
    fwrite(&a[0], ITEM, 1, o);
    fwrite(&b[0], ITEM, 1, o);
    fwrite(&a[ITEM], A.rec - ITEM, 1, o);
    fwrite(&b[ITEM], B.rec - ITEM, 1, o);
  }
  fclose(o);
  printf("%ld pairs\n", n);
}
