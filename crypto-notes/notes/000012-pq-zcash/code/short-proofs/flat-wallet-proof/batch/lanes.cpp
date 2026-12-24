// lanes.cpp: tests that the rows of a verifier program fix all that a batch prover could otherwise choose. lanes program records i [out]
// In a batch proof every input lane of a hash call and every hint is the prover's. Bits that the record supplies are free. Each other bit must be fixed by a row,
// given the outputs of the calls, and each hint by the row that defines it. out: the program is written without its fixed rows, as a control.
extern "C"{
#include "field.h"
}
#include "program.h"
#include <map>
#include <set>
using std::vector; typedef uint32_t u32;
static Prog G; static vector<u64> L; static vector<K> W; static const u8 *rec;
static u64 lane(u32 l) { return l == NOL ? 0 : L[l]; }
static K mul(K a, K b) { return fu(fm(uf(a), uf(b))); }
static K value(u32 i) { Wire &w = G.w[i]; K a = 0;
  if (w.t == 2) return memcpy(&a, rec + 8 * w.k, 8), a;
  if (w.t != 1) { K x = lane(w.ln[0]) ^ lane(w.ln[1]) | (K)(lane(w.ln[2]) ^ lane(w.ln[3])) << 64; if (!w.map) return x; for (int b = 0; b < 128; b++) if (x >> b & 1) a ^= G.mp[128 * w.map + b]; return a; }
  a = G.kc[w.k]; for (u32 j = 0; j < w.nx; j++) a ^= W[G.X[w.x0 + j]];
  for (u32 j = 0; j < w.nl; j++) a ^= mul(W[G.L[w.l0 + j].w], G.kc[G.L[w.l0 + j].c]);
  for (u32 j = 0; j < w.np; j++) a ^= mul(W[G.P[w.p0 + j].u], W[G.P[w.p0 + j].v]);
  return a; }
int main(int c, char **a) {
  if (c < 4) return fputs("lanes program records i [out]\n", stderr), 2;
  f_init(); FILE *f = fopen(a[1], "rb"); if (!f) return puts("no program"), 2;
  G.file(f, 0); vector<u8> r(G.rec + 8); f = fopen(a[2], "rb"); if (!f || atoi(a[3]) < 0 || fseek(f, 48 + (long)G.rec * atoi(a[3]), 0) || !fread(&r[0], G.rec, 1, f)) return puts("no record"), 2; rec = &r[0];
  u32 n = G.w.size(), calls = 50 * G.ncall; L.resize(50 * (G.ncall + (G.nhint + 11) / 12)); W.resize(n);
  vector<u64> bound(calls, ~0ull); vector<u32> reader(G.rec, NOL); long twice = 0, unread = 0; // bound: the bits of an input lane that the record does not supply
  for (HOp &o : G.h) switch (o.t) {
    case 0: { int k = o.c & 15; u64 x = 0; memcpy(&x, rec + o.a, k); L[o.d] = x ^ lane(o.b); bound[o.d] = k < 8 ? ~0ull << 8 * k : o.a < 8 * G.npub ? ~0ull : 0; // the public words come from the statement
      for (int i = 0; i < k; i++) twice += reader[o.a + i] != NOL && reader[o.a + i] != o.d, reader[o.a + i] = o.d; } break;
    case 1: L[o.d] = o.c ^ lane(o.a) ^ lane(o.b); if (o.a != o.d) bound[o.d] = ~0ull; break;
    case 2: { u64 s[25], *p = &L[50 * o.d]; for (int i = 0; i < 25; i++) s[i] = p[2 * i]; kp(s, 24); for (int i = 0; i < 25; i++) p[2 * i + 1] = s[i]; } break;
    case 3: if (L[o.a] >> o.c & 1) for (int i = 0; i < 8; i += 2) std::swap(L[o.d + i], L[o.b + i]), std::swap(bound[o.d + i], bound[o.b + i]); break;
    case 5: L[o.d] = o.c ^ (L[o.a] >> (o.b & 63) & (1 << (o.b >> 8)) - 1); bound[o.d] = ~0ull; break;
    default: abort(); }
  for (u32 x : reader) unread += x == NOL;
  vector<vector<u32>> users(n), views(calls); vector<u8> zero(n); for (u32 z : G.az) zero[z] = 1;
  for (u32 i = 0; i < n; i++) { Wire &w = G.w[i];
    if (w.t == 3) { K x = W[w.src]; if (w.op) x = fu(finv(uf(x))); L[w.ln[0]] = x; L[w.ln[2]] = x >> 64; }
    if (!w.t) for (u32 l : w.ln) if (l < calls) views[l].push_back(i);
    if (w.t == 1) { for (u32 j = 0; j < w.nx; j++) users[G.X[w.x0 + j]].push_back(i); for (u32 j = 0; j < w.nl; j++) users[G.L[w.l0 + j].w].push_back(i);
      for (u32 j = 0; j < w.np; j++) users[G.P[w.p0 + j].u].push_back(i), users[G.P[w.p0 + j].v].push_back(i); }
    W[i] = value(i); if (zero[i] && W[i]) return puts("the record is refused"), 2; }
  long bits = 0, loose = 0, hints = 0; vector<u8> tied(calls); // a fixed row defines its first lane in each half
  for (Fx &x : G.fx) for (int h = 0; h < 2; h++) { u32 d = x.ln[2 * h]; if ((lane(d) ^ lane(x.ln[2 * h + 1]) ^ lane(x.ln[4 + h])) != (u64)(x.c >> 64 * h)) return puts("a fixed row is false"), 2; if (d != NOL && d != x.ln[2 * h + 1] && d != x.ln[4 + h]) tied[d] = 1; }
  std::map<u32, vector<K>> basis; // the changes that bound bits make in a row must be independent
  for (u32 l = 0; l < calls; l += 2) { bits += __builtin_popcountll(bound[l]); if (tied[l] || !bound[l]) continue;
    std::set<u32> near(views[l].begin(), views[l].end()), edge = near; for (int d = 0; d < 2; d++) { std::set<u32> next; for (u32 i : edge) if (users[i].size() < 64) next.insert(users[i].begin(), users[i].end()); near.insert(next.begin(), next.end()); edge = next; }
    for (int b = 0; b < 64; b++) if (bound[l] >> b & 1) { vector<K> old; int held = 0; L[l] ^= 1ull << b;
      for (u32 i : near) { old.push_back(W[i]); K x = W[i] = value(i); if (zero[i] && x && !held) { for (K y : basis[i]) x = std::min(x, x ^ y); if (x) basis[i].push_back(x), held = 1; } }
      L[l] ^= 1ull << b; int k = 0; for (u32 i : near) W[i] = old[k++]; loose += !held; } }
  for (u32 i = 0; i < n; i++) if (Wire &h = G.w[i]; h.t == 3) { int held = 0; // the row is hint + source, or hint * source + 1
    for (u32 z : users[i]) { Wire &w = G.w[z]; if (!zero[z] || w.nl) continue;
      if (!h.op) held |= !w.k && !w.np && w.nx == 2 && (G.X[w.x0] ^ G.X[w.x0 + 1]) == (i ^ h.src);
      else { K s = 0; int all = !w.nx && G.kc[w.k] == 1; for (u32 j = 0; j < w.np; j++) { PT p = G.P[w.p0 + j]; all &= (p.u == i) != (p.v == i); if (all) s ^= W[p.u ^ p.v ^ i]; } held |= all && s == W[h.src]; } }
    hints += !held; }
  printf("bound bits %ld, loose %ld; hints %u, loose %ld; bytes read twice %ld, unread %ld\n", bits, loose, G.nhint, hints, twice, unread);
  if (c > 4) G.fx.clear(), G.file(a[4], 1);
  return loose || hints || twice || unread; }
