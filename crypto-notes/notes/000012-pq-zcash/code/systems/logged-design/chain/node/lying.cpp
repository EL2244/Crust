// lying.cpp: libnd with a merge prover that alters one message before it is hashed, for tests. MERGE_LIE="NAME SLOT" names the lie.
// Each lie is chosen so that all digests fit and one test of Check fails alone. It is built as library.cpp is, and merges one node at a time.
struct NT; struct Nd; struct NBody;
static void lie(NT&, Nd*, NBody*, int stage);
#define CHEAT(...) __VA_ARGS__
#include "library.cpp"
static void lie(NT& T, Nd* r, NBody* B, int stage) {
  const char* e = getenv("MERGE_LIE"); char s[32]; int c = 0;
  if (!e || sscanf(e, "%31s %d", s, &c) < 1) return;
  auto is = [&](const char* name, int at) { return stage == at && !strcmp(s, name); };
  auto add = [&](int i, K x = K1) { K* m = (K*)B->w[stage]; m[i] = kx(m[i], x); };
  auto kernel = [&](int i, K a, K b) { add(i, b), add(i + 1, a); };        // unseen by the weights a and b
  const int f = T.f;
  if (is("g", 1)) B->w[1][0] ^= 1;
  if (is("P1", 2)) add(316 * c + 5);
  if (is("omega", 2)) r->y[0] = kx(r->y[0], K1);
  if (is("P'", 2)) kernel(316 * f, kget(&r->a1, 0), kget(&r->a1, 1));
  if (is("P2", 3)) add(T.N2 * c + 256);                                    // X_256 vanishes on the points of the sum
  if (is("P'2", 3)) kernel(T.N2 * f, _mm_cvtsi32_si128(((u8*)T.sq)[0]), _mm_cvtsi32_si128(((u8*)T.sq)[1]));
  if (is("J", 4)) add((2 * T.ms - 1) * c);
  if (is("J'", 5)) add(f);
  if (is("J''", 5)) add(4 * f - 3);
  if (is("v", T.c6 ? 4 : 6)) {                                             // two hints, which only the form U reads
    if (T.c6) uvec(T, r, nullptr);
    kernel(T.vp(B, 0) - (K*)B->w[stage] + 1604, kget(r->ud[0], 4), kget(r->ud[0], 5));
  }
  if (is("g'", 7)) B->w[7][0] ^= 1;                                        // 1 has trace 0
}
/// Moves a record's opened points to the first or the last points of the domain's first or last strata.
extern "C" __attribute__((visibility("default"))) void nd_edge(void* rec, int last) {
  NRec* r = topRec(rec); NT& T = *(NT*)r->ty; r->tag[0]++;                 // tables of weights are kept by the tag
  for (int q = 0; q < T.t; q++) r->pos[q] = last ? T.n - 1 - (q << T.dep) : q << T.dep;
}
