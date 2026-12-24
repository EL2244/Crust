// Two releases on one random tape, of steps that differ only in the rule's witness.
// The step is ActOut with no child, proving one output under policy ak or ak'. Build with -DREAL.
#include "driver.h"

// Releases p, with the witness in the seed of the randomness (as rprove does) or not.
static By release(const Sw& p, bool witness_in_seed, const F& tape) {
  static F empty[8192] = {F1};
  static O* o = al<O>(1);
  const char* e;
  if (witness_in_seed) {
    e = rprove(p, 0, 0, empty, *o, 1, tape);
  } else {
    App q = {};
    q.ty = p.id, q.d1 = q.d2 = 1, q.os = empty, q.ul = ULT[p.id] & 3;
    Obj* children[2] = {DUM, DUM};
    int present[2] = {0, 0};
    unsigned char key[32] = {7}, seed[32];
    SHA256((const unsigned char*)&tape, 32, seed);
    CUR = &p;
    e = Release(children, present, q, key, seed, *o);
    CUR = 0;
  }
  if (e || (e = Decide(*o))) throw Err{e};
  return pack(*o, OA->Uy, DUM->Uy, 1);
}

// The nonzero 32-byte words that two releases have in common, by position.
static std::set<size_t> common(const By& a, const By& b) {
  static const char zero[32] = {};
  std::set<size_t> s;
  for (size_t i = 0; i + 32 <= std::min(a.size(), b.size()); i += 32)
    if (!memcmp(&a[i], &b[i], 32) && memcmp(&a[i], zero, 32)) s.insert(i / 32);
  return s;
}

int main() try {
  init();
  static Sw p[2];
  WOu output = {F0, rnd(), rnd(), fu(500), rnd()};
  for (int i = 0; i < 2; i++) {
    p[i].id = S_ACTOUT;
    auto& w = wv<WAct>(p[i]);
    for (int j = 0; j < 3; j++) w.o[j].th = fu(j);
    w.f.dl = w.x = fu(100);
    w.o[0] = output;
    w.o[0].au = acct(1 + i).ak;
    w.pl[0][2] = F1;
  }
  int tapes = 20, sharing[2] = {0, 0};
  for (int trial = 0; trial < tapes; trial++) {
    F tape = hashF("tape", trial), other = hashF("other tape", trial);
    // Words that any two such releases share: constants of the format.
    auto fixed = common(release(p[0], 1, tape), release(p[1], 1, other));
    int beyond[2];
    for (int in_seed = 0; in_seed < 2; in_seed++) {
      beyond[in_seed] = 0;
      for (size_t i : common(release(p[0], in_seed, tape), release(p[1], in_seed, tape)))
        beyond[in_seed] += !fixed.count(i);
      sharing[in_seed] += beyond[in_seed] > 0;
    }
    printf("tape %d: %zu constant words; further shared words: %d without the witness in the seed, "
           "%d with it\n", trial, fixed.size(), beyond[0], beyond[1]);
  }
  printf("tapes with shared words: %d of %d without the witness in the seed, %d with it\n",
         sharing[0], tapes, sharing[1]);
  return 0;
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
