// False statements forced through the steps of the standard variant (Appendix D, Section 5).
// Each is proved by force and must be rejected. It is then proved again, in a new process whose circuit
// lacks the checks that it violates, and should be accepted. The 1,920 linear constraints Kc1 and Kc2
// have no switch. Build with -DREAL -DSTOCK -DSJN=0 -DNXL=18.
#include "driver.h"
#include "again.h"
#include <functional>
using namespace sk;

static Acct victim, thief, two_of_three, three_of_three;
static F message;
static O *left_child, *right_child;
static u64 counter;
static Ak& keys(Acct& a) { return *(Ak*)a.k; }

// The cells of the three steps for one signature.
struct Cells {
  Sc kec;
  WSig w;
  u64 pa[NR], pb[NR];
};

static Cells& sign(Acct& a, int seat, F msg) {
  Cells* c = al<Cells>(1);
  u8 g[32], signature[SGB];
  msgb(g, msg, a.ak);
  for (;;) {
    F r = hashF("rnd", ++counter);
    ssign(signature, keys(a).k[seat], g, (u8*)&r);
    if (!wit3(c->kec, c->w, c->pa, c->pb, keys(a).pk[seat], msg, signature, keys(a).p, seat)) return *c;
  }
}

static Sw& kec_step(Kc& c) {
  kload(c);
  Sw& p = S_(S_KEC);
  wv<WKec>(p).ph = fu(c.ph);
  p.pa = c.pf[4], p.pb = p.pa + NR;
  left_child = right_child = 0;
  return p;
}
static O* kec_object(Kc& c) { return go(0, kec_step(c), 0, 0); }

static Sw& alg_step(Cells& c, O* first, O* second) {
  Sw& p = S_(S_SIG);
  wv<WSig>(p) = c.w;
  p.pa = c.pa, p.pb = c.pb;
  left_child = first, right_child = second;
  return p;
}
static Sw& alg_step(Cells& c) {
  O *first = kec_object(c.kec.a), *second = kec_object(c.kec.b);
  return alg_step(c, first, second);
}
static O* signer(Acct& a, int seat, F msg) {
  Sw& p = alg_step(sign(a, seat, msg));
  return go(0, p, left_child, right_child);
}
static Sw& join_step(O* earlier, O* added, bool opens) {
  Sw& p = S_(S_SJOIN);
  wv<WOj>(p).n = fu(opens);
  left_child = earlier, right_child = added;
  return p;
}

// The blocks 0^512 || w1Encode(w1), and both Kec steps on them from the first block b0.
static void absorb(Sc& c) {
  alignas(8) u8 x[1088] = {};
  pkb(x + 64, c.w1[0], 2048, 4);
  kec(c.a, 1, (u64*)c.b0, (u64(*)[17])x);
  kec(c.b, 0, c.a.fin, (u64(*)[17])(x + 544));
}
static Sw& first_block(int byte, int value) {
  Cells& c = sign(victim, 0, message);
  c.kec.b0[byte] = value;
  absorb(c.kec);
  return kec_step(c.kec.a);
}

static void put(Kc& c, int row, u64 v, int n) {  // overwrite n single bits
  for (int i = 0; i < n; i++) c.pf[4][row + i] &= ~(1ULL << nB);
  sb(c, row, v, n);
}
// Rewrites the swaps of the shuffle for the positions j[0..59], with the true signs.
static void swaps(Kc& c, const int* j) {
  int digit[256] = {};
  for (int t = 0; t < 60; t++) {
    int v = j[t], y = digit[v];
    put(c, bJ + 8 * t, v, 8), put(c, bY + 2 * t, y, 2);
    u128 lo = 0, hi = 0;
    for (int a = 0; a < 64; a++) {
      int d = a - (v & 63);
      u128 g = digit[(v & 192) + a];
      if (d < 0) lo |= g << 2 * (63 + d);
      if (d > 0) hi |= g << 2 * (d - 1);
    }
    u64 *q = c.pf[5] + qR + 4 * t, mask = ~0ULL >> 1;
    q[0] = lo & mask, q[1] = lo >> 63, q[2] = hi & mask, q[3] = hi >> 63;
    digit[v] += 1 + (c.fin[0] >> t & 1) - y;
    digit[196 + t] += y;
  }
}
// Rewrites the selection, with the first byte whose verdict differs from want_rejected given that verdict, and then the swaps.
static Sw& select_wrongly(bool want_rejected) {
  Kc& c = sign(victim, 0, message).kec.b;
  const u8* b = (const u8*)c.fin + 8;
  int i = 196, j[60];
  bool done = false;
  for (int k = 0; k < 128; k++) {
    int over = i == 256, rejected = !over && b[k] > i;
    if (!done && !over && rejected != want_rejected) rejected = want_rejected, done = true;
    put(c, bD + 8 * k, i - b[k] + 256 * rejected - over, 8);
    put(c, bR + k, rejected, 1), put(c, bO + k, over, 1);
    if (!over && !rejected) j[i++ - 196] = b[k];
  }
  swaps(c, j);
  return kec_step(c);
}

// Columns of Alg for the victim's key with no secret: a random response z, the challenge c, and the
// high bits that result.
static void forge(Cells& c) {
  static u8 b[3 * LL * 256];
  for (;;) {
    xof(256, (u8*)&++counter, 8, b, sizeof b);
    for (int i = 0; i < LL * 256; i++)
      c.kec.s.z[0][i] = (b[3 * i] | b[3 * i + 1] << 8 | b[3 * i + 2] << 16) % (2 * ZB + 1) - ZB;
    memset(c.kec.s.h, 0, sizeof c.kec.s.h);
    vfy(c.kec.t1, c.kec.s, c.kec.w1, c.kec.v);
    if (au::algcols(c.pa, c.pb, c.kec.t1, c.kec.s, c.kec.w1, c.kec.v, 0) >= 0) break;
  }
  au::sb(c.pb, au::bI, 1), au::sb(c.pb, au::bI + 4, 1);
}
static void as_policy(Cells& c, Acct& a) {
  c.w.t = fu(keys(a).p.t), c.w.uw = keys(a).p.uw;
  memcpy(c.w.sib, keys(a).p.leaf, 128), memcpy(c.w.sib + 4, keys(a).p.node, 128);
}

struct Attack {
  const char* name;
  std::function<Sw&()> build;
};
#define ATTACK []() -> Sw&
static std::vector<Attack> attacks = {
  {"control: first Kec step", ATTACK { return kec_step(sign(victim, 0, message).kec.a); }},
  {"control: second Kec step", ATTACK { return kec_step(sign(victim, 0, message).kec.b); }},
  {"control: Alg", ATTACK { return alg_step(sign(victim, 0, message)); }},
  {"control: join of two signers", ATTACK {
     O* a = signer(two_of_three, 0, message);
     return join_step(a, signer(two_of_three, 2, message), false); }},
  {"a state bit flipped", ATTACK {
     Kc& c = sign(victim, 0, message).kec.b;
     c.pf[0][700] ^= 1ULL << 30;
     return kec_step(c); }},
  {"a helper bit x0 flipped", ATTACK {
     Kc& c = sign(victim, 0, message).kec.b;
     c.pf[1][700] ^= 1ULL << 30;
     return kec_step(c); }},
  {"a carry raised by one", ATTACK {
     Kc& c = sign(victim, 0, message).kec.b;
     c.z[0][64 * 700 + 30]++;
     return kec_step(c); }},
  {"a parity bit of theta flipped", ATTACK {
     Kc& c = sign(victim, 0, message).kec.b;
     c.pf[2][1700] ^= 1ULL << 9;
     return kec_step(c); }},
  {"an output bit flipped", ATTACK {
     Kc& c = sign(victim, 0, message).kec.a;
     c.pf[4][1300] ^= 1ULL << 16;
     return kec_step(c); }},
  {"another round constant", ATTACK {
     Cells& c = sign(victim, 0, message);
     RCK[5] ^= 1;
     absorb(c.kec);
     RCK[5] ^= 1;
     return kec_step(c.kec.a); }},
  {"the first step's cells under ph = 0", ATTACK {
     Sw& p = kec_step(sign(victim, 0, message).kec.a);
     wv<WKec>(p).ph = F0;
     return p; }},
  {"another context string", ATTACK { return first_block(70, 'x'); }},
  {"the prefix of pre-hash mode", ATTACK { return first_block(64, 1); }},
  {"the padding of SHA-3 in place of SHAKE's", ATTACK { return first_block(114, 6); }},
  {"no last bit of padding", ATTACK { return first_block(135, 0); }},
  {"a nonzero capacity in the first block", ATTACK { return first_block(150, 1); }},
  {"an admissible byte rejected", ATTACK { return select_wrongly(true); }},
  {"a byte accepted above its limit", ATTACK { return select_wrongly(false); }},
  {"swaps at positions that the bytes do not name", ATTACK {
     Kc& c = sign(victim, 0, message).kec.b;
     int j[60];
     for (int t = 0; t < 60; t++) j[t] = t;
     swaps(c, j);
     return kec_step(c); }},
  {"a false digit read in a swap", ATTACK {
     Kc& c = sign(victim, 0, message).kec.b;
     put(c, bY, 1, 2);
     return kec_step(c); }},
  {"Kec steps in the other order", ATTACK {
     Cells& c = sign(victim, 0, message);
     O *first = kec_object(c.kec.a), *second = kec_object(c.kec.b);
     return alg_step(c, second, first); }},
  {"first Kec step of another signature", ATTACK {
     O* first = kec_object(sign(victim, 0, message).kec.a);
     Cells& c = sign(victim, 0, message);
     return alg_step(c, first, kec_object(c.kec.b)); }},
  {"no key: w1 is not what was hashed", ATTACK {
     Cells& c = sign(victim, 0, message);
     O *first = kec_object(c.kec.a), *second = kec_object(c.kec.b);
     forge(c);
     return alg_step(c, first, second); }},
  {"no key: chosen challenge", ATTACK {
     Cells& c = sign(victim, 0, message);
     forge(c);
     absorb(c.kec);
     return alg_step(c); }},
  {"no key: second step from another state", ATTACK {
     // The second step is an honest one on another message, so only the first reads this message.
     Cells &old = sign(victim, 0, message + F1), &c = sign(victim, 0, message);
     memcpy(c.kec.w1, old.kec.w1, sizeof c.kec.w1);
     absorb(c.kec);
     O *first = kec_object(c.kec.a), *second = kec_object(old.kec.b);
     old.w.msg = message;
     return alg_step(old, first, second); }},
  {"signature made for another message", ATTACK {
     Cells& c = sign(victim, 0, message + F1);
     c.w.msg = message;
     return alg_step(c); }},
  {"thief's key at the victim's seat", ATTACK {
     Acct pretend = thief;
     pretend.ak = victim.ak;
     Cells& c = *al<Cells>(1);
     u8 g[32], signature[SGB], r[32] = {};
     msgb(g, message, victim.ak);
     ssign(signature, keys(thief).k[0], g, r);
     wit3(c.kec, c.w, c.pa, c.pb, keys(thief).pk[0], message, signature, keys(victim).p, 0);
     return alg_step(c); }},
  {"signature made for another policy", ATTACK {
     Cells& c = sign(two_of_three, 0, message);
     c.w.uw += F1;
     return alg_step(c); }},
  {"first signer of 2-of-3 meets the policy", ATTACK {
     Cells& c = sign(two_of_three, 0, message);
     c.pb[au::bN] &= ~(1ULL << au::BB);
     return alg_step(c); }},
  {"the same signer twice", ATTACK {
     O* a = signer(two_of_three, 1, message);
     return join_step(a, signer(two_of_three, 1, message), false); }},
  {"seats out of order", ATTACK {
     O* a = signer(two_of_three, 2, message);
     return join_step(a, signer(two_of_three, 0, message), false); }},
  {"signers of two messages", ATTACK {
     O* a = signer(two_of_three, 0, message + F1);
     return join_step(a, signer(two_of_three, 1, message), false); }},
  {"another policy's signer continues the count", ATTACK {
     O* a = signer(two_of_three, 0, message);
     return join_step(a, signer(three_of_three, 1, message), false); }},
  {"new policy over an unfinished one", ATTACK {
     O* a = signer(two_of_three, 0, message);
     return join_step(a, signer(thief, 0, message), true); }},
  {"a joined object added as one signer", ATTACK {
     O *a = signer(three_of_three, 0, message), *b = signer(three_of_three, 1, message);
     O* both = go(0, join_step(a, b, false), a, b);
     return join_step(a, both, false); }},
  {"a Kec object in the place of a signer", ATTACK {
     O* a = signer(victim, 0, message);
     return join_step(a, kec_object(sign(victim, 0, message).kec.a), true); }},
};

static const char* verdict(Sw& s) {
  O* o = nO();
  FORCE = 1;
  const char* e = go0(0, s, left_child, right_child, *o, 0);
  FORCE = 0;
  if (!e && Decide(*o)) e = "forced object rejected";
  return e ? e : "ACCEPTED";
}

// Usage: keccak_attacks, or keccak_attacks N STEP CHECK... for one attack with checks deleted.
int main(int argc, char** argv) {
  for (int i = 3; i < argc; i++) DX[ND_][0] = atoi(argv[2]), DX[ND_++][1] = atoi(argv[i]);
  ::init();
  victim = acct(1), thief = acct(2), two_of_three = acct(3, 2, 3), three_of_three = acct(4, 3, 3);
  message = hashF("message", 0);
  int total = 0, rejected = 0, switched = 0, reopened = 0;
  for (size_t n = 0; n < attacks.size(); n++) try {
    if (argc > 1 && n != atoi(argv[1])) continue;
    total += strncmp(attacks[n].name, "control", 7) != 0;
    Fr frame;
    counter = n << 32;
    Sw& s = attacks[n].build();
    int step = s.id;
    const char* first_run = verdict(s);
    if (argc > 1) return puts(first_run), 0;
    printf("%-48s %s", attacks[n].name, first_run);
    rejected += !strcmp(first_run, "forced object rejected");
    std::string checks;
    for (int k : mk::FS_) checks += " " + std::to_string(k);
    if (checks.size() && mk::FS_.size() <= 8) {
      char line[100] = "no output\n";
      FILE* f = again(std::to_string(n) + " " + std::to_string(step) + checks);
      fgets(line, sizeof line, f);
      pclose(f);
      line[strlen(line) - 1] = 0;
      printf("; without%s: %s", checks.c_str(), line);
      switched++, reopened += !strcmp(line, "ACCEPTED");
    }
    puts("");
    fflush(stdout);
  } catch (Err& e) {
    printf("%-48s FAILED: %s\n", attacks[n].name, e.e);
  }
  printf("%d false statements, %d rejected; of %d with switches, %d accepted once their checks are deleted\n",
         total, rejected, switched, reopened);
  return rejected != total;
}
