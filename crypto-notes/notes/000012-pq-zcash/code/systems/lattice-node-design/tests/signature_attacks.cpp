// False statements forced through the Sig step of the Poseidon variant (Appendix D, Section 5).
// Each is proved by force and must be rejected. It is then proved again, in a new process whose
// circuit lacks the checks that it violates, and should be accepted. Build with -DREAL.
#include "driver.h"
#include "again.h"
#include <functional>
using namespace ml;

// What a prover puts into the free columns. v stands for A z - 2^13 c t1 over the integers.
struct Claim {
  i32 t1[KK][256], w1[KK][256];
  i64 v[KK][256];
  Sig s;
  u8 sign[256];
  u64 q;
  int hints;
};
typedef std::function<void(Claim&)> Edit;

static Plan P;             // the transaction that is signed
static Acct victim, thief, two_of_three, three_of_three;
static u64 counter;
static Ak& keys(Acct& a) { return *(Ak*)a.k; }

static void draw_mask(i32 y[][256]) {
  u8 seed[8], b[3 * LL * 256];
  memcpy(seed, &++counter, 8);
  xof(256, seed, 8, b, sizeof b);
  for (int i = 0; i < LL * 256; i++)
    y[0][i] = (b[3 * i] | b[3 * i + 1] << 8 | b[3 * i + 2] << 16) % (2 * ZB + 1) - ZB;
}

static void set_v(Claim& c) {
  static i32 unused[KK][256];
  memset(c.s.h, 0, sizeof c.s.h);
  vfy(c.t1, c.s, unused, c.v);
}

// The signing loop with key k, hashing (kd, msg, ak). edit changes the challenge before the response.
// It stops at the first response whose number of hints lies in [lo, hi].
static Claim& respond(const Key& k, F kd, F msg, F ak, Edit edit = 0, int lo = 0, int hi = OMG) {
  static Claim c;
  memcpy(c.t1, k.t1, sizeof c.t1);
  for (;;) {
    i32 y[LL][256], w[KK][256], cs[256], low;
    draw_mask(y);
    mulA(w, y);
    for (int i = 0; i < KK * 256; i++) dec(w[0][i], c.w1[0][i], low);
    F h[4];
    au::chal(h, kd, msg, ak, c.w1);
    if (!au::unrank(h, c.s.c, c.sign, &c.q)) continue;
    if (edit) edit(c);
    bool in_range = true;
    for (int r = 0; r < LL; r++) {
      cmul(cs, c.s.c, k.s1[r]);
      for (int j = 0; j < 256; j++) in_range &= abs(c.s.z[r][j] = y[r][j] + cs[j]) <= ZB;
    }
    if (!in_range) continue;
    set_v(c);
    c.hints = au::algcols(PA_, PB_, c.t1, c.s, c.w1, c.v, c.sign);
    if (c.hints >= lo && c.hints <= hi) return c;
  }
}
static Claim& honest(Acct& a, int seat, F msg) {
  return respond(keys(a).d[seat].k, keys(a).d[seat].kd, msg, a.ak);
}

static void put(int row, u64 x, int n) {  // overwrite n single bits of the second column
  for (int i = 0; i < n; i++) PB_[row + i] &= ~(1ULL << au::BB);
  au::sb(PB_, row, x, n);
}

// The step's input for a claim at a seat of policy p. need and last are the child's, or 0 for a new policy.
static Sw& input(Claim& c, const au::Pol& p, int seat, int need = 0, int last = 0) {
  if (au::algcols(PA_, PB_, c.t1, c.s, c.w1, c.v, c.sign) < 0) throw Err{"no representation"};
  u64 q = c.q >> au::NQB ? c.q - lo64(au::QT) + (1ULL << au::NQB) : c.q;
  put(au::bQ, q, au::NQB + 1);
  put(au::bI, 1 << (seat & 3) | 16 << (seat >> 2), 8);
  put(au::bX, !need, 1);
  put(au::bN, (need ? need : p.t) - 1, 4);
  put(au::bL, seat - last, 4);
  Sw& s = S_(S_SIG);
  auto& w = wv<WSJ>(s);
  w.s.t = fu(p.t), w.s.uw = p.uw;
  memcpy(w.s.sib, p.leaf + (seat & 12), 128);
  memcpy(w.s.sib + 4, p.node, 128);
  P.head(w.p, 0);
  s.pa = PA_, s.pb = PB_;
  return s;
}

static O* child;  // the OK of earlier signers, if the attack has one
static void signed_by(Acct& a, int seat) {
  child = go(0, input(honest(a, seat, P.msg(0)), keys(a).p, seat), 0, 0);
}
static int first(const Claim& c, bool nonzero) {
  int i = 0;
  while ((c.s.c[i] != 0) != nonzero) i++;
  return i;
}
static Claim& as_thief(F ak) { return respond(keys(thief).d[0].k, keys(thief).d[0].kd, P.msg(0), ak); }
static Sw& thief_subtree(int selectors) {  // the thief's own leaves under the victim's nodes
  Sw& s = input(as_thief(victim.ak), keys(victim).p, 0);
  memcpy(wv<WSJ>(s).s.sib, keys(thief).p.leaf, 128);
  put(au::bI, selectors, 8);
  return s;
}
static Key no_key() {  // the victim's public key with no secret
  Key k = {};
  memcpy(k.t1, keys(victim).d[0].k.t1, sizeof k.t1);
  return k;
}

struct Attack {
  const char* name;
  std::function<Sw&()> build;
};
static std::vector<Attack> attacks = {
  {"control: honest signature", []() -> Sw& {
     return input(honest(victim, 0, P.msg(0)), keys(victim).p, 0); }},
  {"control: honest second signer", []() -> Sw& {
     signed_by(two_of_three, 0);
     return input(honest(two_of_three, 2, P.msg(0)), keys(two_of_three).p, 2, 1, 1); }},
  {"no key: the response is the mask", []() -> Sw& {
     Key zero = {};
     Claim& c = respond(zero, keys(victim).d[0].kd, P.msg(0), victim.ak);
     memcpy(c.t1, keys(victim).d[0].k.t1, sizeof c.t1);
     return input(c, keys(victim).p, 0); }},
  {"thief's signature shown with the victim's t1", []() -> Sw& {
     Claim& c = respond(keys(thief).d[0].k, keys(victim).d[0].kd, P.msg(0), victim.ak);
     memcpy(c.t1, keys(victim).d[0].k.t1, sizeof c.t1);
     return input(c, keys(victim).p, 0); }},
  {"no key: chosen challenge", []() -> Sw& {
     static Claim c;
     F h[2] = {hashF("chosen", 0), hashF("chosen", 1)};
     au::unrank(h, c.s.c, c.sign, &c.q);
     memcpy(c.t1, keys(victim).d[0].k.t1, sizeof c.t1);
     draw_mask(c.s.z);
     set_v(c);
     for (int i = 0; i < KK * 256; i++) c.w1[0][i] = useh(0, mq(c.v[0][i]));
     return input(c, keys(victim).p, 0); }},
  {"no key: zero challenge", []() -> Sw& {
     return input(respond(no_key(), keys(victim).d[0].kd, P.msg(0), victim.ak,
                          [](Claim& c) { memset(c.s.c, 0, 256); }), keys(victim).p, 0); }},
  {"challenge of weight 61", []() -> Sw& {
     auto& d = keys(victim).d[0];
     return input(respond(d.k, d.kd, P.msg(0), victim.ak, [](Claim& c) {
       int i = first(c, false);
       c.s.c[i] = 1 - 2 * c.sign[i]; }), keys(victim).p, 0); }},
  {"one sign of the challenge inverted", []() -> Sw& {
     auto& d = keys(victim).d[0];
     return input(respond(d.k, d.kd, P.msg(0), victim.ak, [](Claim& c) {
       c.s.c[first(c, true)] *= -1; }), keys(victim).p, 0); }},
  {"one position of the support moved", []() -> Sw& {
     auto& d = keys(victim).d[0];
     return input(respond(d.k, d.kd, P.msg(0), victim.ak, [](Claim& c) {
       int from = first(c, true), to = first(c, false);
       c.s.c[from] = 0;
       c.s.c[to] = 1 - 2 * c.sign[to]; }), keys(victim).p, 0); }},
  {"a coefficient +1 whose sign bit says -1", []() -> Sw& {
     auto& d = keys(victim).d[0];
     static int at;
     Sw& s = input(respond(d.k, d.kd, P.msg(0), victim.ak, [](Claim& c) {
       for (at = 0; c.s.c[at] != -1;) at++;
       c.s.c[at] = 1; }), keys(victim).p, 0);
     put(au::BO + 512 + at, 1, 1);  // c+ and a are both set
     return s; }},
  {"76 or more hints", []() -> Sw& {
     auto& d = keys(victim).d[0];
     return input(respond(d.k, d.kd, P.msg(0), victim.ak, 0, OMG + 1, 2048), keys(victim).p, 0); }},
  {"signature made for another policy", []() -> Sw& {
     auto& d = keys(victim).d[0];
     return input(respond(d.k, d.kd, P.msg(0), thief.ak), keys(victim).p, 0); }},
  {"signature made for another message", []() -> Sw& {
     return input(honest(victim, 0, P.msg(0) + F1), keys(victim).p, 0); }},
  {"thief's key at the victim's seat", []() -> Sw& {
     return input(as_thief(victim.ak), keys(victim).p, 0); }},
  {"thief's key, no leaf selected", []() -> Sw& {
     Sw& s = input(as_thief(victim.ak), keys(victim).p, 0);
     put(au::bI, 16, 8);
     return s; }},
  {"thief's leaves at the victim's node", []() -> Sw& { return thief_subtree(1 | 16); }},
  {"thief's leaves, no node selected", []() -> Sw& { return thief_subtree(1); }},
  {"first signer of 2-of-3 meets the policy", []() -> Sw& {
     Sw& s = input(honest(two_of_three, 0, P.msg(0)), keys(two_of_three).p, 0);
     put(au::bN, 0, 4);
     return s; }},
  {"second signer of 3-of-3 counts twice", []() -> Sw& {
     signed_by(three_of_three, 0);
     Sw& s = input(honest(three_of_three, 1, P.msg(0)), keys(three_of_three).p, 1, 2, 1);
     put(au::bN, 0, 4);
     return s; }},
  {"the same signer twice", []() -> Sw& {
     signed_by(two_of_three, 1);
     return input(honest(two_of_three, 1, P.msg(0)), keys(two_of_three).p, 1, 1, 1); }},
  {"seats out of order", []() -> Sw& {
     signed_by(two_of_three, 2);
     return input(honest(two_of_three, 0, P.msg(0)), keys(two_of_three).p, 0, 1, 0); }},
  {"another policy's signer continues the count", []() -> Sw& {
     signed_by(two_of_three, 0);
     Sw& s = input(honest(three_of_three, 1, P.msg(0)), keys(three_of_three).p, 1, 1, 1);
     return s; }},
  {"new policy over an unfinished one", []() -> Sw& {
     signed_by(two_of_three, 0);
     Sw& s = input(honest(thief, 0, P.msg(0)), keys(thief).p, 0);
     put(au::bN, 1, 4);
     return s; }},
  {"earlier signer signed another message", []() -> Sw& {
     P.flo = F1;
     signed_by(two_of_three, 0);
     P.flo = F0;
     return input(honest(two_of_three, 1, P.msg(0)), keys(two_of_three).p, 1, 1, 1); }},
  {"continuing with no child", []() -> Sw& {
     return input(honest(two_of_three, 0, P.msg(0)), keys(two_of_three).p, 0, 1, 0); }},
  {"a stretch in the place of earlier signers", []() -> Sw& {
     Sw& t = S_(S_STRETCHEXT);
     auto& w = wv<WStretch>(t);
     w.start = P.msg(0);
     for (int k = 0; k < 24; k++) w.b[k][1] = fu(k);
     child = go(0, t, 0, 0);
     return input(honest(thief, 0, P.msg(0)), keys(thief).p, 0); }},
};

static const char* verdict(Sw& s) {
  O* o = nO();
  FORCE = 1;
  const char* e = go0(0, s, 0, child, *o, 0);
  FORCE = 0;
  if (!e) e = Decide(*o);
  return e ? e : "ACCEPTED";
}

// Usage: signature_attacks, or signature_attacks N CHECK... for one attack with checks deleted.
// The 512 constraints of Al1 are checks 0 to 511 of the step, and "Al1" deletes them all.
int main(int argc, char** argv) {
  for (int i = 2; i < argc; i++)
    if (!strcmp(argv[i], "Al1")) DRG[0] = S_SIG, DRG[1] = 0, DRG[2] = 511;
    else DX[ND_][0] = S_SIG, DX[ND_++][1] = atoi(argv[i]);
  MEMO = 8;
  ::init();
  victim = acct(1), thief = acct(2), two_of_three = acct(3, 2, 3), three_of_three = acct(4, 3, 3);
  Led ledger;
  P = plan(ledger, {}, {{&thief, 0, 0}, {&thief, 0, 0}, {&thief, 0, 0}}, {&thief}, 20, 20, 0);
  int rejected = 0, reopened = 0, total = 0;
  for (size_t n = 0; n < attacks.size(); n++) try {
    if (argc > 1 && n != atoi(argv[1])) continue;
    total += strncmp(attacks[n].name, "control", 7) != 0;
    Fr frame;
    child = 0, counter = n << 32;
    Sw& s = attacks[n].build();
    const char* first_run = verdict(s);
    if (argc > 1) return puts(first_run), 0;
    std::string checks;
    bool a1 = false;
    for (int k : mk::FS_)
      if (k < 512) a1 = true;
      else checks += " " + std::to_string(k);
    if (a1) checks = " Al1" + checks;
    printf("%-46s %s", attacks[n].name, first_run);
    rejected += !strcmp(first_run, "forced object rejected");
    if (checks.size()) {
      char line[100] = "no output\n";
      FILE* f = again(std::to_string(n) + checks);
      fgets(line, sizeof line, f);
      pclose(f);
      line[strlen(line) - 1] = 0;
      printf("; without%s: %s", checks.c_str(), line);
      reopened += !strcmp(line, "ACCEPTED");
    }
    puts("");
    fflush(stdout);
  } catch (Err& e) {
    printf("%-46s FAILED: %s\n", attacks[n].name, e.e);
  }
  printf("%d false statements, %d rejected, %d accepted once their checks are deleted\n", total,
         rejected, reopened);
  return rejected != total;
}
