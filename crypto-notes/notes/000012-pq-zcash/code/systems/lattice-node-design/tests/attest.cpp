// Attestations (the call ATTEST of Appendix A, Section 9) on the ordinary steps.
// Proves PAYER and ADDR, checks them as final proofs, and tries forgeries. A forced forgery is run
// again in a new process whose circuit lacks the checks that it violates.
// The subject of ADDR is the address's word pk, in place of a fingerprint, and U = j_1 = 0.
// Usage: attest REPS, or attest -N STEP CHECK... for forgery N with those checks deleted.
#include "driver.h"
#include "again.h"
#include <unistd.h>

// G(nu, ...) of the specification: a field element from BLAKE2b under one tag.
static F expand(const char* tag, const By& input, u64 index) {
  By b = input;
  pb(b, &index, 8);
  return id2f(b2(tag, b.data(), b.size()));
}

enum Kind { PAYER, ADDR };

// What prover and verifier share: the kind, its subject, the verifier's nonce and a text.
struct Statement {
  Kind kind;
  By subject;
  Id nonce;
  std::string text;

  // The input of G(nu, subject, text).
  By context() const {
    By b;
    pb(b, &nonce, 32);
    pc(b, subject.size());
    pb(b, subject.data(), subject.size());
    pc(b, text.size());
    pb(b, text.data(), text.size());
    return b;
  }
  // m', which stands in for the sighash.
  F digest(const std::vector<F>& list) const {
    By b;
    pb(b, &BRANCH, 8);
    b.push_back(kind);
    pc(b, subject.size());
    pb(b, subject.data(), subject.size());
    pb(b, &nonce, 32);
    pc(b, list.size());
    for (auto& a : list) pf(b, a);
    pc(b, text.size());
    pb(b, text.data(), text.size());
    return id2f(b2("PQnode-attest", b.data(), b.size()));
  }
};

// The bundle root b' over the pretend list L'.
static F bundle_root(const Statement& s, const std::vector<F>& list, i64 vbal) {
  return Hn(G_BD, {s.digest(list), Dof(list.data(), list.size()), fi(vbal), fu(list.size())});
}

static const char* check_final(const By& proof, const F& anchor, const std::vector<F>& roots) {
  static F set[8192];
  expect(roots, set);
  F header[16] = {fu(T_STAMP), anchor};
  return chk_(proof, header, set);
}

// The closing step: signs m' under a full mask, opens every position of the list, and
// adds b' (and the fee root, if fee is given) to the roots of the child. It is released.
static O* close_attest(const char* label, const Statement& s, const std::vector<WOp>& openings,
                       i64 vbal, Acct& signer, O* actions, const WFe* fee) {
  std::vector<F> list;
  for (auto& q : openings) list.push_back(aof(q));
  F m = s.digest(list), mask = fu((1u << list.size()) - 1);
  Sw& p = sigw(label, signer, msgof(m, mask, F0, F0), 0, 0, 0);
  auto& w = wv<WSJ>(p);
  w.jn = F1;
  w.p.m = m;
  w.p.mask = mask;
  for (int i = 0; i < 24; i++) w.p.q[i].x[0] = fu(i + 1);  // idle hash calls differ
  for (size_t i = 0; i < openings.size(); i++) w.p.q[i] = openings[i];
  std::vector<F> roots = {bundle_root(s, list, vbal)};
  if (actions) w.p.fl[0] = F1, roots.push_back(HD(*actions)[AC_R]);
  if (fee) {
    w.f = *fee, w.ff = w.p.fl[4] = F1;
    roots.push_back(Hn(G_FEE, {list.back(), F0, cmof(noteF(*fee)), F0}));
  }
  static F set[8192];
  expect(roots, set);
  p.s3 = set;
  return go(label, p, actions, 0, 1);
}

// ---- PAYER

struct PayerProof {
  std::vector<F> list;
  By proof;
};

static PayerProof prove_payer(const char* label, const Statement& s, const WOp& line, Acct& signer) {
  WOp spend = {{rnd(), F0, signer.ak, line.x[3]}, {F1, F0, F0}};  // equal value, id = 0
  WOp fee = {{rnd(), F0, signer.ak, F0}, {F0, F0, F1}};           // empty fee slot, id = 0
  O* o = close_attest(label, s, {line, spend, fee}, 0, signer, 0, 0);
  return {{aof(line), aof(spend), aof(fee)}, sealed(label ? "PAYER: final proof" : 0, *o)};
}

static const char* verify_payer(const Statement& s, const F& mined, const PayerProof& p) {
  if (p.list.size() != 3 || p.list[0] != mined) return "list";
  return check_final(p.proof, F0, {bundle_root(s, p.list, 0)});
}

// ---- ADDR

// The pretend note of value 1 at the address pk, and the anchor that holds only this note.
struct Pretend {
  F rcm, psi, cm, words[8], anchor, chunk[8192];
  WPath path;
  void init(const Statement& s, const F& pk) {
    By c = s.context();
    rcm = expand("PQnode-attNote", c, 0);
    psi = expand("PQnode-attNote", c, 1);
    cm = cmof({rcm, pk, F1, psi});
    expect({cm}, chunk);
    By n(s.nonce.begin(), s.nonce.end());
    for (int i = 0; i < 8; i++) words[i] = expand("PQnode-attAnc", n, i);
    words[1] = F0;                                        // k = j_1 = 0
    words[5] = ctree({nameof(chunk, 0)}, 0, &path);       // r_k
    anchor = Hn(G_EP, words, 8);
  }
};

struct AddrProof {
  F a, tg0, tg1, a_fee, cm_fee;
  By proof;
};

static const char* verify_addr(const Statement& s, const F& pk, const AddrProof& p, bool fee_root) {
  static Pretend t;
  t.init(s, pk);
  std::vector<F> roots = {dgof(p.a, p.tg0, p.tg1, 0), bundle_root(s, {p.a, p.a_fee}, 1)};
  if (fee_root) roots.push_back(Hn(G_FEE, {p.a_fee, F0, p.cm_fee, F0}));
  return check_final(p.proof, t.anchor, roots);
}

// One action step whose first root word takes the new root number slot (1 spend, 2 output).
static Sw& action_step(int id, int slot) {
  Sw& p = S_(id);
  auto& w = wv<WAct>(p);
  for (int i = 0; i < 3; i++) w.o[i].th = fu(i);
  w.pl[0][slot] = F1;
  return p;
}

// The holder spends the pretend note at pk, which it opens with its keys and the blinder bl.
static AddrProof prove_addr(const char* label, const Statement& s, const F& pk, Acct& holder, const F& bl) {
  static Pretend t;
  t.init(s, pk);
  WSp spend = {t.rcm, holder.nk, holder.ak, bl, F1, t.psi, rnd(), F0};
  WFe fee = {rnd(), holder.ak, rnd(), pk, F0, F0, F0, F0};
  Sw& p = action_step(S_ACT1, 1);
  auto& w = wv<WAct>(p);
  w.s = spend;
  memcpy(w.bk, t.words, 256);
  w.n[0].r[1] = F1;
  w.n[0].p = t.path;
  p.s3 = t.chunk;
  O* actions = go(label ? "ADDR: Act1" : 0, p, 0, 0);
  O* o = close_attest(label, s, {opS(spend, 0), opF(fee)}, 1, holder, actions, &fee);
  F mk = mkof(spend, 0);
  return {aof(opS(spend, 0)), nfof(mk, 0), nfof(mk, 1), aof(opF(fee)), cmof(noteF(fee)),
          sealed(label ? "ADDR: final proof" : 0, *o)};
}

// The forgery: an output of value 0 under the pretend anchor, and a fee slot with w = -1,
// so that the balance is -0 - (-1) = 1. The forger signs with its own key.
static AddrProof forge_addr(const Statement& s, const F& pk, Acct& forger, bool prove_fee) {
  static Pretend t;
  t.init(s, pk);
  WOu out = {forger.ak, rnd(), rnd(), F0, rnd()};
  WFe fee = {rnd(), forger.ak, rnd(), rnd(), F0, -F1, F0, F0};
  Sw& p = action_step(S_ACTOUT, 2);
  auto& w = wv<WAct>(p);
  w.o[0] = out;
  w.prev = t.anchor;
  O* actions = go(0, p, 0, 0);
  O* o = close_attest(0, s, {opO(out), opF(fee)}, 1, forger, actions, prove_fee ? &fee : 0);
  Nt n = noteO(out);
  return {aof(opO(out)), cmof(n), n.psi, aof(opF(fee)), cmof(noteF(fee)), sealed(0, *o)};
}

template <class G>
static void report(const char* what, G run) {
  Fr frame;
  const char* e;
  try {
    e = run();
  } catch (Err& x) {
    e = x.e;
  }
  printf("  %-62s %s\n", what, e ? e : "ACCEPTED");
}

// Forgery number n, proved by force. With only set, the process runs that forgery alone.
static int only;
template <class G>
static void forced(int n, const char* what, G run) {
  if (only && only != n) return;
  FORCE = 1;
  report(what, run);
  FORCE = 0;
  fflush(stdout);
  if (only) _exit(0);
  std::string checks;
  for (int k : mk::FS_) checks += " " + std::to_string(k);
  std::string step = std::to_string(mk::C.p->id);
  char line[200] = "no output\n";
  FILE* f = again("-" + std::to_string(n) + " " + step + checks);
  while (fgets(line, sizeof line, f)) {}
  pclose(f);
  printf("    %-60s %s", ("without" + checks + " of step " + step).c_str(), strrchr(line, ' ') + 1);
}

template <class G>
static void time_check(const char* label, G check) {
  for (int r = 0; r < REPS; r++) {
    double t = now();
    check();
    rec(label, now() - t);
  }
}

int main(int argc, char** argv) try {
  REPS = argc > 1 ? atoi(argv[1]) : 1;
  if (REPS < 0) only = -REPS, REPS = 1;
  for (int i = 3; i < argc; i++) DX[ND_][0] = atoi(argv[2]), DX[ND_++][1] = atoi(argv[i]);
  init();
  Acct alice = acct(1), eve = acct(2);
  Id nonce = b2("test nonce", "1", 1), other = b2("test nonce", "2", 1);

  puts("PAYER");
  {
    // Alice's payment line, as it stands in a mined transaction.
    WOu line = {alice.ak, rnd(), rnd(), fu(1100), rnd()};
    F mined = aof(opO(line));
    Statement s = {PAYER, {}, nonce, "invoice 17"};
    Id txid = b2("test txid", "", 0);
    pb(s.subject, &txid, 32);
    s.subject.push_back(2);
    pf(s.subject, mined);
    int n0 = NODES;
    TSUM = 0;
    PayerProof p = prove_payer("PAYER: Sig+Join + release", s, opO(line), alice);
    rec("PAYER: all steps", TSUM);
    printf("  %d steps, final proof of %zu B\n", NODES - n0, p.proof.size());
    report("honest", [&] { return verify_payer(s, mined, p); });
    time_check("PAYER: check", [&] { verify_payer(s, mined, p); });
    Statement u = s;
    u.nonce = other;
    report("replayed under another nonce", [&] { return verify_payer(u, mined, p); });
    u = s;
    u.text = "invoice 18";
    report("shown with another text", [&] { return verify_payer(u, mined, p); });
    report("shown for another mined position", [&] { return verify_payer(s, mined + F1, p); });
    forced(1, "another account signs, knowing the opening (forced)",
           [&] { return verify_payer(s, mined, prove_payer(0, s, opO(line), eve)); });
  }

  puts("ADDR");
  {
    F bl = rnd(), pk = pkof_(alice.ak, alice.nk, bl);
    Statement s = {ADDR, {}, nonce, "this is my address"};
    pf(s.subject, pk);
    int n0 = NODES;
    TSUM = 0;
    AddrProof p = prove_addr("ADDR: Sig+Join + release", s, pk, alice, bl);
    rec("ADDR: all steps", TSUM);
    printf("  %d steps, final proof of %zu B\n", NODES - n0, p.proof.size());
    report("honest", [&] { return verify_addr(s, pk, p, 1); });
    time_check("ADDR: check", [&] { verify_addr(s, pk, p, 1); });
    Statement u = s;
    u.nonce = other;
    report("replayed under another nonce", [&] { return verify_addr(u, pk, p, 1); });
    u = s;
    u.subject.clear();
    pf(u.subject, pk + F1);
    report("shown for another address", [&] { return verify_addr(u, pk + F1, p, 1); });
    forced(2, "another account spends the note, knowing the blinder (forced)",
           [&] { return verify_addr(s, pk, prove_addr(0, s, pk, eve, bl), 1); });
    forced(3, "forgery with w = -1, fee root proved (forced)",
           [&] { return verify_addr(s, pk, forge_addr(s, pk, eve, 1), 1); });
    AddrProof f = forge_addr(s, pk, eve, 0);
    report("forgery with w = -1, fee root left out", [&] { return verify_addr(s, pk, f, 1); });
    report("the same, verifier does not ask for the fee root", [&] { return verify_addr(s, pk, f, 0); });
  }
  table();
  fflush(stdout);
  _exit(0);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
