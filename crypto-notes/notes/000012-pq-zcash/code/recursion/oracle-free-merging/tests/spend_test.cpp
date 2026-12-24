// spend_test.cpp: the constraints of the spend against the relation in plain terms, and their sizes against Assumption P.
#include <functional>
#include <random>
#include <string>
#include "../src/ledger.h"
static std::mt19937_64 rng(1);
static Word fresh() { Word w; for (auto& b : w) b = rng(); return w; }
static int failures;
static void expect(bool ok, const char* what) { if (!ok) failures++, printf("FAILED %s\n", what); if (!ok && getenv("STOP")) exit(1); }
constexpr int TOP = 64 * 3 * 5 * 31 * 17 * 8 - 1;      // the last bit, for every length in use
static const int BITS[] = {0, 300, 500, 511, 700, 1020, 1024, 1033, 1060, 1080, 1599};
struct Case { const char* name; SpendStatement x; SpendWitness w; };
struct Verdict { const char* plain; bool circuit, ports; };
static Verdict judge(const SpendStatement& x, const SpendWitness& w) {
  u8 p[3][64], q[3][64]; Assignment a; u64 pub[SpendStatement::P_COUNT]; x.public_words(pub);
  const char* plain = spend_holds(x, w, p); spend_assign(x, w, a, q);
  return {plain, first_broken(spend_relation(), a, q, pub) < 0, !memcmp(p, q, sizeof p)};
}
int main() {
  base_init(); const Relation& rel = spend_relation();
  size_t terms = 0, bits = 0; bool whole = true;
  for (auto& g : rel.glue) { int n = 0; for (auto& t : g) { terms++; n = std::max(n, t.at + t.n); if (t.kind == Term::IN) whole &= !t.spread && !((t.lo | t.n | t.at) & 63); } bits += n; }
  printf("calls %d lanes %d ports %d equations %zu terms %zu equation bits at most %zu\n", rel.calls, 12 * rel.calls / 4, rel.ports, rel.glue.size(), terms, bits);
  expect(whole, "inputs are read by whole lanes");

  // honest witnesses of every shape, on a chain of three epochs
  Device d[4]; for (auto& x : d) x.seed = fresh();
  Account solo = d[0].solo(), shared{2, {d[1].member(), d[2].member(), d[3].member()}, fresh()}; Ledger chain; std::vector<Note> notes[3][2];
  auto fund = [&](int e) { Block b; u64 h = chain.height(); std::vector<Note> v;
    for (int i = 0; i < 8; i++) { Note x; x.j = i / 2; x.pk = (i & 1 ? shared : solo).address(x.j); x.rcm = fresh(); x.psi = mint_nonce(h, i); x.v = 1000000 + i; x.index = h << LEAF_BITS | i;
      b.mints.push_back({x.kappa(), x.v}); notes[e][i & 1].push_back(x); }
    chain.add(b); };
  std::vector<Case> cases;
  auto version = [&](const char* name, bool two, std::vector<Note> in, u64 withdraw = 0) { Tx t; SpendWitness w;
    Plan p = plan_payment(two ? shared : solo, in, d[3].solo().address(5), 777, 500, 9, fresh(), two ? std::vector<int>{0, 2} : std::vector<int>{0}, withdraw);
    expect(make_version(chain, p, chain.height(), 100, t, w), name); cases.push_back({name, t.statement(), w}); return t; };
  fund(0); version("epoch 0", false, {notes[0][0][0], notes[0][0][1]});
  { Block b; b.txs = {version("spent in epoch 0", false, {notes[0][0][3]})}; b.anchor = {chain.height()}; chain.add(b); }
  chain.skip(EPOCH + LAG); fund(1);
  version("two inputs, one read each", false, {notes[0][0][0], notes[0][0][1]}); version("two seats, one read", true, {notes[1][1][0], notes[0][1][1]}, 5000);
  chain.skip(EPOCH); fund(2);
  version("one input, two reads", true, {notes[0][1][0]}); version("old and new input", false, {notes[2][0][0], notes[0][0][1]});
  { Case c = cases.back(); c.name = "deposit"; auto &x = c.x; auto& w = c.w;      // no spend: the ground is a transparent input
    x.has_u = w.by_u = true; x.u = w.g = H(H_LANE, {fresh()}); x.n = 1; x.vbal = -(int64_t)(w.w + 40); memset(x.pair, 0, sizeof x.pair); w.deep = false;
    Word avk = solo.avk(), rho = H(H_RHO, {w.tau, w.g}), ak[3];
    for (int i = 0; i < 3; i++) { auto& p = w.pos[i]; p.spend = p.ground = false; p.v = i ? 0 : 40; p.psi = H(H_PAD, {rho, p.s}); ak[i] = H(H_AK, {avk, p.beta}); }
    for (auto& q : w.read) q = {}, q.hi = all_ones(), q.index = u64(x.epoch - 1) << GAP_BITS;
    x.pair[0][0] = commitment(w.pos[0].kappa, w.pos[0].psi, 40); x.pair[0][1] = w.pos[0].psi;
    x.descriptor = H(H_CELL, {H(H_RK, {w.gamma, ak[0], ak[1], ak[2]}), H(H_LINK, {H(H_ACTS, {H(H_OUTPUT, {w.pos[0].theta, x.pair[0][0]}), {}, {}, H(H_FEE, {w.kappa_change, limbs(w.w, w.fee_cap)})}), rho}, w.last_epoch)});
    x.change = commitment(w.kappa_change, x.descriptor, w.left); cases.push_back(c); }
  for (auto& c : cases) { Verdict v = judge(c.x, c.w); expect(!v.plain && v.circuit && v.ports, c.name); }
  printf("honest witnesses %zu: relation and constraints hold, with equal ports\n", cases.size());

  // Bits that meet all equations must spell a witness. A site is needed if one of its equations alone refuses bits that spell none.
  // From such bits the error is pushed on into the spare bits that the equation reads
  std::vector<int> needed(rel.site.back() + 1), visits = needed; std::vector<int> pushed; long weighed = 0, passed = 0;
  std::function<void(const SpendStatement&, const Assignment&, u8 (*)[64])> weigh = [&](const SpendStatement& x, const Assignment& a, u8 (*q)[64]) {
    u64 pub[SpendStatement::P_COUNT]; x.public_words(pub); std::vector<State> out(a.in); for (auto& s : out) kp(s.lane);
    int n = 0, e = 0; for (size_t i = 0; i < rel.glue.size() && n < 2; i++) if (!evaluate(rel.glue[i], a, out.data(), q, pub).zero()) n++, e = i;
    weighed++; if (n > 1 || (n && (visits[rel.site[e]] >= 12 || pushed.size() > 3 || std::count(pushed.begin(), pushed.end(), e)))) return;
    u8 p[3][64]; bool valid = !spend_holds(x, spend_read(x, a), p) && !memcmp(p, q, sizeof p);
    if (!n) { passed++; expect(valid, "bits that pass give a witness"); }
    if (!n || valid) return;
    needed[rel.site[e]] = 1; visits[rel.site[e]] += pushed.empty(); pushed.push_back(e); Bits512 error = evaluate(rel.glue[e], a, out.data(), q, pub);
    if (rel.site[e]) for (const Term& t : rel.glue[e]) if (t.kind == Term::SPARE && !t.spread) for (int factor : {SPARE_A, SPARE_B}) { Assignment b = a;
      for (int i = 0; i < t.n; i++) if (error.bit(t.at + i)) { auto& w = b.spare[t.call][(t.lo + i) >> 6]; u64 m = 1ULL << ((t.lo + i) & 63);
        w[t.part == SPARE_PRODUCT ? factor : t.part] ^= m; w[SPARE_PRODUCT] = w[SPARE_A] & w[SPARE_B]; }
      weigh(x, b, q); }
    pushed.pop_back(); };

  // altered witnesses and statements: both give the same verdict. The reading of the bits stands in for the witness where it has bits that no call holds
  std::map<std::string, int> labels; int tried = 0, kept = 0;
  auto compare = [&](const SpendStatement& x, const SpendWitness& w) { if (!x.sane()) return;
    u8 p[3][64], q[3][64]; Assignment a; u64 pub[SpendStatement::P_COUNT]; x.public_words(pub); spend_assign(x, w, a, q);
    bool circuit = first_broken(rel, a, q, pub) < 0; const char* plain = spend_holds(x, w, p); tried++; weigh(x, a, q);
    if (!plain) expect(circuit && !memcmp(p, q, sizeof p), "a witness extends to bits"), kept++; else labels[plain]++;
    if (circuit) expect(!spend_holds(x, spend_read(x, a), p) && !memcmp(p, q, sizeof p), "bits give a witness"); };
  for (auto& c : cases) {
    std::vector<Word*> words; std::vector<std::pair<u64*, int>> numbers; std::vector<bool*> flags; SpendWitness w; SpendStatement x;
    for (auto& p : w.pos) { for (Word* y : {&p.beta, &p.nk, &p.rcm, &p.kappa, &p.psi, &p.s, &p.theta}) words.push_back(y); for (auto& y : p.path) words.push_back(&y);
      numbers.push_back({&p.v, 64}); numbers.push_back({&p.index, NOTE_STEPS}); flags.push_back(&p.spend); flags.push_back(&p.ground); }
    for (auto& q : w.read) { for (Word* y : {&q.mk, &q.lo, &q.hi}) words.push_back(y); for (auto& y : q.path) words.push_back(&y); numbers.push_back({&q.index, READ_STEPS}); flags.push_back(&q.live); }
    for (auto& s : w.seat) { for (Word* y : {&s.alpha, &s.key, &s.uw}) words.push_back(y); for (auto& y : s.path) words.push_back(&y); numbers.push_back({&s.index, KEY_STEPS}); }
    for (Word* y : {&w.root, &w.vr, &w.gamma, &w.tau, &w.g, &w.kappa_change, &w.rt, &w.hist, &w.span, &x.u, &x.descriptor, &x.change}) words.push_back(y);
    for (auto& p : x.pair) words.push_back(p), words.push_back(p + 1);
    for (u64* y : {&w.w, &w.fee_cap, &w.left, &x.fee, (u64*)&x.vbal}) numbers.push_back({y, 64});
    numbers.push_back({&w.last_epoch, 24});
    for (bool* y : {&w.deep, &w.by_u, &w.two, &x.has_u}) flags.push_back(y);
    auto alter = [&](auto f) { w = c.w; x = c.x; f(); compare(x, w); };
    for (Word* y : words) for (int k = 0; k < 3; k++) alter([&] { (*y)[k ? rng() % DIGEST : DIGEST - 1] ^= 1 << rng() % 8; });
    for (auto y : numbers) { for (int k = 0; k < y.second; k++) alter([&] { *y.first ^= 1ULL << k; }); for (int k : {-1, 1}) alter([&] { *y.first = y.second < 64 ? low(*y.first + k, y.second) : *y.first + k; }); }
    for (bool* y : flags) for (bool* z : flags) alter([&] { *y ^= 1; if (y != z) *z ^= 1; });
    for (int m = 0; m < 64; m++) for (int k = 0; k < 2; k++) alter([&] { w.read[0].serves = m & 7; w.read[1].serves = m >> 3; w.deep = k; });
    for (int n = 1; n <= 3; n++) alter([&] { x.n = n; });
    for (int k : {-1, 1}) alter([&] { x.epoch += k; });
    alter([&] { w.seat[1] = w.seat[0]; }); alter([&] { std::swap(w.seat[0], w.seat[1]); }); alter([&] { std::swap(w.read[0], w.read[1]); });
    alter([&] { w.read[0].lo = H(H_NF, {w.read[0].mk}, low(x.epoch - 1, EPOCH_BITS)); }); alter([&] { w.read[1].hi = H(H_NF, {w.read[1].mk}, low(x.epoch - 1 - w.deep, EPOCH_BITS)); });
  }
  printf("altered cases %d, still valid %d, refused by label:", tried, kept); for (auto& l : labels) printf(" %s %d", l.first.c_str(), l.second); printf("\n");

  // Cheats that repair all that depends on the lie: each breaks one check, and the constraints refuse it
  std::vector<Case> cheats;
  { auto cheat = [&](const char* label, int from, auto f) { Case c = cases[from]; auto &x = c.x; auto& w = c.w; f(x, w);
      Word avk = policy(1 + w.two, w.root, w.vr), rho = H(H_RHO, {w.tau, w.g}), ak[3], al[3] = {};
      for (int i = 0; i < 3; i++) { auto& p = w.pos[i]; ak[i] = H(H_AK, {avk, p.beta}); if (i >= x.n) continue; Word cm = commitment(p.kappa, p.psi, p.v), mk = H(H_MK, {p.nk, ak[i], p.rcm, p.psi});
        al[i] = H(p.spend ? H_SPEND : H_OUTPUT, {p.theta, cm}); for (int k = 0; k < 2; k++) x.pair[i][k] = p.spend ? H(H_NF, {mk}, x.epoch + k) : k ? p.psi : cm; }
      x.descriptor = H(H_CELL, {H(H_RK, {w.gamma, ak[0], ak[1], ak[2]}), H(H_LINK, {H(H_ACTS, {al[0], al[1], al[2], H(H_FEE, {w.kappa_change, limbs(w.w, w.fee_cap)})}), rho}, w.last_epoch)});
      x.change = commitment(w.kappa_change, x.descriptor, w.left);
      cheats.push_back(c); Verdict v = judge(x, w); expect(v.plain && !strcmp(v.plain, label) && !v.circuit, label); printf(" %s", label); };
    typedef SpendStatement X; typedef SpendWitness W; printf("repaired cheats refused:");
    cheat("balance", 2, [](X&, W& w) { w.pos[2].v++; }); cheat("balance", 2, [](X&, W& w) { w.w++, w.left++; });
    cheat("rng", 2, [](X&, W& w) { w.pos[2].v += 1ULL << 51; w.w -= 1ULL << 51; w.left -= 1ULL << 51; });
    cheat("wmax", 2, [](X&, W& w) { w.fee_cap = 1ULL << 51; }); cheat("fee", 2, [](X& x, W& w) { x.fee = w.fee_cap + 1; w.left = w.w - x.fee; });
    cheat("capw", 2, [](X&, W& w) { w.fee_cap = w.w + 1; }); cheat("cmF", 2, [](X&, W& w) { w.left++; }); cheat("cmF", 2, [](X&, W& w) { w.left ^= 1; }); cheat("cmF", 3, [](X&, W& w) { w.left ^= 1; }); cheat("x1", 2, [](X& x, W& w) { w.last_epoch = x.epoch - 1; });
    cheat("own", 2, [](X&, W& w) { w.pos[1].nk[0] ^= 1; w.read[1].serves = 0; }); cheat("path", 0, [](X&, W& w) { w.pos[1].v++, w.w++, w.left++; });
    cheat("pad", 2, [](X&, W& w) { w.pos[2].psi[0] ^= 1; }); cheat("rho", 2, [](X&, W& w) { w.pos[0].ground = false; }); cheat("clrU", 2, [](X&, W& w) { w.pos[0].ground = false; w.by_u = true; });
    cheat("cover", 2, [](X&, W& w) { w.read[1].serves = 0; }); cheat("cover", 4, [](X&, W& w) { w.deep = false; w.read[1] = w.read[0]; });
    cheat("gapMk", 2, [](X&, W& w) { w.read[1] = w.read[0]; w.read[1].serves = 2; }); cheat("gapMk", 2, [](X&, W& w) { w.read[1].live = false; });
    cheat("gapIn", 2, [](X&, W& w) { w.read[0].lo = {}; w.read[0].hi = all_ones(); w.read[0].hi[0]--; });
    cheat("cover", 4, [](X&, W& w) { w.read[0].serves = 0; }); cheat("cover", 4, [](X&, W& w) { w.read[1].serves = 0; }); cheat("gapAt", 4, [](X&, W& w) { w.read[1] = w.read[0]; });
    cheat("on", 2, [](X& x, W& w) { x.n = 1; w.w = w.pos[0].v; w.left = w.w - x.fee; for (int k = 0; k < 2; k++) { Word y = k ? w.pos[1].psi : commitment(w.pos[1].kappa, w.pos[1].psi, w.pos[1].v);
      for (int i = 0; i < 64; i++) x.pair[1][k][i] ^= y[i], x.pair[2][k][i] = 0; } });
    cheat("58", 3, [](X&, W& w) { w.seat[1].key[0] ^= 1; }); cheat("59", 3, [](X&, W& w) { w.seat[1] = w.seat[0]; });
    printf("\n"); }

  // Bits that no witness gives: one place is spoiled, and what depends on it follows
  {
    // The free words and the statement are fitted to the hashes. One input, two reads in epochs 1 and 0, seats 1 and 3
    // edge: the nullifier of read 0 is the low (1) or high (2) end of its gap
    auto fit = [&](Case c, int place, int how, int edge = 0) { auto &x = c.x; auto& w = c.w; Assignment a; u8 q[3][64];
      for (bool moved = true; moved;) { if (edge) (edge == 1 ? w.read[0].lo : w.read[0].hi) = H(H_NF, {w.read[0].mk}, x.epoch - 1);
        spend_assign(x, w, a, q, place, how); moved = false;
        auto set = [&](Word& y, int call) { State s = a.in[call]; kp(s.lane); Word d{}; memcpy(d.data(), s.lane, DIGEST); moved |= d != y; y = d; };
        enum { POS = 5, PER = 11 + NOTE_STEPS, READ = POS + 3 * PER, FEE = READ + 2 * (2 + READ_STEPS), SEAT = FEE + 8 };
        for (int k = 0; k < 2; k++) { if (w.seat[0].index != w.seat[1].index) set(w.seat[k].path[1], SEAT + 5 * !k + 2);
          set(w.read[k].mk, POS + 7), set(w.read[k].path[GAP_BITS], READ + (2 + READ_STEPS) * !k + 1 + GAP_BITS); }
        set(w.root, SEAT + 4); set(w.pos[0].kappa, POS + 3); set(w.g, POS + 4); set(w.rt, POS + PER - 1); set(w.hist, FEE - 1);
        for (int i = 1; i < 3; i++) set(w.pos[i].psi, POS + PER * i + 5);
        set(x.pair[0][0], POS + 8); set(x.pair[0][1], POS + 9); set(x.pair[1][0], POS + PER + 4); x.pair[1][1] = w.pos[1].psi; set(x.descriptor, FEE + 6); set(x.change, FEE + 7); }
      weigh(x, a, q); return c; };
    Case one = cases[4]; for (auto& r : one.w.read) r.lo = {}, r.hi = all_ones(), r.index |= 3;
    one.w.seat[0].index = 1; one.w.seat[1].index = 3;
    // False in one check each: [cover] with both reads, [cover] with the second alone, and (59)
    Case old = one, far = one, twice = one; old.x.epoch = 4; for (int r = 0; r < 2; r++) old.w.read[r].index = u64(3 - r) << GAP_BITS;
    far.x.epoch = 3; far.w.read[0].live = far.w.read[0].serves = 0; for (int r = 0; r < 2; r++) far.w.read[r].index = u64(2 - r) << GAP_BITS;
    twice.w.seat[0].index = 4; twice.w.seat[1] = twice.w.seat[0];
    for (Case* c : {&one, &old, &far, &twice}) *c = fit(*c, -1, 0);
    Case edge[3] = {one, fit(one, -1, 0, 1), fit(one, -1, 0, 2)}; visits.assign(visits.size(), 0);
    Assignment a; u8 q[3][64]; int places = spend_assign(one.x, one.w, a, q);
    for (int k = 0; k < places; k++) { for (int how : BITS) fit(one, k, how);
      fit(old, k, 1); fit(far, k, 0); fit(twice, k, TOP);
      for (int e : {1, 2}) for (int how : {-1, 600, 601, 1040, 1041, 1200, 1201, TOP}) fit(edge[e], k, how, e); }
    { Case c = one; c.x.vbal = -MAX_VALUE; c.x.fee = c.w.fee_cap = MAX_VALUE; c.w.left = c.w.w; c.w.w += MAX_VALUE; fit(c, -1, 0); }      // only [wmax] fails
    for (auto& c : cheats) for (int k = -1; k < places; k++) for (int how : {-1, 0, TOP}) spend_assign(c.x, c.w, a, q, k, how), weigh(c.x, a, q);
    for (int k = 0; k < 3; k++) { spend_assign(cases[4].x, cases[4].w, a, q); q[k][9] ^= 1; weigh(cases[4].x, a, q); }
    int n = 0; for (int b : needed) n += b;
    printf("spoiled bits: %ld tried, %ld pass and give a witness; sites of equations shown to be needed: %d of %zu\n", weighed, passed, n, needed.size());
    if (getenv("LIST")) for (size_t e = 0; e < rel.glue.size(); e++) if (!needed[rel.site[e]]) { needed[rel.site[e]] = 1; printf("%zu:", e);
      for (auto& t : rel.glue[e]) printf(" kind %d call %d part %d from %d bits %d at %d;", t.kind, t.call, t.part, t.lo, t.n, t.at); printf("\n"); } }

  // every committed bit flipped alone: what still passes gives a valid witness for the same ports
  for (int from : {3, 4}) { auto& c = cases[from]; u8 q[3][64], p[3][64]; Assignment a; u64 pub[SpendStatement::P_COUNT]; c.x.public_words(pub); spend_assign(c.x, c.w, a, q);
    std::vector<State> out(a.in); for (auto& s : out) kp(s.lane);
    std::vector<std::vector<int>> reads(rel.calls);
    for (size_t e = 0; e < rel.glue.size(); e++) for (auto& t : rel.glue[e]) if (t.kind <= Term::SPARE && (reads[t.call].empty() || reads[t.call].back() != (int)e)) reads[t.call].push_back(e);
    auto holds = [&](int call) { for (int e : reads[call]) if (!evaluate(rel.glue[e], a, out.data(), q, pub).zero()) return false; return true; };
    long in = 0, spare = 0;
    for (int k = 0; k < rel.calls; k++) {
      for (int i = 0; i < 1600; i++) { State keep = out[k]; a.in[k].lane[i >> 6] ^= 1ULL << (i & 63); out[k] = a.in[k]; kp(out[k].lane);
        if (holds(k)) in++, expect(!spend_holds(c.x, spend_read(c.x, a), p) && !memcmp(p, q, sizeof p), "flipped input");
        a.in[k].lane[i >> 6] ^= 1ULL << (i & 63); out[k] = keep; }
      for (int r = 0; r < 12; r++) for (int s = 0; s < SPARES; s++) for (int i = 0; i < 64; i++) { auto& w = a.spare[k][r]; w[s] ^= 1ULL << i;
        if ((w[SPARE_A] & w[SPARE_B]) == w[SPARE_PRODUCT] && holds(k) && ++spare % 997 == 0) expect(!spend_holds(c.x, spend_read(c.x, a), p) && !memcmp(p, q, sizeof p), "flipped spare");
        w[s] ^= 1ULL << i; }
    }
    printf("%s: flips that pass, of %d input bits %ld, of %d spare bits %ld (unused places)\n", c.name, 1600 * rel.calls, in, 3840 * rel.calls, spare); }
  printf("failures %d\n", failures); return failures != 0;
}
