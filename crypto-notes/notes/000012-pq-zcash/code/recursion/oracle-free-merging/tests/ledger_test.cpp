// ledger_test.cpp: bytes, rules, anchors, devices and the age at which notes freeze. A proof counts as passed exactly if its relation holds.
#include <random>
#include "../src/ledger.h"
static std::mt19937_64 rng(2);
static Word fresh() { Word w; for (auto& b : w) b = rng(); return w; }
static int failures, cases;
static void expect(bool ok, const char* what) { cases++; if (!ok) failures++, printf("FAILED %s\n", what); if (!ok && getenv("STOP")) exit(1); }
static bool same(const char* a, const char* b) { return a == b || (a && b && !strcmp(a, b)); }
struct Payment { Plan plan; Tx tx; SpendWitness w; u64 anchor; };
static Device device[4]; static Account solo, shared;
static std::vector<Note> fund(Ledger& chain, const Account& a, int n) {
  Block b; std::vector<Note> v; u64 h = chain.height();
  for (int i = 0; i < n; i++) { Note x; x.j = i % 5; x.pk = a.address(x.j); x.rcm = fresh(); x.psi = mint_nonce(h, i); x.v = 100000 + i; x.index = h << LEAF_BITS | i; v.push_back(x); b.mints.push_back({x.kappa(), x.v}); }
  expect(!chain.test(b), "mints"); chain.add(b); return v;
}
static std::optional<Payment> pay(const Ledger& chain, const Account& a, std::vector<Note> in, u64 length, u64 withdraw = 0) {
  Payment p{plan_payment(a, in, device[3].solo().address(1), 50, 30, 99, fresh(), a.t == 2 ? std::vector<int>{0, 1} : std::vector<int>{0}, withdraw), {}, {}, length};
  if (!make_version(chain, p.plan, length, 10, p.tx, p.w)) return {};
  return p;
}
static bool proved(const Ledger& chain, const Payment& p) { u8 ports[3][64]; return !spend_holds(p.tx.statement(), p.w, ports) && !memcmp(ports[0], chain.anchor(p.anchor).data(), 64); }
static Block block(std::initializer_list<const Payment*> l) { Block b; for (auto* p : l) b.txs.push_back(p->tx), b.anchor.push_back(p->anchor); return b; }
// The oldest epoch's anchors serve best: the least held anchor that contains the notes
static bool spendable(const Ledger& chain, std::vector<Note> in) {
  u64 born = 0; for (auto& x : in) born = std::max(born, (x.index >> LEAF_BITS) + 1);
  u64 h = chain.height(), y = h / EPOCH, from = std::max(born, y > 1 ? (y - 1) * EPOCH + LAG + 1 : 0);
  auto p = pay(chain, solo, in, from); return p && proved(chain, *p) && !chain.test(block({&*p}));
}
int main() {
  base_init(); for (auto& d : device) d.seed = fresh();
  solo = device[0].solo(); shared = {2, {device[1].member(), device[2].member(), device[3].member()}, fresh()};
  Ledger chain; auto mine = fund(chain, solo, 40), ours = fund(chain, shared, 4);

  // bytes
  Payment a = *pay(chain, solo, {mine[0], mine[1]}, 2), b = *pay(chain, shared, {ours[0], ours[1]}, 2), c = *pay(chain, solo, {mine[2]}, 1, 7);
  Bytes s = a.tx.bytes(); printf("body of a payment with two inputs, a payee and change: %zu bytes; with one input %zu\n", s.size(), pay(chain, solo, {mine[3]}, 2)->tx.bytes().size());
  for (auto* p : {&a, &b, &c}) { Bytes x = p->tx.bytes(); Reader r{x.data(), x.data() + x.size()}; auto t = Tx::parse(r); expect(t && r.p == r.end && t->bytes() == x && proved(chain, *p), "round trip"); }
  for (size_t n = 0; n < s.size(); n++) { Reader r{s.data(), s.data() + n}; expect(!Tx::parse(r), "short body"); }
  for (int f : {1, 2, 4}) { Bytes x = s; x[2] = f; x.insert(x.begin() + 15, f > 1 ? DIGEST : 4, 0); Reader r{x.data(), x.data() + x.size()}; expect(!Tx::parse(r), "a field that is flagged is not zero"); }
  for (size_t i = 0; i < 8 * s.size(); i++) { Bytes x = s; x[i / 8] ^= 1 << i % 8; Reader r{x.data(), x.data() + x.size()}; auto t = Tx::parse(r);      // every bit is approved or proved
    if (t && r.p == r.end) { Payment q = a; q.tx = *t; expect(t->bytes() == x && (t->txid() != a.tx.txid() || !proved(chain, q)), "flipped bit"); } }

  // devices: the ports of approvals are those of the spend proof, in either order
  for (auto* p : {&a, &b}) { u8 ports[3][64]; spend_holds(p->tx.statement(), p->w, ports);
    for (int k = 0; k < SEATS; k++) { int seat = p->plan.seat[k]; auto x = seat < 0 ? throwaway(p->plan, k) : device[p == &b ? 1 + seat : 0].approve(p->plan, k);
      expect(x && x->txid == p->tx.txid() && !memcmp(x->port().data(), ports[1 + k], 64), "approval"); } }
  expect(!device[3].approve(b.plan, 0) && !device[1].approve(b.plan, 1), "another member's seat");
  expect(!device[0].approve(a.plan, -1) && !device[0].approve(a.plan, SEATS) && !device[0].approve(a.plan, 1 << 30), "a seat that does not exist");
  { Plan q = a.plan; q.action[2].note.v--; expect(!device[0].approve(q, 0), "dCell"); q.tx.descriptor = q.descriptor(); expect(!device[0].approve(q, 0), "dNet"); }
  { Plan q = a.plan; q.action[2].note.pk[0] ^= 1; expect(!device[0].approve(q, 0), "dCell alone"); q = a.plan; q.tx.branch++; expect(!device[0].approve(q, 0), "a branch that the device does not know"); }
  { Payment q = b; q.w.seat[1] = q.w.seat[0]; expect(!proved(chain, q), "one approval does not fill two seats"); }
  { Tx t; SpendWitness w; chain.skip(3); make_version(chain, a.plan, 5, 30, t, w); expect(t.txid() == a.tx.txid() && t.bytes() != s, "a new version needs no new approval");
    make_version(chain, a.plan, 5, 31, t, w); u8 ports[3][64]; expect(same(spend_holds(t.statement(), w, ports), "fee"), "the fee cap binds"); }

  // rules
  auto rule = [&](const char* label, auto f) { Block x = block({&a, &b}); f(x); expect(same(chain.test(x), label), label ? label : "valid block"); };
  rule(0, [](Block&) {}); rule("mint", [](Block& x) { x.mints = {{{}, MAX_VALUE + 1}}; }); rule("room", [](Block& x) { x.mints.resize(ROOM - 7); });
  rule(0, [](Block& x) { x.mints.resize(ROOM - 8); }); rule("count", [](Block& x) { x.txs[0].n = 0; }); rule("nodup", [](Block& x) { x.txs[0].change = x.txs[0].pair[2][0]; });
  rule("vbal", [](Block& x) { x.txs[0].fee = MAX_VALUE + 1; }); rule("branch", [](Block& x) { x.txs[1].branch++; }); rule("expiry", [](Block& x) { x.txs[1].expiry = 4; });
  rule(0, [](Block& x) { x.txs[1].expiry = 5; }); rule("known", [](Block& x) { x.anchor[0] = 6; }); rule("idx", [](Block& x) { x.txs[0].epoch = 1; });
  rule("clear", [](Block& x) { x.txs[0].vbal = -1; }); rule("p0", [](Block& x) { x.txs[1] = x.txs[0]; }); rule("lnPool", [&](Block& x) { x.txs[0].fee = chain.pool; });
  rule("room", [](Block& x) { x.anchor.pop_back(); }); rule("vbal", [](Block& x) { x.txs[0].vbal = MAX_VALUE + 1; }); rule("vbal", [](Block& x) { x.txs[0].epoch = (1 << EPOCH_BITS) - 1; }); rule("vbal", [](Block& x) { x.txs[0].epoch = ~0u; });
  rule("clear", [](Block& x) { x.txs[0].id[0] = 1; }); rule("clear", [](Block& x) { x.txs[0].vbal = 1; }); rule("clear", [](Block& x) { x.txs[0].clear[0] = 1; });
  rule("issue", [](Block& x) { x.mints = {{{}, SUBSIDY + 21}}; }); rule(0, [](Block& x) { x.mints = {{{}, SUBSIDY + 20}}; });
  u64 pool = chain.pool, h = chain.height(); chain.add(block({&a, &b, &c})); expect(chain.pool == pool - 37, "pool");
  { Note change = change_note(a.plan, 10), paid = a.plan.action[2].note; paid.j = 1; auto i = chain.find(h, change.cm()), j = chain.find(h, paid.cm()); expect(i && j, "outputs are leaves");
    change.index = *i; paid.index = *j; auto x = pay(chain, solo, {change}, h + 1), y = pay(chain, device[3].solo(), {paid}, h + 1);
    y->plan = plan_payment(device[3].solo(), {paid}, solo.address(2), 9, 30, 99, fresh()); make_version(chain, y->plan, h + 1, 10, y->tx, y->w);
    expect(proved(chain, *x) && proved(chain, *y) && !chain.test(block({&*x, &*y})), "change and payment are spent"); }

  // Two versions of epoch 0, the first mined in epoch 1, where it stores its second word; then one of epoch 1; then one that is too old for a newer top
  { Ledger l; auto v = fund(l, solo, 2); Payment x = *pay(l, solo, {v[0]}, 1), y = *pay(l, solo, {v[0]}, 1), z = *pay(l, solo, {v[1]}, 1); l.skip(EPOCH + LAG); Payment u = *pay(l, solo, {v[0]}, l.height());
    expect(u.tx.epoch == 1 && same(l.test(block({&x, &y})), "p1") && same(l.test(block({&x, &u})), "p0") && same(l.test(block({&u, &x})), "p1"), "twice in a block, across epochs");
    l.add(block({&x})); expect(same(l.test(block({&y})), "p1") && same(l.test(block({&u})), "p0"), "twice, across epochs");
    l.skip(2 * EPOCH - 1 - l.height()); z.anchor = l.height(); expect(!l.test(block({&z})), "last height"); l.skip(1); expect(same(l.test(block({&z})), "age"), "age"); }

  // a spent note stays spent, at every anchor and in every epoch; anchors lift within two epochs; old notes freeze
  Ledger late; std::vector<Note> first = fund(late, solo, 8), last; long freeze[2][2] = {}; int again = 0;
  for (u64 step = 64; chain.height() < 5 * EPOCH; chain.skip(step)) {
    for (u64 back : {0, 1, 600, 4096, 7000}) if (back + h < chain.height()) { u64 l = chain.height() - back; auto p = pay(chain, solo, {mine[0]}, l);
      if (p) again++, expect(proved(chain, *p) && chain.test(block({&*p})), "spent twice"); }
    u64 to = chain.height(), from = rng() % to; Local o; bool near = anchor_epoch(from) + 1 >= anchor_epoch(to);
    expect(chain.local(from, to, o) == near && chain.local(to, to, o) && !chain.local(to, from, o), "lift");
  }
  printf("second spends that could be proved and were refused by the rules: %d; words held after five epochs %zu\n", again, chain.held_words());
  late.skip(EPOCH - 2); last = fund(late, solo, 8);
  for (; late.height() < 6 * EPOCH; late.skip(late.height() % EPOCH > EPOCH - 4 || late.height() % EPOCH < 4 ? 1 : std::min<u64>(256, EPOCH - 3 - late.height() % EPOCH)))
    for (int k = 0; k < 2; k++) for (int n = 1; n <= 2; n++) { auto& v = k ? last : first;
      if (!freeze[k][n - 1] && !spendable(late, {v.begin(), v.begin() + n})) freeze[k][n - 1] = late.height() - (v[0].index >> LEAF_BITS); }
  for (int n = 1; n <= 2; n++) printf("inputs %d: frozen at age %.1f to %.1f days\n", n, freeze[1][n - 1] * 75 / 86400., freeze[0][n - 1] * 75 / 86400.);
  printf("cases %d failures %d\n", cases, failures); return failures != 0;
}
