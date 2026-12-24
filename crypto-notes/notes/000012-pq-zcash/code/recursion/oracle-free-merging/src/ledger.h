// ledger.h: notes, trees, anchors, transactions, the validator's rules outside the proofs, a wallet and a signing device.
// The rules are those of the tower design's specification (Sections 1 to 13, the one-word window), for bundles of one group with three positions.
// Words have 62 bytes. Issuance, the transparent pool and delivery are placeholders: a block mints up to a subsidy and its fees, a bundle may
// withdraw to a payee named by a digest, nothing is deposited, and a payer hands the payee its note directly.
#pragma once
#include <optional>
#include <set>
#include "sinks.h"
#include "spend.h"

constexpr u64 EPOCH = 1 << EPOCH_LG, LAG = 512, ROOM = 1 << LEAF_BITS, SUBSIDY = 1ULL << 40;
constexpr int SPAN_STEPS = EPOCH_LG + 2, BRANCH = 1;
inline u64 anchor_epoch(u64 length) { return (length > LAG + 1 ? length - 1 - LAG : 0) / EPOCH; }      // ep
inline u64 last_height(u64 epoch) { return (epoch + 2) * EPOCH - 1; }                                  // exp
inline Word all_ones() { Word w; w.fill(255); w[62] = w[63] = 0; return w; }

// A list under a tree of fixed depth. An empty subtree is 0. It answers for any earlier length of the list.
class Tree {
  int tag, depth; std::vector<std::vector<Word>> full;      // full[l][i]: the nodes whose subtrees are complete
  Word join(const Word& a, const Word& b) const { Word o = H(tag, {a, b}); if (tag == T_SPAN) mark(o.data()); return o; }
 public:
  Tree(int tag_, int depth_) : tag(tag_), depth(depth_), full(depth_ + 1) {}
  u64 size() const { return full[0].size(); }
  const Word& at(u64 i) const { return full[0][i]; }
  void push(const Word& x) { full[0].push_back(x); for (int l = 0; l < depth && !(full[l].size() & 1); l++) full[l + 1].push_back(join(full[l].end()[-2], full[l].back())); }
  Word node(int l, u64 i, u64 length) const {
    if (i << l >= length) return Word{};
    if ((i + 1) << l <= length) return full[l][i];
    return join(node(l - 1, 2 * i, length), node(l - 1, 2 * i + 1, length));
  }
  Word root(u64 length) const { return node(depth, 0, length); }
  Word root() const { return root(size()); }
  void path(u64 i, u64 length, Word* o) const { for (int l = 0; l < depth; l++) o[l] = node(l, (i >> l) ^ 1, length); }
};

// The path from an older anchor to a newer one (Part 3 of the instance page). All zero, it serves to keep an anchor
struct Lift { u64 position = 0; Word sibling[SPAN_STEPS] = {}, state{}; };
// The local data of a slot whose child has this port; returns the parent's port
inline Word fill_local(const Word& port, const Lift& path, bool move, Local& o) {
  Word x = port;
  auto put = [&](int j, const Word& l, const Word& r, bool bit, int tag) { memcpy(o.s[j], l.data(), 64); memcpy(o.s[j] + 64, r.data(), 64); o.bit[j] = bit; x = hash_whole(tag, {l, r}); mark(x.data()); };
  for (int j = 0; j < SPAN_STEPS; j++) { bool b = path.position >> j & 1; put(j, b ? path.sibling[j] : x, b ? x : path.sibling[j], b, T_SPAN); }
  put(SPAN_STEPS, path.state, x, 0, T_ANCHOR);
  Word lifted = x; put(SPAN_STEPS + 1, port, lifted, move, T_PAIR);
  return move ? lifted : port;
}

// ---------------------------------------------------------------- bytes
struct Writer { Bytes b;
  void number(u64 x, int n) { for (int i = 0; i < n; i++) b.push_back(x >> 8 * i); }
  void word(const Word& w) { b.insert(b.end(), w.begin(), w.begin() + DIGEST); } };
struct Reader { const u8 *p, *end; bool ok = true;
  const u8* take(size_t n) { static const u8 zero[64] = {}; if (size_t(end - p) < n) { ok = false; p = end; return zero; } p += n; return p - n; }
  u64 number(int n) { u64 x = 0; memcpy(&x, take(n), n); return x; }
  Word word() { Word w{}; memcpy(w.data(), take(DIGEST), DIGEST); return w; } };
inline Word hash_bytes(int tag, const Bytes& s) { Word o; hash(tag, s.data(), s.size(), o.data()); o[62] = o[63] = 0; return o; }

// The body of a bundle: effecting data, which are approved, then proving data
struct Tx {
  int n = 0; int64_t vbal = 0; u32 branch = BRANCH, expiry = 0; Word id{}, clear{}, descriptor{}; std::vector<Word> memo;
  u32 epoch = 0; Word pair[POSITIONS][2] = {}; u64 fee = 0; Word change{};
  void effecting(Writer& o) const {
    o.number(n, 2); o.number(!!expiry | (id != Word{}) << 1 | (clear != Word{}) << 2, 1); o.number(vbal, 8); o.number(branch, 4);
    if (expiry) o.number(expiry, 4);
    if (id != Word{}) o.word(id);
    if (clear != Word{}) o.word(clear);
    o.word(descriptor); o.number(memo.size(), 2); for (auto& w : memo) o.word(w);
  }
  Bytes bytes() const { Writer o; effecting(o); o.number(epoch, 3); for (int i = 0; i < n; i++) o.word(pair[i][0]), o.word(pair[i][1]); o.number(fee, 8); o.word(change); return o.b; }
  // The statement of the approval proofs
  Word txid() const { Writer o; effecting(o); return hash_bytes(H_TXID, o.b); }
  static std::optional<Tx> parse(Reader& r) {
    Tx t; t.n = r.number(2); int flags = r.number(1); t.vbal = r.number(8); t.branch = r.number(4);
    if (t.n < 1 || t.n > POSITIONS || flags > 7) return {};
    if (flags & 1 && !(t.expiry = r.number(4))) return {};
    if (flags & 2 && (t.id = r.word()) == Word{}) return {};
    if (flags & 4 && (t.clear = r.word()) == Word{}) return {};
    t.descriptor = r.word(); for (int m = r.number(2); m-- && r.ok;) t.memo.push_back(r.word());
    t.epoch = r.number(3); for (int i = 0; i < t.n; i++) t.pair[i][0] = r.word(), t.pair[i][1] = r.word();
    t.fee = r.number(8); t.change = r.word();
    if (!r.ok) return {};
    return t;
  }
  SpendStatement statement() const {
    SpendStatement x; x.n = n; x.epoch = epoch; x.vbal = vbal; x.fee = fee; x.has_u = id != Word{}; if (x.has_u) x.u = H(H_LANE, {id});
    x.descriptor = descriptor; x.change = change; memcpy(x.pair, pair, sizeof pair); return x;
  }
};
struct Mint { Word kappa; u64 v; };
inline Word mint_nonce(u64 height, u64 i) { return H(H_MINT, {limbs(height, i)}); }
// What the rules read of a block. anchor[i] is the chain length that names the port of the top under which bundle i lies.
struct Block { std::vector<Tx> txs; std::vector<u64> anchor; std::vector<Mint> mints; };

// ---------------------------------------------------------------- the chain
// The sets and the held anchors are a validator's. The trees are kept whole, as an archive would, to serve wallets and mergers.
class Ledger {
  std::map<u64, std::set<Word>> stored;                 // F_f, while held
  std::vector<Tree> leaves, spans, gaps;                // by block; anchors by epoch; gaps by closed epoch
  std::vector<std::vector<Word>> sorted;
  Tree blocks{H_NODE, HEIGHT_BITS}, epochs{H_HIST, EPOCH_BITS};
  struct Anchor { Word state, span, value; u64 place; };
  std::vector<Anchor> anchors;
  void close_epoch(u64 f) {
    std::vector<Word> z(stored[f].begin(), stored[f].end()); std::sort(z.begin(), z.end(), less);
    z.insert(z.begin(), Word{}); z.push_back(all_ones());
    Tree t(H_HIST, GAP_BITS); for (size_t i = 0; i + 1 < z.size(); i++) t.push(H(H_GAP, {z[i], z[i + 1]}));
    epochs.push(t.root()); gaps.push_back(std::move(t)); sorted.push_back(std::move(z));
  }
  Word span_root(u64 x, u64 count) const {
    Word a = x ? spans[x - 1].root() : Word{}, b = spans[x].root(count);
    if (a == Word{} && b == Word{}) return a;
    Word o = H(T_SPAN, {a, b}); mark(o.data()); return o;
  }
  void add_anchor() {
    u64 x = anchor_epoch(height());
    while (epochs.size() < x) close_epoch(epochs.size());
    if (spans.size() == x) spans.emplace_back(T_SPAN, SPAN_STEPS - 1);
    Anchor a{state_of(blocks.root(), epochs.root(), x), span_root(x, spans[x].size()), {}, spans[x].size()};
    a.value = anchor_of(a.state, a.span); spans[x].push(a.value); anchors.push_back(a);
  }
 public:
  u64 pool = 0;
  Ledger() { add_anchor(); }
  u64 height() const { return blocks.size(); }          // the number of blocks, and the height of the next
  bool held(u64 length) const { return length <= height() && last_height(anchor_epoch(length)) >= height(); }
  const Word& anchor(u64 length) const { return anchors[length].value; }
  bool shown(u64 f, const Word& w) const { auto s = stored.find(f); return s != stored.end() && s->second.count(w); }
  size_t held_words() const { size_t n = 0; for (auto& s : stored) n += s.second.size(); return n; }

  // Steps 1 to 3 and 5 of the rules; the proofs are checked apart. Returns the label of the first rule broken, or null
  const char* test(const Block& b) const {
    u64 h = height(), y = h / EPOCH, count = b.mints.size(), fees = 0; u128 minted = 0, outflow = 0; std::set<Word> now;
    for (auto& m : b.mints) { if (m.v > MAX_VALUE) return "mint"; minted += m.v; }
    for (auto& t : b.txs) count += t.n + 1;
    if ((h + 1) >> HEIGHT_BITS || count > ROOM || b.anchor.size() != b.txs.size()) return "room";
    for (size_t k = 0; k < b.txs.size(); k++) { const Tx& t = b.txs[k];
      if (t.n < 1 || t.n > POSITIONS) return "count";
      std::set<Word> own{t.change}; for (int i = 0; i < t.n; i++) own.insert(t.pair[i][0]), own.insert(t.pair[i][1]);
      if (own.size() != size_t(2 * t.n + 1)) return "nodup";
      if (!t.statement().sane()) return "vbal";
      if (t.branch != BRANCH) return "branch";
      if (t.expiry && h > t.expiry) return "expiry";
      if (h > last_height(t.epoch)) return "age";
      if (!held(b.anchor[k])) return "known";
      if (t.epoch > anchor_epoch(b.anchor[k])) return "idx";
      if (t.id != Word{} || t.vbal < 0 || (t.vbal > 0) != (t.clear != Word{})) return "clear";
      for (int i = 0; i < t.n; i++) {
        for (u64 d = 0; d < 2; d++) if (shown(t.epoch + d, t.pair[i][d]) || (t.epoch + d == y && now.count(t.pair[i][d]))) return d ? "p1" : "p0";
        now.insert(t.pair[i][y - t.epoch]);
      }
      fees += t.fee; outflow += t.vbal + t.fee;
    }
    if (outflow > pool) return "lnPool";
    if (minted > (u128)SUBSIDY + fees) return "issue";
    return 0;
  }
  // Adds a block that passed
  void add(const Block& b) {
    u64 h = height(), y = h / EPOCH; Tree t(H_NODE, LEAF_BITS);
    for (auto& x : b.txs) { for (int i = 0; i < x.n; i++) t.push(x.pair[i][0]), stored[y].insert(x.pair[i][y - x.epoch]); t.push(x.change); pool -= x.vbal + x.fee; }
    for (size_t i = 0; i < b.mints.size(); i++) t.push(commitment(b.mints[i].kappa, mint_nonce(h, i), b.mints[i].v)), pool += b.mints[i].v;
    blocks.push(t.root()); leaves.push_back(std::move(t)); add_anchor();
    while (!stored.empty() && last_height(stored.begin()->first) <= h) stored.erase(stored.begin());
  }
  void skip(u64 n) { while (n--) add({}); }

  // ---- for wallets and mergers
  std::optional<u64> find(u64 block, const Word& cm) const { for (u64 i = 0; i < leaves[block].size(); i++) if (leaves[block].at(i) == cm) return block << LEAF_BITS | i; return {}; }
  void open_anchor(u64 length, SpendWitness& w) const { w.rt = blocks.root(length); w.hist = epochs.root(anchor_epoch(length)); w.span = anchors[length].span; }
  void note_path(u64 index, u64 length, Word* path) const {
    const Tree& t = leaves[index >> LEAF_BITS]; t.path(low(index, LEAF_BITS), t.size(), path); blocks.path(index >> LEAF_BITS, length, path + LEAF_BITS);
  }
  // The gap around nf in closed epoch f, under an anchor of epoch x; false if nf is there
  bool read(u64 f, u64 x, const Word& nf, SpendWitness::Read& q) const {
    auto& z = sorted[f]; size_t i = std::upper_bound(z.begin(), z.end(), nf, less) - z.begin() - 1;
    if (z[i] == nf) return false;
    q.lo = z[i]; q.hi = z[i + 1]; q.index = f << GAP_BITS | i; gaps[f].path(i, gaps[f].size(), q.path); epochs.path(f, x, q.path + GAP_BITS); return true;
  }
  // An anchor reaches back to those of its own epoch and of the one before
  std::optional<Lift> lift(u64 from, u64 to) const {
    u64 x = anchor_epoch(to), f = anchor_epoch(from);
    if (from >= to || to > height() || f + 1 < x) return {};
    Lift o{anchors[from].place | (u64)(f == x) << (SPAN_STEPS - 1), {}, anchors[to].state};
    spans[f].path(anchors[from].place, f == x ? anchors[to].place : spans[f].size(), o.sibling);
    o.sibling[SPAN_STEPS - 1] = f == x ? (x ? spans[x - 1].root() : Word{}) : spans[x].root(anchors[to].place);
    return o;
  }
  // The local data that take a child at anchor from to a parent at anchor to; false if no path leads there
  bool local(u64 from, u64 to, Local& o) const {
    if (from == to) { fill_local(anchor(from), {}, false, o); return true; }
    auto path = lift(from, to); return path && fill_local(anchor(from), *path, true, o) == anchor(to);
  }
};

// ---------------------------------------------------------------- accounts
inline Word derive(const Word& key, u64 use, u64 i = 0) { return hash_whole(H_DERIVE, {key, limbs(use, i)}); }
struct Member { Word key, uw; };
// What all members and their hosts know: the policy and the view root
struct Account {
  int t = 1; std::vector<Member> members; Word vr{};
  Tree keys() const { Tree k(H_MEMBER, KEY_STEPS); for (auto& m : members) k.push(H(H_KEYLEAF, {m.key, m.uw})); return k; }
  Word avk() const { return policy(t, keys().root(), vr); }
  Word beta(u64 j) const { return derive(vr, 1, j); }
  Word nk(u64 j) const { return derive(vr, 2, j); }
  Word ak(u64 j) const { return H(H_AK, {avk(), beta(j)}); }
  Word address(u64 j) const { return H(H_PK, {ak(j), H(H_NK, {nk(j)})}); }
};
// A note as its owner knows it: j is the number of its address, index its place in the note tree once mined
struct Note { Word pk{}, psi{}, rcm{}; u64 v = 0, j = 0, index = 0;
  Word kappa() const { return H(H_OWN, {rcm, pk}); }
  Word cm() const { return commitment(kappa(), psi, v); } };

// A payment as the device is shown it
struct Plan {
  Tx tx;                                   // the effecting data
  Account account;
  struct Action { bool spend = false; Note note; Word theta{}, beta{}, s{}; } action[POSITIONS];
  Word zeta{}, tau{}, ground{}; Note fee_note; u64 fee_cap = 0, last_epoch = 0;
  int seat[SEATS] = {0, -1}; Word alpha[SEATS] = {};      // a seat of -1 is filled by a throwaway key of the host's
  Word spare_secret{};
  Word gamma() const { return H(H_RANGE, {zeta, limbs(0, 1)}); }
  Word descriptor() const {
    Word avk = account.avk(), ak[POSITIONS], a[POSITIONS] = {};
    for (int i = 0; i < POSITIONS; i++) { ak[i] = H(H_AK, {avk, action[i].beta}); if (i < tx.n) a[i] = H(action[i].spend ? H_SPEND : H_OUTPUT, {action[i].theta, action[i].note.cm()}); }
    Word fee = H(H_FEE, {fee_note.kappa(), limbs(fee_note.v, fee_cap)});
    return H(H_CELL, {H(H_RK, {gamma(), ak[0], ak[1], ak[2]}), H(H_LINK, {H(H_ACTS, {a[0], a[1], a[2], fee}), H(H_RHO, {tau, ground})}, last_epoch)});
  }
};
// The statement, witness and port of an approval proof
struct Approval { Word txid, secret, alpha;
  Word key() const { return hash_whole(H_KEY, {secret}); }
  Word port() const { return hash_whole(H_BLIND, {alpha, key()}); } };

// A function of its seed and the request
struct Device {
  Word seed;
  Word secret() const { return derive(seed, 5, 1); }
  Member member() const { return {hash_whole(H_KEY, {secret()}), derive(seed, 6)}; }
  Account solo() const { return {1, {member()}, derive(seed, 4)}; }
  // The witness on which it proves, if the request is well formed; the screen shows the plan's outputs, withdrawal, fee cap and last epoch
  std::optional<Approval> approve(const Plan& p, int k) const {
    if (p.tx.branch != BRANCH || p.tx.n < 1 || p.tx.n > POSITIONS || p.descriptor() != p.tx.descriptor) return {};                   // [dCell]
    if (k < 0 || k >= SEATS || p.seat[k] < 0 || p.seat[k] >= (int)p.account.members.size() || p.account.members[p.seat[k]].key != member().key) return {};
    __int128 net = -(__int128)p.fee_note.v; for (int i = 0; i < p.tx.n; i++) net += p.action[i].spend ? (__int128)p.action[i].note.v : -(__int128)p.action[i].note.v;
    if (net > p.tx.vbal) return {};                                                                                                    // [dNet]
    return Approval{p.tx.txid(), secret(), p.alpha[k]};
  }
};

// ---------------------------------------------------------------- the host
// Spends one or two notes, pays v to an address and folds the change into the fee note. fresh: 64 random bytes. signers: seats, rising
inline Plan plan_payment(const Account& a, const std::vector<Note>& in, const Word& payee, u64 v, u64 fee_cap, u64 last_epoch, const Word& fresh,
                         std::vector<int> signers = {0}, u64 withdraw = 0) {
  Plan p; p.account = a; Word r = hash_whole(H_DERIVE, {derive(a.vr, 3), fresh}); u64 sum = 0; int n = 0;
  p.zeta = derive(r, 1); p.tau = derive(r, 2); p.ground = in.at(0).cm(); Word rho = H(H_RHO, {p.tau, p.ground});
  for (auto& x : in) { p.action[n].spend = true; p.action[n].note = x; p.action[n].beta = a.beta(x.j); sum += x.v; n++; }
  for (int i = n; i < POSITIONS; i++) { auto& o = p.action[i]; o.s = derive(r, 3, i); o.beta = derive(r, 4, i); o.note.psi = H(H_PAD, {rho, o.s}); o.note.rcm = derive(r, 5, i); }
  p.action[n].note.pk = payee; p.action[n].note.v = v; p.tx.n = n + 1;
  for (int i = 0; i < POSITIONS; i++) p.action[i].theta = derive(r, 6, i);
  p.fee_note.pk = a.address(0); p.fee_note.rcm = derive(r, 7); p.fee_note.v = sum - v - withdraw; p.fee_cap = fee_cap; p.last_epoch = last_epoch;
  if (withdraw) p.tx.vbal = withdraw, p.tx.clear = H(H_PAYEE, {payee});
  for (int k = 0; k < SEATS; k++) p.seat[k] = k < (int)signers.size() ? signers[k] : -1, p.alpha[k] = derive(r, 8, k);
  p.spare_secret = derive(r, 9); p.tx.descriptor = p.descriptor(); return p;
}
inline Approval throwaway(const Plan& p, int k) { return {p.tx.txid(), p.spare_secret, p.alpha[k]}; }
// The change as a note, for the fee of this version
inline Note change_note(const Plan& p, u64 fee) { Note c = p.fee_note; c.psi = p.tx.descriptor; c.v -= fee; return c; }
// One version of the plan, at an anchor and a fee. Returns false if the notes are too old for two reads, or spent in a closed epoch
inline bool make_version(const Ledger& chain, const Plan& p, u64 length, u64 fee, Tx& t, SpendWitness& w) {
  const Account& a = p.account; u64 e = anchor_epoch(length); Tree keys = a.keys(); Word mk[POSITIONS]; u64 need[POSITIONS] = {}, total = 0;
  t = p.tx; t.epoch = e; t.fee = fee; t.change = change_note(p, fee).cm(); w = {};
  w.two = a.t == 2; w.root = keys.root(); w.vr = a.vr; w.gamma = p.gamma(); w.tau = p.tau; w.g = p.ground; w.kappa_change = p.fee_note.kappa();
  w.w = p.fee_note.v; w.fee_cap = p.fee_cap; w.left = w.w - fee; w.last_epoch = p.last_epoch; chain.open_anchor(length, w);
  for (int i = 0; i < POSITIONS; i++) { auto& x = p.action[i]; auto& q = w.pos[i];
    q.spend = x.spend; q.ground = !i; q.v = x.note.v; q.beta = x.beta; q.kappa = x.note.kappa(); q.psi = x.note.psi; q.s = x.s; q.theta = x.theta;
    if (x.spend) {
      q.nk = a.nk(x.note.j); q.rcm = x.note.rcm; q.index = x.note.index; chain.note_path(q.index, length, q.path);
      mk[i] = H(H_MK, {q.nk, a.ak(x.note.j), q.rcm, q.psi}); u64 birth = q.index >> (LEAF_BITS + EPOCH_LG); total += need[i] = e > birth ? e - birth : 0;
      for (int d = 0; d < 2; d++) t.pair[i][d] = H(H_NF, {mk[i]}, e + d);
    } else if (i < t.n) t.pair[i][0] = x.note.cm(), t.pair[i][1] = q.psi;
  }
  if (total > READS) return false;
  int used = 0;
  for (int i = 0; i < POSITIONS; i++) for (u64 back = 1; back <= need[i]; back++) { auto& q = w.read[used++];
    q.live = true; q.serves = 1 << i; q.mk = mk[i]; w.deep |= back == 2;
    if (!chain.read(e - back, e, H(H_NF, {q.mk}, e - back), q)) return false; }
  for (; used < READS; used++) w.read[used].hi = all_ones(), w.read[used].index = low(e - 1, EPOCH_BITS) << GAP_BITS;      // idle
  for (int k = 0; k < SEATS; k++) { auto& s = w.seat[k]; s.alpha = p.alpha[k];
    if (p.seat[k] < 0) { s.key = throwaway(p, k).key(); continue; }
    s.index = p.seat[k]; s.key = a.members[s.index].key; s.uw = a.members[s.index].uw; keys.path(s.index, keys.size(), s.path); }
  return true;
}
