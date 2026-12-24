// The host of Section 4: plans, link proofs, sessions and uploads, with a model of the device's signer and the validator's check.
#pragma once
#include <optional>
#include <sys/random.h>
#include "check.h"
#include "prover.h"
#include "row_api.h"
#include "witness.h"

namespace host {
using namespace wallet;
using W = std::array<u64, 4>;
using Id = std::array<u64, 10>;
using Bytes = std::vector<u8>;
enum Tag { KEY = 201, BLIND = 202, MESSAGE = 204, HOST = 207 };
enum Use { ALPHA = 1, DUMMY, OMEGA, LABEL, BINDING, LINK, REPEAT, LATE };  // of the plan secret; plans/ uses 5 and 9

struct Ledger {
  u64 network = 1;
  W chain, key_cv, blind_cv, host_cv;
  explicit Ledger(const W& chain) : chain(chain), key_cv(tag_cv(KEY)), blind_cv(tag_cv(BLIND)), host_cv(tag_cv(HOST)) {}
  W prefix(u64 tag) const { return {0x00687361682d7170, 0, tag, network}; }
  W tag_cv(u64 tag) const {
    W iv{0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB}, o;
    return compress(iv.data(), prefix(tag).data(), chain.data(), 64, 1, o.data()), o;
  }
  static W step(const W& v, const W& a, const W& b) {
    W o;
    return compress(v.data(), a.data(), b.data(), 64, 0, o.data()), o;
  }
  W hash(const std::vector<W>& x) const {  // BLAKE3 under the host's tag
    W v = host_cv, zero{};
    size_t i = 0;
    for (; i + 2 < x.size(); i += 2) v = step(v, x[i], x[i + 1]);
    return compress(v.data(), x[i].data(), (i + 1 < x.size() ? x[i + 1] : zero).data(), 32 * (x.size() - i), 10, v.data()), v;
  }
  W start(const W& a, u64 j, const W& before) const { return step(step(blind_cv, a, {}), {j}, before); }
  W message(const W& v0, const W& txid) const {
    W in[4] = {prefix(MESSAGE), chain, v0, txid}, s;
    return sha3_128_bytes(in[0].data(), s.data()), s;
  }
  Id throwaway() const { return {chain[0], chain[1], chain[2], chain[3], 2, 2}; }
  W key(const W& seed, const Id& id) const {
    W y;
    return row_key(key_cv.data(), seed.data(), id.data(), y.data()), y;
  }
};

struct Member { W seed, other, y; u64 path[4][5]; };  // the seed is the device's, for the model below
struct Group { W a, zeta, inner, rest, b[4]; };
struct Plan {
  u64 t;
  W theta, txid, account, root, eta;
  Id id;
  std::vector<Member> members;
  std::vector<Group> groups;  // one range
  const Group& before(size_t j) const { return groups[(j + groups.size() - 1) % groups.size()]; }
};
inline std::vector<Plan> read_plans(const std::string& file) {
  std::vector<u64> w = read_words(file);
  std::vector<Plan> l;
  for (size_t at = 0; at < w.size();) {
    Plan& p = l.emplace_back();
    auto take = [&](void* to, size_t bytes) { memcpy(to, &w.at(at), bytes), at += bytes / 8; };
    p.groups.resize(w[at]), p.t = w[at + 1], p.members.resize(w[at + 2]), at += 3;
    take(&p.theta, 5 * sizeof(W) + sizeof(Id)), take(p.members.data(), p.members.size() * sizeof(Member)), take(p.groups.data(), p.groups.size() * sizeof(Group));
  }
  return l;
}
inline W fresh() {
  W w;
  if (getrandom(w.data(), 32, 0) != 32) abort();
  return w;
}

// The device's signer. Its checks of a request are in the firmware; here it only refuses another program name in repeatable mode.
struct Device {
  const Ledger& net;
  W seed;
  Id id;
  W program{0xd};
  bool repeatable = false;
  std::optional<Bytes> sign(const Request& q, const W& named) const {
    Bytes reply(32 + row_bytes());
    W o = repeatable ? W{} : fresh();
    if (repeatable && named != program) return {};
    if (!row_sign(net.key_cv.data(), seed.data(), id.data(), program.data(), o.data(), &q, reply.data())) return {};
    return reply;
  }
};

// What does not depend on the txid: the chain of blinded keys of a group, and its link proof.
struct Chain {
  std::vector<W> v, alpha, dummy;  // v_0 .. v_r; blinding words; seeds of the dummies
  size_t real;                     // key proofs 1 .. real are made by members
  Bytes link;
};
struct Session {
  struct Part { W s, psi; std::vector<W> omega; std::vector<Bytes> proof; };
  std::vector<Part> group;
  bool reloaded = false;
};

class Host {
 public:
  Ledger net;
  size_t r;
  bool binding;  // the last dummy's key is committed in zeta
  W program{0x4057};
  bool strict = false;  // reloaded sessions accept no reply

  Host(const std::string& dir, const W& chain, size_t r, bool binding)
      : net(chain), r(r), binding(binding), circuit(Shape::parse(text(dir + "/S.shape")), read_words(dir + "/S.circ")), prover(circuit),
        link_check(dir + "/adv.L.prog"), filler(wc_load((dir + "/L.wit").c_str())), values(filler->values), table(filler->blocks * filler->words) {
    row_open((dir + "/row").c_str());
    memcpy(format.data(), row_format(), 32);
  }
  size_t public_bytes() const { return 8 * link_check.program.public_words; }
  size_t link_bytes() const { return link_check.program.record_bytes - public_bytes(); }
  size_t upload_bytes() const { return 32 * (r + 1) + link_bytes() + r * row_bytes(); }  // v_1 .. v_r, psi, the link proof, the key proofs

  // seats: the members who will sign, in rising order
  Chain chain(const Plan& p, size_t j, const std::vector<int>& seats) const {
    Chain c{{net.start(p.groups[j].a, j, p.before(j).a)}, {}, {}, j ? 0 : seats.size()};
    for (size_t n = 0; n < r; n++) {
      bool bound = binding && n + 1 == r;
      c.alpha.push_back(derive(p, ALPHA, n, c.v[0], seats)), c.dummy.push_back(bound ? net.hash({p.theta, {BINDING, j}, format}) : derive(p, DUMMY, n, c.v[0], seats));
      c.v.push_back(net.step(c.v[n], c.alpha[n], n < c.real ? p.members[seats[n]].y : net.key(c.dummy[n], net.throwaway())));
    }
    return c;
  }
  // Returns the name of a false check, or null.
  const char* prove_link(const Plan& p, size_t j, const std::vector<int>& seats, Chain& c) {
    const Group &g = p.groups[j], &q = p.before(j);
    std::vector<W> w{g.a, {}, q.a, p.account, g.zeta, g.rest, q.zeta, q.rest};
    std::vector<u64> number{j, 0, p.groups.size(), p.t}, bit{j == 0};
    w.insert(w.end(), g.b, g.b + 4), w.insert(w.end(), q.b, q.b + 4), w.push_back(p.root), w.push_back(p.eta);
    for (size_t n = 0; n < r; n++) {
      Member m = n < c.real ? p.members[seats[n]] : Member{{}, binding && n + 1 == r ? g.inner : W{}, net.key(c.dummy[n], net.throwaway()), {}};
      w.insert(w.end(), {m.other, m.y, c.alpha[n]});
      for (auto& s : m.path) bit.push_back(s[0]), w.push_back({s[1], s[2], s[3], s[4]});
    }
    std::vector<u64> in(filler->inputs[0]);
    for (size_t i = 0; i < w.size(); i++) memcpy(&in.at(6 * i), w[i].data(), 32);
    for (size_t i = 0; i < number.size(); i++) in[6 * i + 4] = number[i];
    for (size_t i = 0; i < bit.size(); i++) in[6 * i + 5] = bit[i];
    const u64* parts[] = {in.data()};
    const char* failed = nullptr;
    if (wc_fill(filler, parts, values.data(), table.data(), &failed)) return failed;
    Bytes record(circuit.format.record_bytes() + 64);
    if (prover.prove(table.data(), net.hash({p.theta, {LINK, j}, c.v[r]}), fresh(), record.data()) != Outcome::PROVED) return "prover";
    c.link.assign(record.begin() + public_bytes(), record.begin() + public_bytes() + link_bytes());
    return nullptr;
  }
  // Opens a session once the txid is known, and makes the dummies. programs: the signers' d, in repeatable mode.
  Session open(const Plan& p, const std::vector<int>& seats, const std::vector<Chain>& chains, W phi, const std::vector<W>& programs = {}) const {
    for (const W& d : programs) phi = net.hash({phi, {REPEAT}, d});
    Session x;
    for (const Chain& c : chains) {
      Session::Part& g = x.group.emplace_back();
      g.s = net.message(c.v[0], p.txid), g.psi = derive(p, LABEL, 0, c.v[0], seats, {g.s, phi}), g.proof.resize(r);
      for (size_t n = 0; n < r; n++) g.omega.push_back(derive(p, OMEGA, n, c.v[0], seats, {g.s, phi}));
      for (size_t n = c.real; n < r; n++) g.proof[n] = dummy(c, g, n);
    }
    return x;
  }
  Bytes dummy(const Chain& c, const Session::Part& g, size_t n) const {
    Bytes reply(32 + row_bytes());
    Request q = request(c, g, n);
    if (!row_sign(net.key_cv.data(), c.dummy[n].data(), net.throwaway().data(), program.data(), W{}.data(), &q, reply.data())) abort();
    return Bytes(reply.begin() + 32, reply.end());
  }
  static Request request(const Chain& c, const Session::Part& g, size_t n) {
    Request q;
    memcpy(q.alpha, &c.alpha[n], 32), memcpy(q.omega, &g.omega[n], 32), memcpy(q.v, &c.v[n], 32), memcpy(q.psi, &g.psi, 32), memcpy(q.s, &g.s, 32);
    return q;
  }
  // Keeps the first valid reply. It must have the least nonces, so that nobody on the way can have varied it.
  bool accept(const Chain& c, Session& x, size_t n, const Bytes& reply) const {
    Session::Part& g = x.group[0];
    if ((strict && x.reloaded) || !g.proof[n].empty() || reply.size() != size_t(32 + row_bytes()) || memcmp(reply.data(), &c.v[n + 1], 32)) return false;
    if (!row_check(g.s.data(), c.v[n].data(), c.v[n + 1].data(), g.psi.data(), &reply[32], 1)) return false;
    return g.proof[n].assign(reply.begin() + 32, reply.end()), true;
  }
  // Late dummies, for one signer: they are made again from its reply.
  void late(const Plan& p, const std::vector<Chain>& chains, Session& x) const {
    Digest d{};
    wallet::chain(d, 12, (const u64*)x.group[0].proof[0].data(), row_bytes() / 8);
    for (size_t j = 0; j < chains.size(); j++)
      for (size_t n = chains[j].real; n < r; n++) x.group[j].omega[n] = net.hash({p.theta, {LATE, j, n}, d}), x.group[j].proof[n] = dummy(chains[j], x.group[j], n);
  }
  Bytes upload(const Chain& c, const Session::Part& g) const {
    Bytes u;
    auto put = [&](const void* p, size_t n) { u.insert(u.end(), (const u8*)p, (const u8*)p + n); };
    put(&c.v[1], 32 * r), put(&g.psi, 32), put(c.link.data(), c.link.size());
    for (const Bytes& p : g.proof) put(p.data(), p.size());
    return u;
  }
  // The record that the batch reads: the validator's words s, v_0 and txid, and the upload.
  Bytes record(const W& a, u64 j, const W& before, const W& txid, const Bytes& upload) const {
    W v0 = net.start(a, j, before), head[3] = {net.message(v0, txid), v0, txid};
    Bytes b((const u8*)head, (const u8*)(head + 3));
    return b.insert(b.end(), upload.begin(), upload.end()), b;
  }
  // The validator's check of a group's authority, key proofs first.
  bool check(const W& a, u64 j, const W& before, const W& txid, const Bytes& u) {
    if (u.size() != upload_bytes()) return false;
    std::vector<W> v(r + 2);
    v[0] = net.start(a, j, before), memcpy(&v[1], u.data(), 32 * (r + 1));
    W s = net.message(v[0], txid);
    const u8 *link = &u[32 * (r + 1)], *rows = link + link_bytes();
    for (size_t n = 0; n < r; n++)
      if (!row_check(s.data(), v[n].data(), v[n + 1].data(), v[r + 1].data(), rows + n * row_bytes(), 0)) return false;
    Bytes b(link_check.program.record_bytes);
    memcpy(b.data(), &v[r], 32), memcpy(&b[32], &v[0], public_bytes() - 32), memcpy(&b[public_bytes()], link, link_bytes());
    return link_check.accepts(b.data(), b.size());
  }

 private:
  Circuit circuit;
  Prover prover;
  Checker link_check;
  wc_program* filler;
  std::vector<u64> values, table;
  W format;
  static std::string text(const std::string& file) {
    std::string s;
    return std::ifstream(file) >> s, s;
  }
  // With one range, Q is the set of seats as one word.
  W derive(const Plan& p, Use use, u64 n, const W& v0, const std::vector<int>& seats, std::vector<W> more = {}) const {
    u64 q = 0;
    for (int s : seats) q |= 1ull << s;
    more.insert(more.begin(), {p.theta, {u64(use), n, q}, format, v0});
    return net.hash(more);
  }
};
}  // namespace host
