// Tests of sessions: Lemma 6, the three ways out of Proposition 1, and proofs that are moved, mixed or made by too few members.
#pragma once
#include "host.h"

namespace host {
inline std::vector<int> first_seats(const Plan& p) {
  std::vector<int> s(p.t);
  for (size_t i = 0; i < s.size(); i++) s[i] = i;
  return s;
}
struct Version {
  std::vector<Chain> chains;
  Session x;
};
// "all", "none" or "some" of the key proofs are the same bytes, over all groups
inline std::string shared(const Version& a, const Version& b) {
  size_t same = 0, all = 0;
  for (size_t j = 0; j < a.chains.size(); j++)
    for (size_t n = 0; n < a.x.group[j].proof.size(); n++) same += a.x.group[j].proof[n] == b.x.group[j].proof[n], all++;
  return same == all ? "all" : same ? "some" : "none";
}

// side: the program of the authority side, which the batch runs. It must agree with the validator's check on every upload.
inline int sessions(Host& h, Checker& side, const std::vector<Plan>& plans) {
  int failed = 0;
  auto expect = [&](const char* what, const std::string& got, const std::string& want) {
    printf("  %-86s %s%s\n", what, got.c_str(), got == want ? "" : "   UNEXPECTED"), failed += got != want;
  };
  auto yes = [](bool b) { return std::string(b ? "yes" : "no"); };
  for (const Plan& p : plans) {
    printf("%llu of %zu members, %zu groups\n", (unsigned long long)p.t, p.members.size(), p.groups.size());
    auto link = [&](const std::vector<int>& seats) {
      std::vector<Chain> c;
      for (size_t j = 0; j < p.groups.size(); j++)
        if (c.push_back(h.chain(p, j, seats)); h.prove_link(p, j, seats, c[j])) abort();
      return c;
    };
    auto device = [&](int seat, bool repeatable) { return Device{h.net, p.members[seat].seed, p.id, {0xd}, repeatable}; };
    auto ask = [&](Version& v, const std::vector<int>& seats, bool repeatable) {
      bool ok = true;
      for (size_t n = 0; n < seats.size(); n++) ok &= h.accept(v.chains[0], v.x, n, *device(seats[n], repeatable).sign(h.request(v.chains[0], v.x.group[0], n), {0xd}));
      return ok;
    };
    auto both = [&](const W& a, u64 j, const W& before, const W& txid, const Bytes& u) {
      Bytes b = h.record(a, j, before, txid, u);
      bool ok = h.check(a, j, before, txid, u);
      if (ok != side.accepts(b.data(), b.size())) puts("  the validator and the program disagree"), failed++;
      return ok;
    };
    auto valid = [&](const Version& v, const W& txid) {
      bool ok = true;
      for (size_t j = 0; j < v.chains.size(); j++) ok &= both(p.groups[j].a, j, p.before(j).a, txid, h.upload(v.chains[j], v.x.group[j]));
      return ok;
    };
    std::vector<int> seats = first_seats(p);
    std::vector<Chain> chains = link(seats);
    bool dummies = h.r * chains.size() > seats.size();
    auto open = [&](std::vector<W> programs = {}, W phi = fresh()) { return Version{chains, h.open(p, seats, chains, phi, programs)}; };

    Version a = open(), b = open();
    expect("a session is accepted", yes(ask(a, seats, false) && valid(a, p.txid)), "yes");
    expect("a second session on the same txid, with the same link proofs, is accepted", yes(ask(b, seats, false) && valid(b, p.txid)), "yes");
    expect("the two share", shared(a, b), "none");
    Version mixed = a;
    mixed.x.group[0].proof.back() = b.x.group[0].proof.back();
    bool mix = valid(mixed, p.txid);
    mixed = a, mixed.x.group[0].proof[0] = b.x.group[0].proof[0];
    expect("key proofs of two sessions in one group are accepted", yes(mix || valid(mixed, p.txid)), "no");
    expect("a second reply within a session is kept", yes(ask(a, seats, false)), "no");
    W other = p.txid;
    other[0] ^= 1;
    expect("the proofs are accepted under another txid", yes(valid(a, other)), "no");
    const W &word = p.groups[0].a, &before = p.before(0).a;
    Bytes u = h.upload(chains[0], a.x.group[0]), moved = h.record(word, 0, before, p.txid, u);
    expect("the proofs are accepted under another group word, index or predecessor", yes(both(other, 0, before, p.txid, u) || both(word, 1, before, p.txid, u) || both(word, 0, other, p.txid, u)), "no");
    moved[64] ^= 1;
    expect("the program accepts a record whose message is not the hash of its txid", yes(side.accepts(moved.data(), moved.size())), "no");
    u.push_back(0);
    expect("an upload with one more byte is accepted", yes(both(word, 0, before, p.txid, u)), "no");
    Version theft{chains, {}};  // valid key proofs under the thief's own keys, beside the account's link proof
    theft.chains[0] = h.chain(p, 0, {}), theft.chains[0].link = chains[0].link, theft.x = h.open(p, seats, theft.chains, fresh());
    expect("dummies only, with the link proof of the members' chain, are accepted", yes(valid(theft, p.txid)), "no");

    Version sent = open(), copy = sent;  // the session is copied after the requests have left
    ask(sent, seats, false), ask(copy, seats, false);
    expect("live generator, each copy gets its own approval: the copies share", shared(sent, copy), dummies ? "some" : "none");
    Version back = open();
    back.x.reloaded = h.strict = true;
    expect("a reloaded session of a strict host accepts a reply", yes(ask(back, seats, false)), "no");
    h.strict = false;

    if (p.t == 1) {
      Version same = sent;
      for (Version* v : {&sent, &copy, &same}) h.late(p, chains, v->x);
      expect("late dummies are accepted", yes(valid(sent, p.txid)), "yes");
      expect("late dummies, each copy gets its own approval: the copies share", shared(sent, copy), "none");
      expect("late dummies, both copies get one reply: the copies share", shared(sent, same), "all");
    }

    std::vector<W> programs(seats.size(), W{0xd});
    Version c = open(programs), d = c;
    ask(c, seats, true), ask(d, seats, true);
    expect("repeatable mode, each copy gets its own approval: the copies share", shared(c, d), "all");
    expect("repeatable mode, a request that names another program is answered", yes(!!device(seats[0], true).sign(h.request(chains[0], c.x.group[0], 0), {0xe})), "no");
    W phi = fresh();
    Version e = open(programs, phi), f = open(std::vector<W>(seats.size(), W{0xe}), phi);
    expect("repeatable mode, other programs give another label", yes(e.x.group[0].psi != f.x.group[0].psi), "yes");

    Version g = open();
    Request q = h.request(chains[0], g.x.group[0], 0);
    q.psi[0] ^= 1;
    expect("a reply to an altered request is kept", yes(h.accept(chains[0], g.x, 0, *device(seats[0], false).sign(q, {}))), "no");
    row_first_nonce(256);
    auto varied = device(seats[0], false).sign(h.request(chains[0], g.x.group[0], 0), {});
    row_first_nonce(0);
    expect("a valid reply whose nonces are not the least is kept", yes(h.accept(chains[0], g.x, 0, *varied)), "no");
    Device thief{h.net, fresh(), p.id};
    expect("a reply from another seed is kept", yes(h.accept(chains[0], g.x, 0, *thief.sign(h.request(chains[0], g.x.group[0], 0), {}))), "no");

    if (p.members.size() > p.t) {
      std::vector<int> others = seats;
      others.back()++;
      Version o{link(others), {}};
      o.x = h.open(p, others, o.chains, fresh());
      expect("other signers are accepted", yes(ask(o, others, false) && valid(o, p.txid)), "yes");
      bool changed = true;
      for (size_t j = 0; j < chains.size(); j++)
        for (size_t n = 1; n <= h.r; n++) changed &= o.chains[j].v[n] != chains[j].v[n];
      expect("other signers change every blinded key", yes(changed), "yes");
      auto refusal = [&](std::vector<int> s) {
        Chain x = h.chain(p, 0, s);
        return yes(!h.prove_link(p, 0, s, x));
      };
      expect("the link holds with one signer too few", refusal({seats.begin(), seats.end() - 1}), "no");
      expect("the link holds with one member at two places", refusal(std::vector<int>(seats.size(), 0)), "no");
    }
    Chain none = h.chain(p, 0, {});
    expect("the link holds with dummies only", yes(!h.prove_link(p, 0, {}, none)), "no");
  }
  printf("%d unexpected\n", failed);
  return failed;
}
}  // namespace host
