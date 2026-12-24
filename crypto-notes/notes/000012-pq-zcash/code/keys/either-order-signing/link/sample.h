// Sample accounts and groups, from a seeded generator, for the tests and timings
#pragma once
#include <random>
#include "relation.h"

namespace link_proof {
struct Sample {
  const Scheme& s;
  std::mt19937_64 g;
  struct Key { Word seed, upgrade, word; std::vector<u8> exported; };
  std::vector<Key> keys;
  Account account;
  Sample(const Scheme& s, u64 seed, int members, int threshold) : s(s), g(seed) {
    account.threshold = threshold, account.view = word();
    for (int i = 0; i < members; i++) keys.push_back(key()), account.seats.push_back(s.hash(SEAT, {keys[i].word, keys[i].upgrade}));
  }
  Word word() { return {g(), g(), g(), g()}; }
  Key key() {
    Key k{word(), word(), {}, std::vector<u8>(s.many ? SKM_EXPORT : SK_EXPORT)};
    if (s.many) skm_export(s.many_params, (u8*)k.seed.data(), k.exported.data()), skm_key_word(s.many_params, k.exported.data(), (u8*)k.word.data());
    else sk_export(s.one_params, (u8*)k.seed.data(), k.exported.data()), sk_key_word(s.one_params, k.exported.data(), (u8*)k.word.data());
    return k;
  }
  Opening opening() { return {word(), word(), {word(), word(), word(), word()}}; }
  void draw(Relation& x, int n, const Key& k) {
    Word theta[2] = {word(), word()}, item = x.item(s);
    x.row[n].upgrade = k.upgrade;
    if (s.many) {
      Word name = s.hash(ITEM, {x.group, {}, {x.index, 0, 0, 0}, x.previous});
      while (!draw_many(s, k.exported.data(), (u8*)theta, name, n, x.row[n])) theta[0] = word();
      return;
    }
    u8 request[164] = {1};
    memcpy(request + 33, theta, 64), request[99] = n, memcpy(request + 132, item.data(), 32);
    if (!draw_one(s, k.exported.data(), request, x.row[n])) abort();
  }
  // Group 'index' of the range (lo, hi). Rows of signers sit at the given seats; -1 is a dummy.
  Relation relation(u64 index, u64 lo, u64 hi, int seat0, int seat1) {
    Relation x;
    x.set(s, account);
    x.index = index, x.lo = lo, x.hi = hi, x.first = index == lo, x.here = opening(), x.before = opening(), x.message = word();
    x.group = x.here.word(s, x.account, lo, hi), x.previous = x.first ? word() : x.before.word(s, x.account, lo, hi);
    for (int n = 0; n < 2; n++) {
      int seat = n ? seat1 : seat0;
      draw(x, n, seat < 0 ? key() : keys[seat]);
      if (seat >= 0) x.row[n].sit(s, account, seat);
    }
    return x;
  }
};
}  // namespace link_proof
