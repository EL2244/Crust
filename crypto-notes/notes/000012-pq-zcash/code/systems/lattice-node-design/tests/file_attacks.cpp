// Attacks on mode W's test of an evidence file (waccept in whole_file.h).
// With -DREAL the file's tree carries a real proof. Without it the tree is an ideal object,
// which an attacker can forge, so only the file's own tests stand in the way.
#include "driver.h"
#include "whole_file.h"
#include <functional>
#include <unistd.h>

static Led* L;
static WFile honest, next_epoch;
static Id host_key;

// Recomputes handles and the root after an edit of the buckets, as a malicious builder would.
// forge_tree then copies the new header into the tree object where it can.
static void recommit(WFile& f) {
  VF name(f.q.size()), node(f.nd.size());
  for (size_t i = 0; i < f.q.size(); i++) {
    f.U.resize(f.q.size(), VF(256));
    whand(f.q[i], f.U[i].data());
    name[i] = nmU(f.U[i].data());
  }
  for (size_t i = 0; i < f.nd.size(); i++) {
    F c[4];
    for (int s = 0; s < 4; s++) {
      int x = f.nd[i][s];
      c[s] = x == HOLE ? zemp(0) : x < 0 ? name[~x] : node[x];
    }
    node[i] = Hn(G_NODE, c, 4);
  }
  f.hdr[TR_X] = node.back();
}

static void forge_tree(WFile& f) {
#ifndef REAL
  memcpy(&f.tree[1], f.hdr, 512);
#endif
}

// q := q * (X - r) and q := q / (X - r).
static void add_root(VF& q, const F& r) {
  q.push_back(F0);
  for (size_t i = q.size() - 1; i > 0; i--) q[i] = q[i - 1] - r * q[i];
  q[0] = -(r * q[0]);
}
static void drop_root(VF& q, const F& r) {
  F carry = F0;
  for (size_t i = q.size(); i-- > 0;) {
    F c = q[i] + carry * r;
    q[i] = carry;
    carry = c;
  }
  if (carry != F0) abort();
  q.pop_back();
}

// A recorded value of epoch 0 that lies in bucket b.
static F member(int b, int skip = 0) {
  for (auto& t : L->tk)
    if (!t.k && t.e == 0)
      for (auto& x : t.tg)
        if (pev(honest.q[b].data(), honest.q[b].size(), x) == F0 && !skip--) return x;
  abort();
}

static int parent_of_bucket(const WFile& f, int b) {
  for (size_t i = 0; i < f.nd.size(); i++)
    for (int x : f.nd[i])
      if (x == ~b) return i;
  abort();
}

struct Attack {
  const char* name;
  std::function<void(WFile&)> edit;
};

static std::vector<Attack> attacks = {
    {"honest file (must pass)", [](WFile&) {}},
    {"honest file without handles (must pass)", [](WFile& f) { f.U.clear(); }},
    // Format
    {"no buckets", [](WFile& f) { f.q.clear(), f.U.clear(); }},
    {"empty bucket", [](WFile& f) { f.q[0].clear(); }},
    {"bucket of 4,097 words", [](WFile& f) { f.q[0].resize(4097, F1); }},
    {"a handle missing", [](WFile& f) { f.U.pop_back(); }},
    {"header word at p or above", [](WFile& f) { f.hdr[TR_X].l[3] = ~0ULL; }},
    {"bucket word at p or above", [](WFile& f) { f.q[0][3].l[3] = ~0ULL; }},
    {"handle word at p or above", [](WFile& f) { f.U[0][3].l[3] = ~0ULL; }},
    {"node that points forward", [](WFile& f) { f.nd[0][0] = f.nd.size() - 1; }},
    {"bucket number out of range", [](WFile& f) { f.nd[parent_of_bucket(f, 0)][0] = ~(int)f.q.size(); }},
    // Header
    {"file of the next epoch", [](WFile& f) { f = next_epoch; }},
    {"other starting word T'", [](WFile& f) { f.hdr[TR_START] += F1, forge_tree(f); }},
    {"other closing word T", [](WFile& f) { f.hdr[TR_NEXT] += F1, forge_tree(f); }},
    {"tree at depth 2", [](WFile& f) { f.hdr[TR_DEP] = fu(2), forge_tree(f); }},
    {"offset chosen by the builder", [](WFile& f) { f.hdr[TR_R0] += F1, forge_tree(f); }},
    {"secret offset with a false seed", [](WFile& f) { f.seeded = 1; }},
    {"flag full cleared", [](WFile& f) { f.hdr[TR_FULL] = F0, forge_tree(f); }},
    // Tree object
    {"byte of the tree object flipped", [](WFile& f) { f.tree[f.tree.size() / 2] ^= 1; }},
    {"tree object of the next epoch", [](WFile& f) { f.tree = next_epoch.tree; }},
    // Shape
    {"a prefix without a bucket",
     [](WFile& f) {
       for (int& x : f.nd[parent_of_bucket(f, 0)])
         if (x == ~0) x = HOLE;
       recommit(f), forge_tree(f);
     }},
    {"one bucket under two prefixes",
     [](WFile& f) {
       for (int& x : f.nd[parent_of_bucket(f, 1)])
         if (x == ~1) x = ~0;
       recommit(f), forge_tree(f);
     }},
    {"a bucket outside the tree",
     [](WFile& f) {
       F x = member(0);
       drop_root(f.q[0], x);
       f.q.push_back({-x, F1});
       recommit(f), forge_tree(f);
     }},
    {"a node outside the tree",
     [](WFile& f) {
       f.nd.insert(f.nd.end() - 1, f.nd[0]);
       recommit(f), forge_tree(f);
     }},
    {"a bucket below the greatest depth",
     [](WFile& f) {
       // Sixteen further levels above the root, each with empty buckets beside the path.
       for (int l = 0; l < 16; l++) {
         int b = f.q.size();
         f.q.push_back({F1});
         f.q.push_back({F1});
         f.nd.push_back({(int)f.nd.size() - 1, ~b, ~(b + 1), ~(b + 1)});
       }
       recommit(f), forge_tree(f);
     }},
    // Contents
    {"coefficient changed", [](WFile& f) { f.q[0][5] += F1; }},
    {"coefficient changed, no handles", [](WFile& f) { f.q[0][5] += F1, f.U.clear(); }},
    {"handle changed", [](WFile& f) { f.U[0][5] += F1; }},
    {"two buckets exchanged", [](WFile& f) { std::swap(f.q[0], f.q[1]), std::swap(f.U[0], f.U[1]); }},
    {"value removed, old root",
     [](WFile& f) {
       F root = f.hdr[TR_X];
       drop_root(f.q[0], member(0));
       recommit(f);
       f.hdr[TR_X] = root;
     }},
    {"value removed, new root", [](WFile& f) { drop_root(f.q[0], member(0)), recommit(f), forge_tree(f); }},
    {"value added, new root", [](WFile& f) { add_root(f.q[0], rnd()), recommit(f), forge_tree(f); }},
    {"value replaced, new root",
     [](WFile& f) { drop_root(f.q[0], member(0)), add_root(f.q[0], rnd()), recommit(f), forge_tree(f); }},
    {"value in two buckets, new root", [](WFile& f) { add_root(f.q[1], member(0)), recommit(f), forge_tree(f); }},
    {"two buckets scaled by c and 1/c, new root",
     [](WFile& f) {
       F c = fu(3), d = inv(c);
       for (auto& x : f.q[0]) x *= c;
       for (auto& x : f.q[1]) x *= d;
       recommit(f), forge_tree(f);
     }},
    {"bucket shaped to fail test CI, new root",
     [](WFile& f) {
       F c = {{0x6060606060606060, 0x6060606060606060, 0x6060606060606060, 0x2060606060606060}};
       std::fill(f.q[0].begin(), f.q[0].end() - 1, c);
       recommit(f), forge_tree(f);
     }},
    {"value moved to another bucket, new root",
     [](WFile& f) {
       F x = member(0);
       drop_root(f.q[0], x), add_root(f.q[1], x), recommit(f), forge_tree(f);
     }},
};

int main() {
  init();
  L = new Led;
  for (int b = 0; b < 3; b++) L->filler(3600, b), blk(*L, {});
  L->to(EL);
  L->filler(300, 9), blk(*L, {});
  L->to(2 * EL);
  honest = wfile(*L, 0);
  next_epoch = wfile(*L, 1);
  host_key = b2("test host key", "", 0);
  printf("epoch of 10,800 values: %zu buckets, %zu nodes, %zu B\n", honest.q.size(), honest.nd.size(),
         honest.bytes());
  int refused = 0;
  for (auto& a : attacks) {
    WFile f = honest;
    a.edit(f);
    const char* e = waccept(*L, 0, f, host_key);
    refused += e && !strstr(a.name, "must pass");
    printf("%-46s %s\n", a.name, e ? e : "ACCEPTED");
  }
  printf("%zu attacks, %d refused\n", attacks.size() - 2, refused);
  fflush(stdout);
  _exit(0);
}
