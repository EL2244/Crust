// The parameter table of Section C, and the encodings of instances.
#pragma once
#include <string>

#include "pasta.h"

enum Side : u8 { COLUMN, ROW };
static Side opposite(Side s) { return s == COLUMN ? ROW : COLUMN; }

// floor(x tau^(2 layers) beta^2) or slightly less, for x in tenths and tau^2 = 128 s^2 / pi
static u128 height_bound(int tenths, u64 cap2, int layers = 1) {
  const u128 numerator = (u128)3359232 * 1000000000000ULL, pi = 314159265358980ULL;  // rounded up
  u128 bound = (u128)tenths * cap2;
  for (int i = 0; i < layers; i++) bound = bound * numerator / pi;
  return bound / 10;
}

struct Identifier {
  int level = 0;
  u64 cap2 = 0;          // beta^2
  int scale_tenths = 0;  // b^2 = scale_tenths beta^2 / 10
  // the rest describes a merge
  Side side = COLUMN;
  int arity = 0, digits = 0, base = 0;
  int claim_bits = 32;   // cap on the coefficients of the output's claim
  bool turning = false;  // three challenges, as in Proposition 11
  bool tensor = false;   // the test of Corollary 15; the claim counts as a row claim
  bool late = false;     // admits late openings modulo the Pallas ideal
  std::map<int, u128> eta2;  // the admitted children, with their bounds
  Digest digest{};
};

constexpr int PIECE_BITS = 32;  // cap on the coefficients of v_ij
constexpr int EXTRA_BITS = 40;  // cap on the coefficients of the extra rows in m_1
constexpr int MAX_LATE = 8;     // late openings per input

struct Table {
  std::string name;
  int rows, columns, rank;  // n_1, n_2 and the module rank
  Digest seed{};
  Key key;
  std::vector<Identifier> ids;

  Table(std::string name, int rows, int columns, int rank)
      : name(name), rows(rows), columns(columns), rank(rank) {
    seed = hash(Bytes(name.begin(), name.end()));
    int r = 0;
    key = Key(rank, rows * columns, [&] { return key_row(seed, r++, rows * columns); });
  }
  u64 coefficients() const { return (u64)D * rows * columns; }
  int psi_length(Side s) const { return s == COLUMN ? columns : rows; }
  int claim_length(const Identifier& id) const { return id.tensor ? 1 : psi_length(opposite(id.side)); }

  int add(const Identifier& id) { return ids.push_back(id), ids.size() - 1; }
  // admit a child with eta^2 = x tau^2 beta^2, for the child's cap beta
  void admit(int parent, int child, int tenths) {
    ids[parent].eta2[child] = height_bound(tenths, ids[child].cap2, ids[parent].tensor ? 2 : 1);
  }

  // log2 of the radius at scale b, for gamma = 2^2.5
  static double log_radius(const Identifier& id) {
    return 2.5 + 0.38 + 3.88 + 2.76 + std::log2(id.cap2 * (id.scale_tenths / 10.0)) / 2;
  }

  // Rules 1 to 3, a radius below q, and the bounds that keep the arithmetic exact. Rule 4 holds
  // because a table has one key and every digest covers the whole table.
  bool obeys_rules() const {
    if (rows % 8 || columns % 8 || std::max(rows, columns) > 256 || rows * columns > 4096) return false;
    for (const Identifier& id : ids) {
      if (id.scale_tenths < 10 || id.cap2 >> 48 || id.claim_bits > (id.tensor ? 48 : 40)) return false;
      if (id.level && log_radius(id) >= std::log2(Q)) return false;
      if (id.level && (id.arity < 1 || id.digits < 1 || id.base < 1 || id.base % 2 == 0)) return false;
      if (id.level && id.arity * id.digits > 1024) return false;
      if (id.level && id.arity * id.digits * std::pow(id.base, id.digits - 1) > 1 << 19) return false;
      if (id.tensor && (id.digits != 1 || id.late || id.turning || id.side != ROW)) return false;
      for (auto& [index, eta2] : id.eta2) {
        const Identifier& child = ids[index];
        if (child.level >= id.level || eta2 >> 80) return false;
        if (child.level && child.side == id.side && (!id.turning || child.tensor)) return false;
        if (id.tensor) {  // Corollary 15: fresh inputs at scale 21 beta
          if (child.level || child.scale_tenths < 4410 || eta2 > height_bound(460, child.cap2, 2)) return false;
        } else if (4 * eta2 > height_bound(child.scale_tenths, child.cap2)) {
          return false;
        }
      }
    }
    return true;
  }

  // Fixes the digests. Each covers the protocol, the key, the global parameters and all entries.
  void seal() {
    if (!obeys_rules()) abort();
    std::string text = "two-call lattice merge, d 256, q 2^40 - 687, s 16.2, w 27, P 2^130, " + name;
    Bytes all(text.begin(), text.end());
    put(all, seed), put(all, rows), put(all, columns), put(all, rank);
    for (const Identifier& id : ids) {
      for (int x : {id.level, id.scale_tenths, (int)id.side, id.arity, id.digits, id.base, id.claim_bits,
                    id.turning + 2 * id.tensor + 4 * id.late, (int)id.eta2.size()})
        put(all, x);
      put(all, id.cap2);
      for (auto& [index, eta2] : id.eta2) put(all, index), put(all, eta2);
    }
    Digest whole = hash(all);
    for (int i = 0; i < (int)ids.size(); i++) {
      Bytes entry(whole.begin(), whole.end());
      put(entry, i);
      ids[i].digest = hash(entry);
    }
  }
};

struct Instance {
  uint16_t id = 0;
  Vec commitment;  // U
  Digest d1{}, d2{};
  Vec claim;  // u
#ifdef FLOAT_BOUND
  double bound = 0;  // the shortcut: the instance names its own beta
#endif
};

// What a merge takes: an instance and its late openings
struct Input {
  Instance instance;
  std::vector<LateOpening> late;
};

// An instance is its index in the table, U and, above level 0, d_1, d_2 and u.
static void put_instance(Bytes& out, const Table& table, const Instance& x) {
  put(out, x.id);
#ifdef FLOAT_BOUND
  put(out, x.bound);
#endif
  put_commitment(out, x.commitment);
  if (table.ids[x.id].level) put(out, x.d1), put(out, x.d2), put_small(out, x.claim);
}

// Late openings are their number and, for each, the point r and the row u'.
static void put_late(Bytes& out, const std::vector<LateOpening>& late) {
  put(out, (u8)late.size());
  for (const LateOpening& opening : late) {
    put_field(out, opening.point);
    for (const Fp& y : opening.values) put_field(out, y);
  }
}

static Bytes encode(const Table& table, const Input& input) {
  Bytes out;
  out.reserve(1 << 16);
  put_instance(out, table, input.instance);
  put_late(out, input.late);
  return out;
}

// The side is the parent's, which fixes the length of a late opening.
static bool decode(const Table& table, Side side, const Bytes& bytes, Input& input) {
  Reader in(bytes);
  Instance& x = input.instance;
  x.id = in.get<uint16_t>();
  if (!in.ok || x.id >= table.ids.size()) return false;
#ifdef FLOAT_BOUND
  x.bound = in.get<double>();
#endif
  const Identifier& id = table.ids[x.id];
  x.commitment = get_commitment(in, table.rank);
  if (id.level) {
    x.d1 = in.get<Digest>(), x.d2 = in.get<Digest>();
    x.claim = get_small<i64>(in, table.claim_length(id), id.claim_bits);
  }
  int count = in.get<u8>();
  if (count > MAX_LATE) return false;
  input.late.resize(count);
  for (LateOpening& opening : input.late) {
    opening.point = get_field(in);
    opening.values.resize(8 * table.psi_length(side));
    for (Fp& y : opening.values) y = get_field(in);
  }
  return in.done();
}

// ---- The tables of Lemma 7.

// Narrow merges at levels 1 to 'levels', on both sides. Entry 0 is the fresh identifier.
struct NarrowTable : Table {
  int levels;
  int merge(int level, Side side, bool turning = false) const { return 4 * level - 3 + 2 * turning + side; }

  NarrowTable(int rows, int columns, int rank, int levels, int scale_tenths = 100)
      : Table("narrow " + std::to_string(rows) + "x" + std::to_string(columns), rows, columns, rank),
        levels(levels) {
    Identifier id;
    id.cap2 = 68 * 68 * coefficients(), id.scale_tenths = scale_tenths;
    add(id);
    id.arity = id.digits = 2, id.base = 13, id.late = true;
    for (id.level = 1; id.level <= levels; id.level++)
      for (int kind = 0; kind < 4; kind++) {
        id.side = Side(kind % 2), id.turning = kind / 2;
        int parent = add(id);
        for (int child = 0; child <= 4 * (id.level - 1); child++)
          if (!child || id.turning || ids[child].side != id.side) admit(parent, child, 25);
      }
  }
};
