// circuit.h: a builder for relations. One description serves three times: it writes the glue, fills in the bits from a witness, or reads a witness from the bits.
#pragma once
#include <map>
#include "relation.h"

typedef std::array<u8, 64> Word;      // half a block. A hash value fills 62 bytes, and the last two are zero

// An affine form on n bits
struct Expr {
  Glue t; int n = 0;
  Expr operator+(const Expr& o) const { Expr r = *this; r.t.insert(r.t.end(), o.t.begin(), o.t.end()); r.n = std::max(n, o.n); return r; }
  Expr slice(int lo, int k) const {
    Expr r; r.n = k;
    for (Term x : t) { int a = std::max<int>(x.at, lo), b = std::min(x.at + x.n, lo + k); if (a >= b) continue;
      if (!x.spread) x.lo += a - x.at; x.at = a - lo; x.n = b - a; r.t.push_back(x); }
    return r;
  }
  Expr bit(int i) const { return slice(i, 1); }
  Expr shifted(int k) const { Expr r = *this; for (Term& x : r.t) x.at += k; r.n += k; return r; }
  Expr spread(int k) const { assert(n == 1); Expr r = *this; for (Term& x : r.t) x.spread = true, x.n = k; r.n = k; return r; }
};
inline Expr source(Term::Kind kind, int call, int lo, int n, int part = 0) { Term t{kind}; t.call = call; t.lo = lo; t.n = n; t.part = part; return {{t}, n}; }
inline Expr constant(u64 v, int n) { if (!v) return {{}, n}; Term t{Term::CONSTANT}; t.value = v; t.n = n; return {{t}, n}; }
inline Expr ones(int n) { return constant(1, 1).spread(n); }
inline Expr negate(const Expr& x) { return x + ones(x.n); }

struct Builder {
  Relation* rel = 0;                   // written, if given
  Assignment* as = 0;                  // filled from the witness, if given
  const Assignment* given = 0;         // read into the witness, if given; out then holds all outputs
  const u64* pub = 0; u8 (*ports)[64] = 0;
  std::vector<State> out;
  int total, calls = 0, small = 0;
  std::vector<int> room;               // calls whose rounds 0-7 are free for a wide product
  size_t room_used = 0;
  // For tests: the bits filled in at place number spoiled are altered, and all that follows is filled in from them. how: a bit to flip, or CLEAR or SET.
  // A site is an equation of the description; the turns of a loop share their sites. Site 0 is that of all copies
  enum { CLEAR = -1, SET = -2 };
  int places = 0, spoiled = -1, how = 0, site = 1; bool far = false;      // far: beyond the second step of a path, where no place is counted
  void spoil(u64* w, int n) { if (far || places++ != spoiled) return;
    for (int i = 0; i < n; i++) if (how < 0 ? (w[i >> 6] >> (i & 63) & 1) != (how == SET) : i == how % n) w[i >> 6] ^= 1ULL << (i & 63); }

  Builder(int total_, std::vector<int> room_) : total(total_), room(room_) {}
  Bits512 value(const Expr& x) { return evaluate(x.t, as ? *as : *given, out.data(), ports, pub); }
  // Inputs of calls enter the glue by whole lanes only. Any other read goes through a copy of the lane in spare bits.
  std::map<int, Term> copies;
  Term copy(int call, int lane) {
    auto [it, fresh] = copies.try_emplace(32 * call + lane); if (!fresh) return it->second;
    u64 v = as ? as->in[call].lane[lane] : 0; spoil(&v, 64); Term c = it->second = free_bits(64, v).t[0];
    if (rel) rel->glue.push_back({c, source(Term::IN, call, 64 * lane, 64).t[0]}), rel->site.push_back(0);
    return c;
  }
  void zero(const Expr& x) {
    assert(x.n <= GLUE_BITS); Glue g;
    for (const Term& t : x.t) {
      if (t.kind != Term::IN) { g.push_back(t); continue; }
      for (int i = 0, n = t.spread ? 1 : t.n; i < n;) {
        int from = t.lo + i, k = std::min(n - i, 64 - (from & 63)); Term u = t;
        if (t.spread || k < 64 || (t.at + i) & 63) { Term c = copy(t.call, from >> 6); u.kind = c.kind; u.part = c.part; u.call = c.call; u.lo = c.lo + (from & 63); }
        else { k = (n - i) & ~63; u.lo = from; }
        if (!t.spread) u.at = t.at + i, u.n = k;
        g.push_back(u); i += k;
      }
    }
    if (rel) rel->glue.push_back(g), rel->site.push_back(site++);
  }
  void equal(const Expr& x, const Expr& y) { zero(x + y); }

  // ---- spare bits: rounds 0-7 of a call for up to 512 products, one of rounds 8-11 for up to 64
  struct Slot { int call, round; Expr part(int p, int n) const { return source(Term::SPARE, call, 64 * round, n, p); } };
  Slot slot(int n) { if (n > 64) return {room.at(room_used++), 0}; int k = small++; assert(k < 4 * total); return {k / 4, 8 + k % 4}; }
  void put(const Slot& s, int p, const Bits512& v, int n) { for (int i = 0; 64 * i < n; i++) as->spare[s.call][s.round + i][p] = v.w[i]; }
  Expr product(const Slot& s, const Expr& a, const Expr& b, int n) {
    equal(s.part(SPARE_A, n), a); equal(s.part(SPARE_B, n), b);
    if (as) { Bits512 x = value(a), y = value(b); spoil(x.w, n); spoil(y.w, n); put(s, SPARE_A, x, n); put(s, SPARE_B, y, n); for (int i = 0; i < 8; i++) x.w[i] &= y.w[i]; put(s, SPARE_PRODUCT, x, n); }
    return s.part(SPARE_PRODUCT, n);
  }
  Expr times(const Expr& bit, const Expr& x) { return product(slot(x.n), bit.spread(x.n), x, x.n); }
  void equal_if(const Expr& bit, const Expr& x, const Expr& y) { zero(times(bit, x + y)); }
  void implies(const Expr& a, const Expr& b) { zero(times(a, negate(b))); }
  // n free bits
  template <class T> Expr free_bits(int n, T& v) {
    Slot s = slot(n); Expr x = s.part(SPARE_Y, n);
    if (as) as->spare[s.call][s.round][SPARE_Y] = v;
    if (given) v = value(x).w[0];
    return x;
  }
  // x + y on n bits: the sum and the carry out. The carry into bit i + 1 is (x_i + c_i)(y_i + c_i) + c_i
  std::pair<Expr, Expr> add(const Expr& x, const Expr& y, int n) {
    Slot s = slot(n); Expr c = s.part(SPARE_X, n);
    if (as) { Bits512 a = value(x), b = value(y), k; for (int i = 0; i + 1 < n; i++) k.flip(i + 1, a.bit(i) + b.bit(i) + k.bit(i) > 1); spoil(k.w, n); put(s, SPARE_X, k, n); }
    Expr p = product(s, x + c, y + c, n);
    equal(c, (p + c).slice(0, n - 1).shifted(1));
    return {s.part(SPARE_A, n) + s.part(SPARE_B, n) + c, (p + c).bit(n - 1)};
  }
  Expr greater(const Expr& x, const Expr& y, int n) { return add(x.slice(0, n), negate(y.slice(0, n)), n).second; }      // the bit x > y

  // ---- calls. A part of a block is either tied to a form or free; free bits take their values from a word of the witness
  struct Half { Expr tied; int lo = 0, hi = 512; u8* free = 0; };      // bits lo .. hi - 1 are tied, the others free
  static Half tied(const Expr& x) { return {x}; }
  static Half free_word(Word& w) { return {{}, 0, 0, w.data()}; }
  static Half free_value(Word& w) { return {{}, 496, 512, w.data()}; }      // a free hash value
  struct Call { int c; bool chained;
    Expr block(int lo, int n) const { Expr x = source(Term::IN, c, lo, n); return chained ? x + source(Term::OUT, c - 1, lo, n) : x; }
    Expr half(int h) const { return block(512 * h, 512); }
    Expr value(int h) const { return block(512 * h, 496); }
    Expr number(int n) const { return block(1024 + 8, n); }
    Expr digest() const { return source(Term::OUT, c, 0, 496); }
    Expr whole() const { return source(Term::OUT, c, 0, 512); } };
  // One block. last: lane 16 of the block, tied but for free bits of the number, whose value is number
  Call call(const Half& l, const Half& r, const Expr& last, bool chained = false, int free = 0, u64* number = 0) {
    Call k{calls++, chained}; assert(k.c < total);
    if (as) { State& s = as->in[k.c]; s = chained ? out[k.c - 1] : State{};
      for (int h = 0; h < 2; h++) { const Half& x = h ? r : l; Bits512 v = value(x.tied);
        if (x.free) for (int i = 0; i < 512; i++) if (i < x.lo || i >= x.hi) v.flip(i, (x.free[i >> 3] >> (i & 7) & 1) ^ v.bit(i));
        for (int i = 0; i < 8; i++) s.lane[8 * h + i] ^= v.w[i]; }
      s.lane[16] ^= value(last).w[0] ^ (free ? (*number & ((1ULL << free) - 1)) << 8 : 0); spoil(s.lane, 1600); out[k.c] = s; kp(out[k.c].lane); }
    if (given) { if (l.free) memcpy(l.free, value(k.half(0)).w, 64); if (r.free) memcpy(r.free, value(k.half(1)).w, 64); if (free) *number = value(k.number(free)).w[0]; }
    for (int h = 0; h < 2; h++) { const Half& x = h ? r : l; if (x.lo < x.hi) zero((k.half(h) + x.tied).slice(x.lo, x.hi - x.lo)); }
    Expr e = k.block(1024, 64) + last;
    zero(free ? e.slice(0, 8) + e.slice(8 + free, 56 - free).shifted(8) : e);
    zero(k.block(1088, 512));
    return k;
  }
  static Expr pad(int tag) { return constant(pad_lane(tag), 64); }
  static Expr pad(int tag, const Expr& number) { assert(number.n <= 40); return pad(tag) + number.shifted(8); }
  Call hash(int tag, const Half& l, const Half& r) { return call(l, r, pad(tag)); }
  // Four words in two blocks
  std::pair<Call, Call> hash4(int tag, const Half& a, const Half& b, const Half& c, const Half& d) { Call x = call(a, b, {{}, 64}), y = call(c, d, pad(tag), true); return {x, y}; }
  // A path from the value x; returns the root and the position
  std::pair<Expr, Expr> climb(int tag, Expr x, int steps, u64& position, Word* path) {
    Expr where{{}, steps}; if (given) position = 0;
    for (int i = 0, first = site; i < steps; i++) { site = first; far = i > 1;
      Slot s{calls, 0}; Expr bit = s.part(SPARE_A, 1);
      if (given) position |= value(bit).w[0] << i;
      Word cur{}; bool b = position >> i & 1; if (as) memcpy(cur.data(), value(x).w, 64);
      Call k = hash(tag, free_word(b ? path[i] : cur), free_word(b ? cur : path[i]));
      if (as) as->spare[k.c][0][SPARE_A] = b;
      equal(product(s, bit.spread(512), k.half(0) + k.half(1), 512), x + k.half(0));
      where = where + bit.shifted(i); x = k.digest();
    }
    far = false; return {x, where};
  }
};
