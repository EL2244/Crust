// The payment relation of the unmerged ledger, with static nullifiers, as a circuit of SHAKE128 calls.
#pragma once
#include "proof.h"

namespace ledger {
using namespace lp;
struct Word {  // 32 bytes
  u128 w[2] = {};
  bool operator==(const Word& o) const { return w[0] == o.w[0] && w[1] == o.w[1]; }
  bool operator<(const Word& o) const { return w[0] != o.w[0] ? w[0] < o.w[0] : w[1] < o.w[1]; }
};
constexpr int LEVELS = 14;
inline const u8 PID[32] = "unmerged ledger toy chain 00001";  // 31 bytes

// h with its tag last, outside the circuit.
struct Hash {
  u8 in[168]; int n = 0;
  Hash& operator()(const void* p, int len) { memcpy(in + n, p, len); n += len; return *this; }
  Hash& operator()(const Word& w) { return (*this)(&w, 32); }
  Word tag(const char* t, int len = 2) { (*this)(t, len); Word o; shake128(in, n, (u8*)&o, 32); return o; }
};
inline Word address_key(Word nk, Word ak, Word uw) { return Hash()(nk)(ak)(uw)(PID, 31).tag("pk"); }
inline Word owner_word(Word rcm, Word pk) { return Hash()(rcm)(pk).tag("ow"); }
inline Word commitment(Word ow, Word a, u8 j, u64 v) { Word c = Hash()(ow)(a)(&j, 1)(&v, 7)(PID, 31).tag("cm"); c.w[0] |= 1; return c; }
inline Word named(Word w) { w.w[0] = (w.w[0] & ~(u128)1) | (~w.w[0] >> 1 & 1); return w; }
inline Word nullifier_of(Word key, Word c, bool real) { u16 index = 0; return named(Hash()(key)(c)(PID, 31)(&index, 2).tag(real ? "nf" : "dm")); }
inline Word nullifier_key(Word nk, Word rcm, Word cm) {
  Word a = Hash()(nk)(cm).tag("k1"), b = Hash()(rcm)(cm).tag("k2");
  return {{a.w[0] ^ b.w[0], a.w[1] ^ b.w[1]}};
}
inline Word node(const Word* children, int height) { char t[3] = {'c', (char)height, 'T'}; return Hash()(children, 160).tag(t, 3); }

// The link computes in the signature's field: K = GF(2^64), and K[Z]/(Z^2 + Z + X^61).
inline u64 fold64(u128 p) { u64 h = p >> 64; h ^= h >> 63 ^ h >> 61 ^ h >> 60; return (u64)p ^ h ^ h << 1 ^ h << 3 ^ h << 4; }
inline u128 clmul(u64 a, u64 b) { return L(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0)).word(); }
inline u128 link_mul(u128 x, u128 y) {
  u128 p = clmul(x, y), q = clmul(x >> 64, y >> 64), s = clmul(x ^ x >> 64, y ^ y >> 64);
  return fold64(p ^ clmul(fold64(q), 1ull << 61)) | (u128)fold64(s ^ p) << 64;
}

struct Statement {
  int n = 2;
  u32 anchor = 0;
  Word root, plan, id;
  vector<Word> nullifiers, outputs;
  u128 y[10] = {}, c[5] = {}, mu[4] = {};
  u64 fee = 0;
  int64_t vbal = 0;
  Bytes bytes() const {
    Bytes b;
    auto put = [&](const void* p, size_t len) { b.insert(b.end(), (u8*)p, (u8*)p + len); };
    put(&anchor, 4); put(&root, 32); put(nullifiers.data(), 32 * n); put(&plan, 32); put(y, 160); put(c, 80); put(mu, 64);
    put(&id, 32); put(outputs.data(), 32 * n); put(&fee, 8); put(&vbal, 8);
    return b;
  }
};
struct Input {
  bool real = false;
  Word nk, rcm, plan, seed;       // seed: a dummy's s'
  u64 v = 0;
  u8 j = 0, place[LEVELS] = {};   // place: which child holds the value from below
  Word children[LEVELS][5];
};
struct Witness {
  Word ak, uw, theta, s;
  vector<Input> in;
  vector<Word> ow;
  vector<u64> v;                  // the outputs' values; v[0] is the change after the fee
  u64 w = 0, cap = 0;
  u32 last_anchor = 0;
  u128 g[5] = {};
};
inline Word plan_digest(const Witness& t, const vector<Word>& c, Word id) {
  int n = c.size();
  u16 real = 0;
  for (int i = 0; i < n; i++) real |= t.in[i].real << i;
  vector<Word> list = c;
  if (!real) list[0].w[0] ^= id.w[0], list[0].w[1] ^= id.w[1];
  while (n > 2 && list.size() > 1) {
    int take = std::min<int>(5, list.size());
    Word d = Hash()(list.data(), 32 * take).tag("D", 1);
    list.erase(list.begin(), list.begin() + take); list.insert(list.begin(), d);
  }
  char tag[2] = {(char)n, 'n'};
  return Hash()(t.theta)(list.data(), 32 * list.size())(t.ow[0])(&t.w, 7)(&t.cap, 7)(&t.last_anchor, 4)(&real, 2).tag(tag);
}

struct Relation {
  u128 nu[9];
  vector<Circuit::Term> nu_columns;  // element(nu_k e_u), computed once
  explicit Relation(const void* constant) {
    memcpy(nu, constant, sizeof nu);
    for (int k = 0; k < 9; k++) for (int u = 0; u < 128; u++) nu_columns.push_back(Circuit::of_bit(0, 0, link_mul(nu[k], (u128)1 << u)));
  }
  // Builds the circuit for a statement. With a witness it also fills in the words.
  Circuit build(const Statement& x, const Witness* given) const {
    Witness blank;
    blank.in.resize(x.n); blank.ow.resize(x.n); blank.v.resize(x.n);
    const Witness& t = given ? *given : blank;
    Circuit c;
    c.proving = given;
    c.terms.reserve(8192);
    u128 out[10] = {};
    using Call = Circuit::Call;
    auto pair = [&](const void* w) { return c.new_words(w, 2); };
    auto value = [&](int e) { return Word{{c.word[e], c.word[e + 1]}}; };
    auto use = [&](Call& k, int at, int e) { k.in[at].word = e; k.in[at + 1].word = e + 1; };
    auto fix = [&](Call& k, int at, const void* p, int len) { for (int i = 0; i < len; i++) k.in[(at + i) / 16].constant ^= (u128)((const u8*)p)[i] << 8 * ((at + i) % 16); };
    auto field = [&](Call& k, int at, int bit, int len) {  // bits placed from byte 'at', split at the chunk's end
      int room = 128 - 8 * (at % 16), first = std::min(len, room);
      k.in[at / 16].pieces.push_back({bit, first, 8 * (at % 16)});
      if (len > first) k.in[at / 16 + 1].pieces.push_back({bit + first, len - first, 0});
    };
    auto output_is_word = [&](int call, bool odd = false) {  // commits the output of a call
      if (odd && given) out[0] |= 1;
      int e = pair(out);
      for (int j = 0; j < 2; j++) { int q = c.new_equation(); c.add_output(q, call, j, !odd); c.add_word(q, e + j); if (odd && !j) c.add_constant(q, 1); }
      return e;
    };
    auto output_is_public = [&](int call, Word w, bool with_bit0) {
      for (int j = 0; j < 2; j++) { int q = c.new_equation(); c.add_output(q, call, j, with_bit0); c.add_constant(q, w.w[j] & ~(u128)(!j && !with_bit0)); }
    };
    auto note = [&](int ow, int j, int jbits, Circuit::Number v) {
      Call k; use(k, 0, ow);
      if (jbits >= 0) field(k, 64, jbits, 8); else fix(k, 64, &j, 1);
      field(k, 65, v.bit, 51); fix(k, 72, PID, 31);
      return k;
    };
    int ak = pair(&t.ak), uw = pair(&t.uw);
    vector<int> real, spent;
    vector<Circuit::Number> in_value, out_value;
    for (auto& i : t.in) {  // clause 1
      int r = c.new_bits(1, i.real), nk = pair(&i.nk), rcm = pair(&i.rcm), plan = pair(&i.plan);
      auto v = c.new_number(51, i.v);
      real.push_back(r); in_value.push_back(v);
      Call k; use(k, 0, nk); use(k, 2, ak); use(k, 4, uw); fix(k, 96, PID, 31);
      int pk = output_is_word(c.add_call(k, 127, "pk", 2, out));
      k = {}; use(k, 0, rcm); use(k, 2, pk);
      int ow = output_is_word(c.add_call(k, 64, "ow", 2, out));
      k = note(ow, 0, c.new_bits(8, i.j), v); use(k, 2, plan);
      int cm = output_is_word(c.add_call(k, 103, "cm", 2, out), true);
      k = {}; use(k, 0, nk); use(k, 2, cm);
      int k1 = c.add_call(k, 64, "k1", 2, out);
      Word kx{{out[0], out[1]}};
      k = {}; use(k, 0, rcm); use(k, 2, cm);
      int k2 = c.add_call(k, 64, "k2", 2, out);
      kx.w[0] ^= out[0]; kx.w[1] ^= out[1];
      Word zero, key = i.real ? kx : i.seed, slack{{key.w[0] ^ kx.w[0], key.w[1] ^ kx.w[1]}}, shown = i.real ? value(cm) : zero;
      int ekey = pair(&key), eslack = pair(&slack), ec = pair(&shown);
      spent.push_back(ec);
      vector<Circuit::Term> if_real, if_dummy;
      for (int j = 0; j < 2; j++) {
        int q = c.new_equation();  // key = kx, unless the input is a dummy
        c.add_word(q, ekey + j); c.add_output(q, k1, j); c.add_output(q, k2, j); if_dummy.push_back(Circuit::of_word(q, eslack + j));
        q = c.new_equation();      // c = r cm
        c.add_word(q, ec + j); if_real.push_back(Circuit::of_word(q, cm + j));
      }
      int q = c.new_equation();    // a dummy has v = 0
      for (int b = 0; b < 51; b++) if_dummy.push_back(Circuit::of_bit(q, v.bit + b, (u128)1 << b));
      k = {}; use(k, 0, ekey); use(k, 2, ec); fix(k, 64, PID, 31);
      for (int b = 0; b < 16; b++) if ((('n' ^ 'd') | ('f' ^ 'm') << 8) >> b & 1) k.in[6].pieces.push_back({r, 1, 8 + b});
      output_is_public(c.add_call(k, 97, "dm", 2, out), x.nullifiers[real.size() - 1], false);
      int below = -1;
      for (int h = 0; h < LEVELS; h++) {  // the value from below is the child that the four bits select
        int s = c.new_words(i.children[h], 10), e = c.new_bits(4, i.place[h] ? 1 << (i.place[h] - 1) : 0), qs[2];
        for (int j = 0; j < 2; j++) { qs[j] = c.new_equation(); c.add_word(qs[j], s + j); if (h) c.add_output(qs[j], below, j); else c.add_word(qs[j], cm + j); }
        for (int m = 1; m < 5; m++) {
          vector<Circuit::Term> terms;
          for (int j = 0; j < 2; j++) terms.push_back(Circuit::of_word(qs[j], s + j)), terms.push_back(Circuit::of_word(qs[j], s + 2 * m + j));
          for (int m2 = m + 1; m2 < 5; m2++) { auto one = c.new_single(); terms.push_back(Circuit::of_bit(one.eq, e + m2 - 1, one.mask)); }
          c.new_slot({e + m - 1}, false).terms = terms;
        }
        k = {};
        for (int j = 0; j < 10; j++) k.in[j].word = s + j;
        char tag[3] = {'c', (char)(h + 1), 'T'};
        below = c.add_call(k, 160, tag, 3, out);
      }
      Word off{{i.real || !given ? 0 : out[0] ^ x.root.w[0], i.real || !given ? 0 : out[1] ^ x.root.w[1]}};
      int eoff = pair(&off);
      for (int j = 0; j < 2; j++) { int p = c.new_equation(); c.add_output(p, below, j); c.add_constant(p, x.root.w[j]); if_dummy.push_back(Circuit::of_word(p, eoff + j)); }
      c.new_slot({r}, false).terms = if_real;
      c.new_slot({r}, true).terms = if_dummy;
    }
    vector<int> ow;
    for (int j = 0; j < x.n; j++) {  // clause 3
      ow.push_back(pair(&t.ow[j])); out_value.push_back(c.new_number(51, t.v[j]));
      Call k = note(ow[j], j, -1, out_value[j]); fix(k, 32, &x.plan, 32);
      output_is_public(c.add_call(k, 103, "cm", 2, out), x.outputs[j], false);
    }
    auto w = c.new_number(51, t.w), cap = c.new_number(51, t.cap), last = c.new_number(32, t.last_anchor);
    c.adder(c.known(x.fee), out_value[0], w, 51);
    c.adder(c.known(x.fee), c.new_number(51, t.cap - x.fee), cap, 51);
    c.adder(cap, c.new_number(51, t.w - t.cap), w, 51);
    c.adder(c.known(x.anchor), c.new_number(32, t.last_anchor - x.anchor), last, 32);
    auto total = [&](vector<Circuit::Number> list) {
      auto s = list[0];
      for (size_t i = 1; i < list.size(); i++) { auto z = c.new_number(55, s.value + list[i].value); c.adder(s, list[i], z, 55); s = z; }
      return s;
    };
    out_value[0] = w;  // both sums are below 2^55 and |vbal| < 2^51, so equality modulo 2^56 is equality
    c.adder(c.known(x.vbal), total(out_value), total(in_value), 56, true);
    int none = real[0];  // clause 4: 'none' becomes the product of the 1 + r_i
    for (int i = 1; i < x.n; i++) {
      int p = c.new_bits(1, given && (i > 1 ? c.bit(none) : !c.bit(none)) && !c.bit(real[i]));
      auto e = c.new_single();
      c.add_bit(e.eq, p, e.mask);
      auto& s = c.new_slot({real[i]}, true);
      s.terms.push_back(Circuit::of_bit(e.eq, none, e.mask));
      if (i == 1) s.terms.push_back(Circuit::of_constant(e.eq, e.mask));
      none = p;
    }
    Word first = value(spent[0]);
    if (c.bit(none)) first.w[0] ^= x.id.w[0], first.w[1] ^= x.id.w[1];
    int efirst = pair(&first);
    for (int j = 0; j < 2; j++) { int q = c.new_equation(); c.add_word(q, efirst + j); c.add_word(q, spent[0] + j); c.add_bit(q, none, x.id.w[j]); }
    spent[0] = efirst;
    while (x.n > 2 && spent.size() > 1) {
      int take = std::min<int>(5, spent.size());
      Call k;
      for (int i = 0; i < take; i++) use(k, 2 * i, spent[i]);
      int d = output_is_word(c.add_call(k, 32 * take, "D", 1, out));
      spent.erase(spent.begin(), spent.begin() + take); spent.insert(spent.begin(), d);
    }
    Call k; use(k, 0, pair(&t.theta));
    int at = 2;
    for (int e : spent) use(k, at, e), at += 2;
    use(k, at, ow[0]); at = 16 * at + 32;
    field(k, at, w.bit, 51); field(k, at + 7, cap.bit, 51); field(k, at + 14, last.bit, 32);
    for (int i = 0; i < x.n; i++) k.in[(at + 18) / 16].pieces.push_back({real[i], 1, 8 * ((at + 18) % 16) + i});
    char tag[2] = {(char)x.n, 'n'};
    output_is_public(c.add_call(k, at + 20, tag, 2, out), x.plan, true);
    int g = c.new_words(t.g, 5);  // clause 5
    k = {}; use(k, 0, pair(&t.s));
    int pad = c.add_call(k, 32, "pad", 3, out);
    for (int j = 0; j < 10; j++) {
      int q = c.new_equation();
      c.add_output(q, pad, j); c.add_constant(q, x.y[j]);
      if (j < 5) c.add_word(q, g + j);
      else for (int i = 0; i < 640; i++) { auto term = nu_columns[128 * (j - 5) + i]; term.eq = q; term.index = 128 * g + i; c.terms.push_back(term); }
    }
    vector<L> column(512);
    for (int i = 0; i < 512; i++) column[i] = L(link_mul(x.mu[i / 128], (u128)1 << i % 128));
    vector<L> image(512);
    fields().to_element.apply(column.data(), image.data(), 512);
    for (int j = 0; j < 5; j++) {
      int q = c.new_equation();
      c.add_constant(q, x.c[j]); c.add_word(q, g + j);
      if (j < 2) c.add_word(q, ak + j);
      else for (int i = 0; i < 256; i++) { int m = 128 * (j - 2) + i; c.terms.push_back({Circuit::BIT, q, 128 * ak + i, 0, column[m].word(), image[m]}); }
    }
    return c;
  }
};
}  // namespace ledger
