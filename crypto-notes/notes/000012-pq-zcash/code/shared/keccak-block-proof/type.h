// type.h: a payment type, compiled from the constraint program of a parameter set. Prover and verifier share it.
// The build names the set's folder: its program.h gives the file format, and its words.h the records and their public words.
#pragma once
#include <map>
#include <stdexcept>
#include SET_PROGRAM
#include SET_WORDS
#include "opening.h"
namespace block {
#ifdef SET_BASE
inline u32 columnKey(const Wire& w) { return w.src; }
#else
inline u32 columnKey(const Wire& w) { return w.k; }
#endif
#ifdef SET_A
enum { JOINED = 2 * TQ, MESSAGE_BITS = YB + 1 };   // the rows that are joined with the message row
inline u32 columnBlocks(int beta) { return nb(beta); }
#else
enum { JOINED = TQ, MESSAGE_BITS = 14 };
inline u32 columnBlocks(int beta) { return beta + 1; }
#endif
#ifdef MIDDLE
enum { EXTRA = 1 };   // a column has nine tests, and step 1 draws one more challenge, which weighs the ninth through the program's last five maps
inline u16 position(u16 x) { return x % SWD; }
inline void setExtra(F c) { pw_kap = GF_{c.lo(), c.hi()}; }
#else
enum { EXTRA = 0 };
inline u16 position(u16 x) { return x; }   // paths read only the low bits
inline void setExtra(F) {}
#endif
const int QBITS = lg(TQ);
inline F toF(K k) { return F(u64(k), u64(k >> 64)); }
inline F toF(GF_ k) { return F(u64(k[0]), u64(k[1])); }
enum WireKind : u32 { VIEW, SUM, WORD, COLUMN_WORD, MESSAGE_WORD, MODULUS_WORD };

/// A lane of In is a constant, plus the bits of a place if it has one.
struct InLane { u32 place = NOL; u64 c = 0; };
/// Products of one depth that share a factor: a is that factor, and b sums the others under their weights.
struct Group { u32 at, a, b0, nb; };
struct Other { u32 wire, product; };
struct Depth {
  int bits = 0;                      // log2 of the length of the vectors a and b
  std::vector<Group> groups; std::vector<Other> others;
  std::vector<u32> joined;           // sums whose products have fixed positions
  std::vector<u32> sums, rows;       // the sums of this depth, last first, and the rows that enter here
  std::vector<u32> wires, products;  // what holds a weight when this depth closes
};
/// Lanes read by views through one half of one map: the view's number, and the lane's call (Out) or place (In).
struct Reads { u32 map, half, lane; std::vector<u32> view, at; };

struct Type {
  Prog G; Digest id;
  u32 calls, places = 0, nw, rows; int callBits, rowBits;
  long xAt, bodyAt;                          // where the program's input holds the points and the body
  std::vector<InLane> in;                    // by 25 call + lane
  std::vector<u32> laneOf;                   // by place
  std::vector<u8> depth;                     // by wire
  Depth level[4];
  // Products of depth 1 with the large families of words sit at fixed positions: word k of a family at position at + k, beside the wire a[k].
  struct Family { u32 at = 0; std::vector<u32> a, keys; } column, message, modulus;   // a[k] is NOL where word k has no product
  std::vector<Reads> outReads, inReads;      // views are numbered as wires; lane row j is view nv + j, and the quads follow
  // A quad is four views of one lane, with consecutive column keys and no other use. It counts as one view, whose map is a combination of four.
  static const u32 QUAD = NOL - 1; u32 nv, quadMap[4] = {NOL}; std::vector<u32> quads;   // wires from nv on carry no weight of their own
  std::vector<std::pair<u32, F>> constants;  // what views take from constant lanes
  std::vector<u32> words;                    // the wires of kind WORD
  std::vector<u32> byLane[25][2];            // for lane l: the calls whose In has a place there, and the places
  std::vector<u32> constCall[25]; std::vector<u64> constValue[25];

  F image(u32 map, int i) const { return map ? toF(G.mp[128 * map + i]) : F::x(i); }
  bool weighed(u32 map) const { return EXTRA && map + 5 >= G.mp.size() / 128; }
  F image(u32 map, int i, F extra) const { return weighed(map) ? extra * image(map, i) : image(map, i); }
  F apply(u32 map, int half, u64 x) const { F s; for (; x; x &= x - 1) s += image(map, 64 * half + __builtin_ctzll(x)); return s; }
  bool large(u32 w) const { return G.w[w].t >= COLUMN_WORD; }
  /// The column that a key of the column family, or of the modulus family, belongs to.
  static u32 columnOf(u32 key, int low) { return (key >> low) & ((1 << QBITS) - 1); }

  explicit Type(const char* path) {
    FILE* f = fopen(path, "rb"); if (!f) throw std::runtime_error("no program");
    Bytes raw; for (int c; (c = fgetc(f)) != EOF;) raw.push_back(c);
    fclose(f); u64 n = raw.size(); raw.insert(raw.end(), (u8*)&n, (u8*)&n + 8); id = bytesDigest(10, raw); G.file(path, 0);
    calls = G.ncall; callBits = std::max(4, lg(calls)); nw = G.w.size(); rows = G.az.size() - 1 + G.fx.size(); rowBits = lg(rows);
    bodyAt = ((G.rec - blen(G.beta)) & ~63L); xAt = bodyAt - 320;
    findPlaces(); findQuads(); groupProducts(); listReads();
  }
  /// The number of rows that are wires; their wires are G.az[j], and the joined rows come first.
  size_t wireRows() const { return G.az.size() - 1; }

 private:
  void findPlaces() {
    const u32 OWN = NOL - 1; in.assign(25 * calls, InLane{OWN, 0}); std::vector<u32> source(25 * calls, NOL);
    auto at = [](u32 lane) { return lane / 2; };
    for (auto& h : G.h) {
      if (h.t == 0) in[at(h.d)] = {OWN, 0}, source[at(h.d)] = NOL;
      if (h.t == 3) for (int i = 0; i < 8; i++) for (u32 l : {h.d, h.b}) in[at(l) + i] = {OWN, 0}, source[at(l) + i] = NOL;
      if (h.t != 1) continue;
      InLane r{NOL, h.c}; u32 src = NOL; bool own = false;
      for (u32 l : {h.a, h.b}) {
        if (l == NOL) continue;
        if (l & 1 || l == h.d) { own = true; continue; }
        u32 s = in[at(l)].place == OWN ? at(l) : source[at(l)];
        r.c ^= in[at(l)].c;
        if (s != NOL) { own |= src != NOL; src = s; }
      }
      if (own) r = {OWN, 0}, src = NOL;
      in[at(h.d)] = r; source[at(h.d)] = src;
    }
    for (u32 i = 0; i < 25 * calls; i++) if (in[i].place == OWN) in[i].place = places++, laneOf.push_back(i);
    for (u32 i = 0; i < 25 * calls; i++) {
      if (source[i] != NOL) { if (source[i] >= i) throw std::runtime_error("a copy of a later lane"); in[i].place = in[source[i]].place; }
      if (in[i].place != NOL) byLane[i % 25][0].push_back(i / 25), byLane[i % 25][1].push_back(in[i].place);
      if (in[i].c) constCall[i % 25].push_back(i / 25), constValue[i % 25].push_back(in[i].c);
    }
  }
  void findQuads() {
    std::vector<u32> uses(nw), view(size_t(columnBlocks(G.beta)) << (6 + QBITS), NOL), number(nw); std::vector<bool> last(nw);
    for (u32 w : G.X) uses[w]++;
    for (auto& l : G.L) uses[l.w]++;
    for (auto& p : G.P) { uses[p.u]++; uses[p.v]++; if (G.w[p.v].t == COLUMN_WORD && columnKey(G.w[p.v]) < view.size()) view[columnKey(G.w[p.v])] = p.u; }
    for (u32 w : G.az) uses[w]++;
    for (u32 x = 0; x < view.size() / 4; x++) {
      bool quad = true;
      for (int j = 0; j < 4 && quad; j++) {
        u32 w = view[4 * x + j]; if (w == NOL) { quad = false; break; }
        auto &q = G.w[w], &f = G.w[view[4 * x]]; quad = q.t == VIEW && uses[w] == 1 && q.ln[0] == f.ln[0] && q.ln[1] == f.ln[1] && q.ln[2] == NOL && q.ln[3] == NOL;
        for (u32 l : {q.ln[0], q.ln[1]}) quad &= l == NOL || l & 1 || !in[l / 2].c;
        if (quadMap[0] != NOL) quad &= q.map == quadMap[j];
      }
      if (!quad) continue;
      quads.push_back(x); for (int j = 0; j < 4; j++) quadMap[j] = G.w[view[4 * x + j]].map, last[view[4 * x + j]] = true;
    }
    std::vector<Wire> order;
    for (int pass : {0, 1}) { for (u32 w = 0; w < nw; w++) if ((last[w] || large(w)) == pass) number[w] = order.size(), order.push_back(G.w[w]); if (!pass) nv = order.size(); }
    G.w = order; for (u32& w : G.X) w = number[w];
    for (auto& l : G.L) l.w = number[l.w];
    for (auto& p : G.P) p.u = number[p.u], p.v = number[p.v];
    for (u32& w : G.az) w = number[w];
  }
  void groupProducts() {
    depth.assign(nw, 0); std::vector<u8> pd(G.P.size()); std::vector<u32> byDepth[4];
    for (u32 w = 0; w < nw; w++) {
      auto& q = G.w[w]; if (q.t == WORD) words.push_back(w);
      if (q.t != SUM) continue;
      int d = 0;
      for (u32 j = 0; j < q.nx; j++) d = std::max<int>(d, depth[G.X[q.x0 + j]]);
      for (u32 j = 0; j < q.nl; j++) d = std::max<int>(d, depth[G.L[q.l0 + j].w]);
      for (u32 p = q.p0; p < q.p0 + q.np; p++) d = std::max<int>(d, pd[p] = 1 + std::max(depth[G.P[p].u], depth[G.P[p].v]));
      if (d > 3) throw std::runtime_error("depth above 3");
      depth[w] = d;
    }
    // The products of the joined rows and of the message row pair a wire of depth 0 with a large word, and no other wire reads these words.
    column.a.assign(size_t(columnBlocks(G.beta)) << (6 + QBITS), NOL); if (JOINED > TQ) modulus.a.assign(size_t(columnBlocks(G.beta)) << (3 + QBITS), NOL);
    std::vector<bool> joined(nw);
    for (size_t j = 0; j < G.az.size(); j++) {
      if (j >= JOINED && j + 1 < G.az.size()) continue;
      auto& q = G.w[G.az[j]]; joined[G.az[j]] = true; bool last = j >= JOINED;
      if (q.t != SUM || depth[G.az[j]] != 1 || (last && q.k + q.nx + q.nl)) throw std::runtime_error("joined row");
      for (u32 p = q.p0; p < q.p0 + q.np; p++) {
        u32 a = G.P[p].u; auto& b = G.w[G.P[p].v]; Family& f = last ? message : j < TQ ? column : modulus; u32 key = j < TQ ? columnKey(b) : b.k;
        if (large(a) || b.t != (last ? MESSAGE_WORD : j < TQ ? COLUMN_WORD : MODULUS_WORD)) throw std::runtime_error("joined row");
        if (last) f.a.resize(std::max<size_t>(f.a.size(), key + 1), NOL); else if (columnOf(key, j < TQ ? 6 : 3) != j % TQ) throw std::runtime_error("key");
        if (f.a.at(key) != NOL) throw std::runtime_error("key");
        f.a[key] = a;
      }
    }
    auto unread = [&](u32 w) { if (joined[w]) throw std::runtime_error("a joined row is read"); };
    for (u32 w : G.X) unread(w);
    for (auto& l : G.L) unread(l.w);
    for (auto& p : G.P) unread(p.u), unread(p.v);
    if (message.a.size() > 1 << MESSAGE_BITS) throw std::runtime_error("message");
    message.at = (column.a.size() + (1 << MESSAGE_BITS) - 1) >> MESSAGE_BITS << MESSAGE_BITS; modulus.at = (message.at + message.a.size() + 511) & ~511u;
    std::vector<bool> used(modulus.at + modulus.a.size());   // message words vanish where they have no product, and the others past column TQ
    for (Family* f : {&column, &message, &modulus}) for (u32 k = 0; k < f->a.size(); k++) {
      if (f->a[k] < nv) f->keys.push_back(k);
      used[f->at + k] = f == &message ? f->a[k] != NOL : columnOf(k, f == &column ? 6 : 3) < TQ;
    }
    // Which wires and products can hold a weight, depth by depth.
    std::vector<bool> hasW(nw), hasP(G.P.size());
    for (int d = 3; d >= 0; d--) {
      Depth& L = level[d];
      for (size_t j = 0; j < wireRows(); j++) if (depth[G.az[j]] == d) L.rows.push_back(j), hasW[G.az[j]] = true;
      for (u32 w = nw; w--;) {
        auto& q = G.w[w];
        if (!hasW[w] || q.t != SUM || depth[w] != d) continue;
        L.sums.push_back(w); hasW[w] = false;
        for (u32 j = 0; j < q.nx; j++) hasW[G.X[q.x0 + j]] = true;
        for (u32 j = 0; j < q.nl; j++) hasW[G.L[q.l0 + j].w] = true;
        if (joined[w]) { L.joined.push_back(w); L.sums.pop_back(); continue; }
        for (u32 p = q.p0; p < q.p0 + q.np; p++) { hasP[p] = true; if (large(G.P[p].u) || large(G.P[p].v)) throw std::runtime_error("large word"); }
      }
      if (!d) break;
      std::map<u32, std::vector<u32>> touch; std::vector<u32> order;
      for (u32 p = 0; p < G.P.size(); p++) if (hasP[p] && pd[p] == d) touch[G.P[p].u].push_back(p), touch[G.P[p].v].push_back(p);
      for (u32 w = 0; w < nw; w++) if (hasW[w]) { L.wires.push_back(w); if (large(w)) throw std::runtime_error("large word"); }
      for (auto& t : touch) order.push_back(t.first);
      // A greedy cover of the products by shared factors: first those that still cover several products.
      u32 at = 0; auto next = [&] { while (d == 1 && at < used.size() && used[at]) at++; return at++; };
      std::stable_sort(order.begin(), order.end(), [&](u32 a, u32 b) { return touch[a].size() > touch[b].size(); });
      for (size_t least : {2, 1}) for (u32 a : order) {
        std::vector<u32> open; for (u32 p : touch[a]) if (hasP[p] && (open.empty() || open.back() != p)) open.push_back(p);
        if (open.size() < least) continue;
        L.groups.push_back({next(), a, u32(L.others.size()), u32(open.size())}); hasW[a] = true;
        for (u32 p : open) { u32 b = G.P[p].u == a ? G.P[p].v : G.P[p].u; L.others.push_back({b, p}); hasP[p] = false; hasW[b] = true; }
      }
      for (u32 p = 0; p < G.P.size(); p++) if (hasP[p]) L.products.push_back(p);
      if (d == 1) { at = std::max<u32>(at, used.size()); for (Family* f : {&column, &message, &modulus}) for (u32 k : f->keys) hasW[f->a[k]] = true; }
      L.bits = std::max(2, lg(at));
    }
  }
  void listReads() {
    std::map<std::array<u32, 3>, u32> outAt, inAt;
    auto add = [&](u32 view, u32 map, u32 half, std::vector<u32> lanes, u64 c) {
      bool used = map == QUAD; for (int i = 0; i < 64 && !used; i++) used = !image(map, 64 * half + i).zero();
      if (!used) return;
      std::vector<u32> pl;
      for (u32 l : lanes) {
        if (l == NOL) continue;
        if (l & 1) {
          auto r = outAt.emplace(std::array<u32, 3>{map, half, l / 2 % 25}, outReads.size());
          if (r.second) outReads.push_back({map, half, l / 2 % 25});
          outReads[r.first->second].view.push_back(view); outReads[r.first->second].at.push_back(l / 50);
        } else {
          c ^= in[l / 2].c; u32 p = in[l / 2].place; if (p == NOL) continue;
          auto i = std::find(pl.begin(), pl.end(), p); if (i == pl.end()) pl.push_back(p); else pl.erase(i);
        }
      }
      for (u32 p : pl) {
        auto r = inAt.emplace(std::array<u32, 3>{map, half, 0}, inReads.size());
        if (r.second) inReads.push_back({map, half, 0});
        inReads[r.first->second].view.push_back(view); inReads[r.first->second].at.push_back(p);
      }
      if (c && weighed(map)) throw std::runtime_error("a constant under a weighed map");
      if (c) constants.push_back({view, apply(map, half, c)});
    };
    for (u32 w = 0; w < nv; w++) if (G.w[w].t == VIEW) for (int h = 0; h < 2; h++) add(w, G.w[w].map, h, {G.w[w].ln[2 * h], G.w[w].ln[2 * h + 1]}, 0);
    for (u32 j = 0; j < G.fx.size(); j++) for (int h = 0; h < 2; h++) add(nv + j, 0, h, {G.fx[j].ln[2 * h], G.fx[j].ln[2 * h + 1], G.fx[j].ln[4 + h]}, u64(G.fx[j].c >> (64 * h)));
    for (u32 j = 0; j < quads.size(); j++) { auto& q = G.w[column.a[4 * quads[j]]]; add(nv + G.fx.size() + j, QUAD, 0, {q.ln[0], q.ln[1]}, 0); }
  }
};

/// The weights that a closing leaves. The cross rounds y fold the top bits first, and keep = 1 or 4 entries remain.
/// a_j weighs gamma times the y of its set bits, and b_j weighs alpha times the y of its clear bits.
struct Closing { Vec y, alpha, gamma; F pi = 1; };   // pi is the product of the y
inline void closingWeights(const Vec& y, const Vec& alpha, const Vec& gamma, Vec& A, Vec& B) {
  size_t n = alpha.size() << y.size(); A.resize(n); B.resize(n);
  std::copy(gamma.begin(), gamma.end(), A.begin()); std::copy(alpha.begin(), alpha.end(), B.begin());
  size_t h = alpha.size();
  for (size_t b = y.size(); b--; h *= 2) { scale(&A[h], &A[0], y[b], h); std::copy(B.begin(), B.begin() + h, B.begin() + h); scale(&B[0], &B[0], y[b], h); }
}

/// The weights o of steps 1 to 3. They do not depend on the slot.
struct Weights {
  const Type& T; Vec row, o; std::unique_ptr<F, void (*)(void*)> products; F* product; F quad[64], extra, one, scale = 1;   // scale: the product of the closings' factors so far
  Weights(const Type& T, const F* theta) : T(T), row(pwt(theta, 1, T.rowBits)), o(T.nv + T.G.fx.size() + T.quads.size()),
    products((F*)aligned_alloc(64, (16 * T.G.P.size() + 63) & ~63), free), product(products.get()), extra(EXTRA ? theta[T.rowBits] : F(1)) {}   // a product is set before it is read
  F image(u32 map, int i) const { return map == T.QUAD ? quad[i] : T.image(map, i, extra); }
  /// The weights of the joined rows, times c: column q has entry q, and entry 64 + q for its second row.
  Vec nu(F c) const { Vec n(256); for (int j = 0; j < JOINED; j++) n[j < TQ ? j : 64 + j - TQ] = c * row[j]; return n; }
  void expand(int d) {
    auto& G = T.G;
    for (u32 j : T.level[d].rows) o[G.az[j]] += row[j] * scale;
    for (auto* sums : {&T.level[d].joined, &T.level[d].sums}) for (u32 w : *sums) {
      auto& q = G.w[w]; F c = o[w]; o[w] = 0;
      if (q.k) one += c * toF(G.kc[q.k]);
      for (u32 j = 0; j < q.nx; j++) o[G.X[q.x0 + j]] += c;
      for (u32 j = 0; j < q.nl; j++) o[G.L[q.l0 + j].w] += c * toF(G.kc[G.L[q.l0 + j].c]);
      if (sums == &T.level[d].sums) for (u32 j = 0; j < q.np; j++) product[q.p0 + j] = c;
    }
    if (d) return;
    seal::scale(&o[T.nv], &row[T.wireRows()], scale, G.fx.size());
    for (auto& c : T.constants) one += o[c.first] * c.second;
  }
  /// After the closing of depth d: A and B weigh the entries of the vectors a and b, and pi the other terms.
  template <class Fa, class Fb> void close(int d, Fa A, Fb B, F pi) {
    auto& L = T.level[d];
    for (u32 w : L.wires) o[w] *= pi;
    for (u32 p : L.products) product[p] *= pi;
    for (auto& g : L.groups) { o[g.a] += A(g.at); F b = B(g.at); for (u32 j = g.b0; j < g.b0 + g.nb; j++) o[L.others[j].wire] += b * product[L.others[j].product]; }
    if (d == 1) for (auto* f : {&T.column, &T.message, &T.modulus}) for (u32 k : f->keys) o[f->a[k]] += A(f->at + k);
    one *= pi; scale *= pi;
  }
  void close(int d, const Closing& c) {
    Vec A, B;
    if (d > 1) { closingWeights(c.y, c.alpha, c.gamma, A, B); return close(d, [&](u32 k) { return A[k]; }, [&](u32 k) { return B[k]; }, c.pi); }
    // At depth 1 the weights are tensors, and we split off the two low bits.
    F y0 = c.y.end()[-1], y1 = c.y.end()[-2], low[4] = {1, y0, y1, y0 * y1}; closingWeights(Vec(c.y.begin(), c.y.end() - 2), c.alpha, c.gamma, A, B);
    close(1, [&](u32 k) { return A[k / 4] * low[k % 4]; }, [&](u32 k) { return B[k / 4] * low[3 - k % 4]; }, c.pi);
    for (u32 j = 0; j < T.quads.size(); j++) o[T.nv + T.G.fx.size() + j] = A[T.quads[j]];
    if (T.quads.size()) for (int i = 0; i < 64; i++) for (int j = 0; j < 4; j++) quad[i] += low[j] * T.image(T.quadMap[j], i, extra);
  }
};

/// The list's layout: slots, sites and units. The bits of a site are, from the lowest: bit 3 of the slot, bits 0 to 3 of the call,
/// bits 0 to 2 of the slot, the slot's other bits, the call's other bits, and the type's prefix.
struct Part { const Type* T; u32 records, slots; int slotBits; u64 prefix = 0; size_t unit0, blocks; int bits() const { return slotBits + T->callBits; } };
struct Layout {
  std::vector<Part> parts; int siteBits = 0; size_t units = 0;
  Layout(const Entry& e, const std::vector<std::pair<const Type*, u32>>& list) {
    for (auto& t : list) {
      Part p{t.first, t.second, (t.second + 15) & ~15u}; p.slotBits = lg(p.slots); p.unit0 = units;
      p.blocks = (p.T->places + (1u << e.b) - 1) >> e.b; units += p.blocks * ((p.slots + (1u << e.a) - 1) >> e.a); parts.push_back(p);
    }
    // Types take aligned ranges of sites, the largest first.
    std::vector<size_t> order(parts.size()); for (size_t i = 0; i < order.size(); i++) order[i] = i;
    std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) { return parts[a].bits() > parts[b].bits(); });
    u64 at = 0; for (size_t i : order) parts[i].prefix = at >> parts[i].bits(), at += 1ULL << parts[i].bits();
    siteBits = lg(at);
  }
  /// The parts of a point on sites that belong to the slot, to the call and to the prefix.
  static Vec slotPart(const Part& p, const Vec& r) { Vec s = {r[5], r[6], r[7], r[0]}; s.insert(s.end(), r.begin() + 8, r.begin() + 4 + p.slotBits); return s; }
  static Vec callPart(const Part& p, const Vec& r) { Vec s(r.begin() + 1, r.begin() + 5); s.insert(s.end(), r.begin() + 4 + p.slotBits, r.begin() + p.bits()); return s; }
  F prefixPart(const Part& p, const Vec& r) const { F c = 1; for (int b = p.bits(); b < siteBits; b++) c *= (p.prefix >> (b - p.bits())) & 1 ? r[b] : r[b] + 1; return c; }
  static Vec site(const Part& p, const Vec& slot, const Vec& call) {
    Vec r = {slot[3], call[0], call[1], call[2], call[3], slot[0], slot[1], slot[2]};
    r.insert(r.end(), slot.begin() + 4, slot.end()); r.insert(r.end(), call.begin() + 4, call.end()); return r;
  }
};
/// The sum of eq(r, i) over i < n.
inline F below(const Vec& r, u64 n) {
  if (n >> r.size()) return 1;
  F s, c = 1;
  for (size_t b = r.size(); b--;) if ((n >> b) & 1) s += c * (r[b] + 1), c *= r[b]; else c *= r[b] + 1;
  return s;
}
/// The weights of a Keccak round's terms. Positions are 64 lane + bit, and entry 320 t + 64 y + z of a holds lane 1, 3 or 4 of row y.
struct Chi {
  static int at(int x, int y, int z) { return 64 * (5 * y + x % 5) + z; }
  /// From the weights u on chi(Theta) and a closing, the weights on Theta, and then on the state before L.
  static Vec pullBack(const Vec& u, const Vec& A, const Vec& B, F pi) {
    Vec w(1600), s(1600);
    for (int y = 0; y < 5; y++) for (int z = 0; z < 64; z++) {
      auto U = [&](int x) { return u[at(x, y, z)]; }; int j = 64 * y + z;
      for (int x = 0; x < 5; x++) w[at(x, y, z)] = pi * (U(x) + U(x + 3));
      w[at(1, y, z)] += A[j]; w[at(3, y, z)] += A[320 + j]; w[at(4, y, z)] += A[640 + j] + B[320 + j] * U(2);
      w[at(2, y, z)] += B[j] * U(0) + B[320 + j] * U(1); w[at(0, y, z)] += B[j] * U(4) + B[640 + j] * U(3);
    }
    F c[5][64];
    for (int j = 0; j < 25; j++) { int x = (j % 5 + 3 * (j / 5)) % 5, i = x + 5 * (j % 5); for (int z = 0; z < 64; z++) c[x][z] += s[64 * i + z] = w[64 * j + ((z + RO[i]) & 63)]; }
    for (int i = 0; i < 25; i++) for (int z = 0; z < 64; z++) s[64 * i + z] += c[(i + 1) % 5][z] + c[(i + 4) % 5][(z + 1) & 63];
    return s;
  }
};
inline F laneDot(const F* u, u64 x) { F s; for (; x; x &= x - 1) s += u[__builtin_ctzll(x)]; return s; }

/// A term of step 6's claim: c eq(slot, i) eq(xi, (place, bit)) on the units of one type. high is the table of eq on the place's bits from b on.
inline Claim::Term term(const Entry& e, const Layout& L, const Part& p, Vec slot, const Vec& xi, const Vec& high, F c) {
  slot.resize(std::max<size_t>(slot.size(), e.a));
  Claim::Term t; t.point.assign(xi.begin(), xi.begin() + 6 + e.b); t.point.insert(t.point.end(), slot.begin(), slot.begin() + e.a);
  Vec g = eqt(slot.data() + e.a, c, slot.size() - e.a); t.unit.resize(L.units);
  for (size_t i = 0; i << e.a < p.slots; i++) scale(&t.unit[p.unit0 + i * p.blocks], high.data(), g[i], p.blocks);
  return t;
}

struct Item { const Rec* record; const u8* body; const void* tops = nullptr; };   // tops: in set A, the block's tops, if the record was made without them
struct List {
  std::vector<std::pair<const Type*, std::vector<Item>>> parts;
  std::vector<std::pair<const Type*, u32>> counts() const { std::vector<std::pair<const Type*, u32>> c; for (auto& p : parts) c.push_back({p.first, p.second.size()}); return c; }
};
using LevelList = std::vector<Entry>;
/// The first entry that holds the list's units, or null.
const Entry* entryFor(const LevelList&, const List&);
/// Step 0's state: the level list, the types' programs, their counts and the records.
Digest firstState(const LevelList&, const List&);
Bytes prove(const LevelList&, const List&);
/// The records must come from the validator's own Derive, which tests their types and all that reads no body.
/// last gets the state after the last round.
bool verify(const LevelList&, const List&, const u8* proof, size_t n, u8* last = nullptr);
}
