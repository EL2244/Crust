// group.h: Check and Tie of a group proof as a program (Ref.lean, LoadTests.lean), and the calls of a body (Calls.lean).
#pragma once
#include "derive.h"
#include "rows.h"
namespace seal {
/// Where the calls lie: 40 columns with their paths, four calls of hints, the roots, the first digest's string, then the rounds and the names.
struct GroupLayout {
  u32 nc, hints, roots, first, firstLanes, words[6], last[7], names, ncall;   // last[i]: the last call of the chain's string in round i
  explicit GroupLayout(const Tables& T) : words{640, 316, 156, T.NP3(), 1624 + T.DL(), 876} {
    nc = (4 + T.ns() / 4) / 17; hints = column(40); roots = hints + 4; first = hints + 35; firstLanes = 16 + 2 * T.ports();
    last[0] = first + firstLanes / 17;
    for (int i = 0; i < 6; i++) last[i + 1] = last[i] + 5 + (4 + 2 * words[i]) / 17;
    names = last[6] + 4; ncall = names + 6;
  }
  u32 column(u32 q) const { return (nc + 11) * q; }
  u32 message(u32 i) const { return last[i - 1] + 4; }   // message i, from 1
};
/// Numbers of the words that do not depend on the tables.
enum : u32 { W_NAME = 28, W_NX = 30, W_P = 32, W_Y0 = 33, W_NF = 34, W_PREV = 42, W_G = 44, W_PATH = 47, W_TOP = 447, W_PORT = 1447, W_X1 = 1560, W_X2 = 1876, W_X3 = 2032 };

/// The gates of a row (gatesV): the sum of w_i times part i mod 4 of symbol i div 4, on the entries x with round constants c.
inline u32 gates(Rows& R, const std::vector<u32>& x, u32 c, u32 w) {
  Program& P = R.P; using L = std::vector<u32>;
  auto next = [](u32 i, u32 k) { return i / 320 * 320 + (i + 64 * k) % 320; };
  auto source = [](u32 i) { u32 l = (i / 64 % 5 + 3 * (i / 320)) % 5 + 5 * (i / 64 % 5); return 64 * l + (i + 64 - RO[l]) % 64; };
  auto target = [](u32 i) { return 64 * (i / 320 + 5 * ((2 * (i / 64 % 5) + 3 * (i / 320)) % 5)) + (i + RO[i / 64]) % 64; };
  auto parities = [&](const L& a) { L p(320); for (u32 i = 0; i < 320; i++) p[i] = P.sum(0, {a[i], a[i + 320], a[i + 640], a[i + 960], a[i + 1280]}); return p; };
  auto linear = [&](const L& a) {
    L p = parities(a), b(1600);
    for (u32 i = 0; i < 1600; i++) { u32 s = source(i), u = s / 64 % 5, z = s % 64; b[i] = P.sum(0, {a[s], p[64 * ((u + 4) % 5) + z], p[64 * ((u + 1) % 5) + (z + 63) % 64]}); }
    return b;
  };
  auto round = [&](const L& a, u32 j) {   // chi after the linear layer, then constant j; lanes 0, 2, 4 of a row are the pivots
    L b = linear(a), o(1600);
    for (u32 i = 0; i < 1600; i++) {
      u32 u = b[next(i, 1)], v = b[next(i, 2)]; L xs{b[i], v}; if (i < 64) xs.push_back(R.word(c + 64 * j + i));
      if ((i / 64 + 1) % 5 % 2) std::swap(u, v);
      o[i] = P.sum(0, xs, {}, {{u, v}});
    }
    return o;
  };
  L a(x.begin(), x.begin() + 1600);
  for (u32 i = 0; i < 64; i++) a[i] = P.sum(0, {x[i], R.word(c + i)});
  L A = round(round(a, 1), 2), B = linear(A), C(1600);
  // C inverts chi. Its cubic terms take lanes 0 and 1 of a row as pivots; the products below them take lane 3, and lane 2 or 4.
  for (u32 r = 0; r < 1600; r += 320) for (u32 z = r; z < r + 64; z++) {
    u32 x0 = x[z], x1 = x[z + 64], x2 = x[z + 128], x3 = x[z + 192], x4 = x[z + 256];
    u32 p34 = P.product(x3, x4), p23 = P.product(x3, x2), p03 = P.product(x3, x0), p24 = r ? P.product(x4, x2) : P.product(x2, x4);
    u32 y0 = P.sum(0, {x2, x4, p34}), y1 = P.sum(1, {x2, x4, p24}), y2 = P.sum(1, {x0, x3, p03}), y3 = P.sum(0, {x2, p24}), y4 = P.sum(0, {x1, x3, p23});
    C[z] = P.sum(0, {x0, y0}, {}, {{x1, y0}});
    C[z + 64] = P.sum(0, {y4}, {}, {{x0, y1}});
    C[z + 128] = P.sum(0, {y0}, {}, {{x1, y2}});
    C[z + 192] = P.sum(0, {x3, x0, y3}, {}, {{x1, y3}, {x0, x4}});
    C[z + 256] = P.sum(0, {x4, y4}, {}, {{x0, y4}});
  }
  L I(1600); {
    L b(1600); for (u32 i = 0; i < 1600; i++) b[i] = C[target(i)];
    L p = parities(b), q(320);
    for (u32 i = 0; i < 320; i++) { L xs; for (int t : THETA_INVERSE_TAPS) xs.push_back(p[64 * ((i / 64 + 5 - t / 64) % 5) + (i + 64 - t % 64) % 64]); q[i] = P.sum(0, xs); }
    for (u32 i = 0; i < 1600; i++) I[i] = P.sum(0, {b[i], q[i % 320]});
  }
  L ands(512); for (u32 i = 0; i < 512; i++) { u32 l = i / 64; ands[i] = l < 2 || l == 5 || l == 6 ? P.product(x[512 + i], x[i]) : P.product(x[i], x[512 + i]); }
  L slices[2];   // the product of a byte's square and its neighbour, added to the byte
  for (u32 h = 0; h < 2; h++) for (u32 z = 0; z < 64; z++) {
    std::vector<std::pair<u32, F>> own, other, sq(8);
    for (u32 u = 0; u < 8; u++) own.push_back({x[64 * (8 * h + u) + z], ZE[u]}), other.push_back({x[64 * (8 - 8 * h + u) + z], ZE[u]}), sq[u].first = own[u].first;
    for (u32 t = 0; t < 64; t++) if (0x9aab6c1b40100401ULL >> t & 1) sq[t / 8].second += ZE[t % 8];
    u32 s = P.sum(0, {}, sq), o = P.sum(0, {}, other);
    slices[h].push_back(P.sum(0, {}, own, {{s, o}}));
  }
  u32 s1 = x[1663], s2 = x[1662];
  std::vector<std::pair<u32, u32>> ps;
  for (u32 i = 0; i < 112; i++) {
    u32 y = i / 4; std::vector<std::pair<u32, F>> ls;
    auto planes = [&](const L& v, u32 base, u32 lo, u32 hi) {   // plane u is lane base + u, for the lanes lo .. hi - 1
      for (u32 l = lo; l < hi; l++) for (u32 j = 0; j < 16; j++) ls.push_back({v[64 * l + 16 * (i % 4) + j], ZE[8 * j] * ZE[l - base]});
    };
    u32 pivot = y < 23 || y > 25 ? R.word(w + i) : NOL;
    if (y < 12) planes(y < 4 ? B : y < 8 ? C : I, 8 * (y % 4), 8 * (y % 4), std::min(25u, 8 * (y % 4) + 8));
    else if (y < 14) { u32 d = y == 12 ? 8 : 4; planes(I, 0, 0, 8); planes(I, d, d, d + 8); pivot = P.product(y == 12 ? s1 : s2, pivot); }
    else if (y == 14) { F k; for (u32 j = 0; j < 16; j++) k += ZE[8 * j]; ls.push_back({P.product(s1, s2), k * ZE[0]}); }
    else if (y < 22) { static const u32 cut[8] = {0, 2, 4, 8, 16, 17, 24, 25}; planes(A, cut[y - 15] / 8 * 8, cut[y - 15], cut[y - 14]); }
    else if (y == 22) planes(ands, 0, 0, 8);
    else if (y > 25) for (u32 j = 0; j < 16; j++) ls.push_back({slices[y - 26][16 * (i % 4) + j], ZE[8 * j]});
    if (pivot != NOL) ps.push_back({pivot, P.sum(0, {}, ls)});
  }
  return P.sum(0, {}, {}, ps, 3);
}

/// Appends the rows of a group proof. Column word (q, j) has place stride q + j when the class is stacked.
inline u32 columnStride(const Tables& T) { return 1u << lg(8 + T.ns()); }
inline void groupProgram(Rows& R, const Tables& T) {
  Program& P = R.P; GroupLayout G(T); using Ps = std::vector<std::pair<u32, u32>>;
  auto msg = [&](u32 i, u32 j) { return R.data(R.tower, G.message(i), 2 + j); };
  auto dots = [&](Ps& ps, u32 i, u32 o, u32 n, u32 k) { for (u32 j = 0; j < n; j++) ps.push_back({msg(i, o + j), R.word(k + j)}); };
  for (u32 q = 0; q < 40; q++) {
    Ps ps; for (u32 j = 8; j < 8 + T.ns(); j++) { u32 w = R.word(T.PC() + 64 * T.NB * q + j); ps.push_back({w, R.sym(G.column(q), j - 8)}); P.places.push_back({w, columnStride(T) * q + j}); }
    P.row(P.sum(0, {R.view(R.tower, {inLane(G.hints, 2 * q)}, {inLane(G.hints, 2 * q + 1)})}, {}, ps));
  }
  for (u32 q = 0; q < 20; q++) P.row(R.view(R.mask([](int b) { return b % 64 < 16; }), {inLane(G.hints, 4 * q)}, {inLane(G.hints, 4 * q + 2)}));
  u32 rest = T.g.size() % 4;
  for (u32 q = 0; q < 40; q++) {
    for (u32 l = 0; l < 10; l++) R.step(G.column(q) + G.nc + l, W_PATH + 10 * q + l);
    P.row(R.view(R.mask([](int b) { return b >= 48 && b < 64; }), laneOf(G.column(q), 17), {}));
    if (rest) P.row(R.view(R.mask([&](int b) { return b >= int(16 * rest) && b < 64; }), laneOf(G.column(q), 3 + T.ns() / 4), {}));
  }
  for (u32 q = 0; q < 40; q++) R.root(G.column(q) + G.nc + 10, G.roots, q, W_TOP + 25 * q, 25);
  for (u32 i = 0; i < 7; i++) {
    for (u32 h = 0; h < 3; h++) R.step(G.last[i] + h, W_G + h);
    R.equal({R.view(R.mask([](int b) { return b >= 32 && b < 64; }), {inLane(G.last[i] + 3, 16)}, {})}, frameLane(31, SHARED + (u64(i + 1) << 34) + (3ULL << 32)));
    R.digest(G.last[i] + 3, 4 * i);
    if (!i) for (u32 k = 0; k < 2; k++) R.equal({R.data(R.identity, G.first, 2 + k), R.word(W_NX + k)});
  }
  u32 name = R.map([](int b) { return b == 0 ? F() : b == 1 ? F(3) : F::x(b); });   // bit 0 of a name is 1 + bit 1
  for (u32 t = 0; t < 6; t++) {
    u32 k = t < 4 ? W_NF + 2 * t : t == 4 ? W_NAME : W_PREV; bool second = t / 2 == 1;
    u32 a = P.sum(1, {R.out(name, G.names + t, 0), R.word(k)}), b = P.sum(0, {R.out(R.identity, G.names + t, 1), R.word(k + 1)});
    P.row(second ? P.product(R.word(W_P), a) : a); P.row(second ? P.product(R.word(W_P), b) : b);
    if (second) for (u32 i = 0; i < 4; i++) { u32 y = R.data(R.identity, G.first, 4 + 4 * t + i); P.row(P.sum(0, {y}, {}, {{R.word(W_P), y}})); }
  }
  { Ps ps; for (u32 j = 0; j < T.NPW; j++) ps.push_back({j < T.ports() ? R.data(R.tower, G.first, 4 + j) : R.data(R.tower, G.roots, j - T.ports()), R.word(W_PORT + j)});
    P.row(P.sum(0, {msg(2, 63), R.word(W_Y0)}, {}, ps)); }
  { Ps ps; dots(ps, 2, 0, 316, W_X1); P.row(P.sum(0, {msg(3, 31)}, {}, ps)); }
  { Ps ps; dots(ps, 3, 0, 156, W_X2); Vec k(1024); std::vector<std::pair<u32, F>> ls;
    for (u32 n = 0; n < T.m3(); n++) { Vec X = Xt(wt(n), 1, 10); for (u32 j = 0; j < 1024; j++) k[j] += X[j]; }
    for (u32 j = 0; j < T.NP3(); j++) if (!k[j].zero()) ls.push_back({msg(4, j), k[j]});
    P.row(P.sum(0, {}, ls, ps)); }
  { Ps ps; std::vector<u32> x(1664, NOL);
    for (u32 n = 0; n < 1664; n++) if (entryWord(n) >= 0) { x[n] = msg(5, entryWord(n)); ps.push_back({x[n], R.word(T.PAL() + (n + 64) % 1664)}); }
    dots(ps, 4, 0, T.NP3(), W_X3); dots(ps, 5, 1624, T.DL(), T.PS());
    u32 lin = P.sum(0, {}, {}, ps); P.row(P.sum(0, {lin, gates(R, x, T.PRC(), T.PW())})); }
  { Ps ps; u32 b48 = R.map([](int b) { return F(u64(b == 48)); });
    for (u32 i = 0; i < 1752; i++) { u32 w = R.word(T.PT() + i); ps.push_back({w, R.view(b48, laneOf(G.message(6), 4 + i), {})}); if (i < 1624) ps.push_back({w, msg(5, i)}); }
    dots(ps, 5, 1624, T.DL(), T.PU()); P.row(P.sum(0, {}, {}, ps)); }
  { Ps ps; for (u32 i = 0; i < 7008; i++) ps.push_back({R.word(i, LATE), R.sym(G.message(6), i)});
    for (u32 i = 0; i < 640; i++) ps.push_back({R.word(7008 + i, LATE), msg(1, i)});
    P.row(P.sum(0, {}, {}, ps)); }
  for (u32 q = 0; q < 40; q++) { R.framed(G.column(q), 4 + T.ns() / 4, 28, 0); for (u32 l = 1; l <= 10; l++) R.framed(G.column(q) + G.nc + l, 16, 29, l); }
  for (u32 l = 80; l < 100; l++) P.link({inLane(G.hints, l)}, 0);
  R.framed(G.roots, 526, 31, ROOTS); R.framed(G.first, G.firstLanes, 30, 1ULL << 32); R.chained(G.first, G.firstLanes - 8, G.roots + 30);
  for (u32 i = 0; i < 7; i++) { for (u64 h = 1; h < 3; h++) R.framed(G.last[i] + h, 16, 31, SHARED + (u64(i + 1) << 34) + (h << 32)); R.capacities(G.last[i] + 3, 0); }
  for (u32 i = 1; i < 7; i++) {
    R.framed(G.message(i), 4 + 2 * G.words[i - 1], 31, MESSAGE + i + 1); R.copied(G.message(i), G.first, 4, 4);
    R.framed(G.last[i], 16, 30, u64(i + 1) << 32); R.chained(G.last[i], 0, G.last[i - 1]); R.chained(G.last[i], 8, G.last[i] - 1);
  }
  for (u32 t = 0; t < 6; t++) { R.framed(G.names + t, 8, 12, 0); for (u32 l = 0; l < 8; l++) P.link(laneOf(G.names + t, l) + laneOf(G.first, 8 + 8 * t + l), 0); }
  P.ncall = G.ncall; P.npub = T.PC() + 2560 * T.NB;
}

/// A group proof's body, unpacked from its wire form.
struct GroupBody {
  u8 key[32], rk[112], siblings[7][192] = {}; u32 nonce[7];
  Bytes ports; std::vector<Bytes> columns;                 // a column: 32 bytes of salt, then its symbols
  const u8 *message[7], *path[40], *shut;                  // these point into the wire
  /// false if the length is wrong
  bool read(const Tables& T, const Head& h, const u8* w, size_t n) {
    GroupLayout G(T); const u8* end = w + n; bool ok = true;
    auto take = [&](size_t k) { static const u8 none[16384] = {}; if (size_t(end - w) < k) { ok = false; return none; } w += k; return w - k; };
    size_t fill = T.ports() > 24 ? 8 : 0; ports.assign(16 * T.ports(), 0);
    memcpy(key, take(32), 32); memcpy(&ports[0], take(128), 128); if (h.p()) memcpy(&ports[128], take(128), 128);
    memcpy(&ports[256], take(64), 64); memcpy(&ports[320], h.groups() < 2 ? &ports[256] : take(64), 64);
    memcpy(ports.data() + 384, take(ports.size() - 384 - fill), ports.size() - 384 - fill); memcpy(rk, take(112), 112);
    for (int i = 1; i < 7; i++) { if (size_t(end - w) < 16 * G.words[i - 1]) return false; message[i] = take(16 * G.words[i - 1]); }
    memcpy(nonce, take(28), 28);
    for (int i = 0; i < 7; i++) for (u32 l = 0; l < 3; l++) if (((h.g() >> l ^ 1) << l) < h.groups()) memcpy(siblings[i] + 64 * l, take(64), 64);
    columns.assign(40, Bytes(32 + 2 * T.ns()));
    for (int q = 0; q < 40; q++) {
      u8* c = columns[q].data(); memcpy(c, take(16), 16); memcpy(c + 32, take(110), 110); memcpy(c + 144, take(2 * T.g.size()), 2 * T.g.size());
      memcpy(c + 16, take(16), 16); path[q] = take(640);
    }
    shut = take(1536); return ok && w == end;
  }
  /// All calls but the hints.
  void calls(const Tables& T, const Head& h, const u32* places, State* In) const {
    GroupLayout G(T); u8 roots[4096]; bool open[64] = {};
    for (u32 q = 0; q < 40; q++) {
      State* c = In + G.column(q); Hash y = climbCalls(c + G.nc + 1, hashCalls(c, 28, 0, columns[q].data(), columns[q].size()), places[q], path[q], 10);
      memcpy(roots + 64 * (places[q] / 1024), y.data(), 64); open[places[q] / 1024] = true;
    }
    for (u32 s = 0, k = 0; s < 64; s++) if (!open[s]) memcpy(roots + 64 * s, shut + 64 * k++, 64);
    Hash c = hashCalls(In + G.roots, 31, ROOTS, rk, 112, roots, 4096);
    Bytes s(key, key + 32); s.insert(s.end(), h.b + Head::NX, h.b + Head::NX + 32); s.insert(s.end(), ports.begin(), ports.end());
    c = hashCalls(In + G.first, 30, 1ULL << 32, s.data(), s.size(), c.data(), 64);
    for (u32 i = 0; i < 7; i++) {
      if (i) { Hash m = hashCalls(In + G.message(i), 31, MESSAGE + i + 1, h.b + Head::NX, 32, message[i], 16 * G.words[i - 1]); c = hashCalls(In + G.last[i], 30, u64(i + 1) << 32, c.data(), 64, m.data(), 64); }
      Hash y = c;
      for (u32 l = 0; l < 3; l++) {
        const u8 *a = y.data(), *b = siblings[i] + 64 * l; if (h.g() >> l & 1) std::swap(a, b);
        y = hashCalls(In + G.last[i] + 1 + l, 31, SHARED + (u64(i + 1) << 34) + (u64(l + 1) << 32) + (l == 2 ? nonce[i] : 0), a, 64, b, 64);
      }
    }
    for (u32 t = 0; t < 6; t++) hashCalls(In + G.names + t, 12, 0, &ports[64 * t], 64);
  }
};
}
