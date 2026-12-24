// test_tables PROGRAM RECORDS [N] : the first half of Lemma S2.1, on N records. Every committed bit must be a bit of the body at its first use, or follow from such bits.
// It keeps the rows that hold for random bodies, reads them as linear equations on bits for the given record, and solves them call by call.
// With DROP=k it leaves out every k-th of these rows, and bits must stay open.
#include <random>
#include "witness.h"
using namespace block;
int main(int n, char** a) {
  pw_init(); Type T(a[1]); auto& G = T.G; size_t len = blen(G.beta), stride = (sizeof(Rec) + len + 15) & ~size_t(15), nr = T.wireRows() - 1; int drop = getenv("DROP") ? atoi(getenv("DROP")) : 0;
  std::vector<u32> roots(G.az.begin() + JOINED, G.az.end() - 1); Cone cone(T, roots); Maps maps(T, F(5, 9)); Octet o(T, maps, cone.wire.size());
  FILE* f = fopen(a[2], "rb"); Big<u8> rec(stride + 64), junk(8 * len + 64); std::mt19937_64 g(1); int bad = 0;
  for (int r = 0; r < (n > 3 ? atoi(a[3]) : 1); r++) {
    if (fread(rec.p, stride, 1, f) != 1) return 2;
    Item it[8]; for (size_t i = 0; i < 8 * len; i++) junk[i] = g();
    for (int s = 0; s < 8; s++) it[s] = {(Rec*)rec.p, &junk[s * len]}, o.item[s] = &it[s];
    o.run([](u32, const V*) {}); o.evaluate(cone);
    // Variables: the places, then the lanes of Out. known[v] has the bits that are settled.
    size_t P = T.places, nv = P + 25 * T.calls; std::vector<u64> known(nv), fresh(25 * T.calls); std::vector<bool> read(len); size_t body = 0;
    auto var = [&](u32 l) { return l == NOL ? NOL : l & 1 ? u32(P + l / 2) : T.in[l / 2].place; };
    for (auto& h : G.h) {
      u64 keep = h.t < 2 && (h.b == h.d || (h.t == 1 && h.a == h.d)) ? fresh[h.d / 2] : 0;
      if (h.t == 0 && h.a >= T.bodyAt) for (u64 i = 0; i < h.c; i++) if (!read[h.a - T.bodyAt + i]) read[h.a - T.bodyAt + i] = true, keep |= 255ULL << 8 * i, body += 8;
      if (h.t < 2) fresh[h.d / 2] = keep;
      if (h.t == 3) { u32 at = h.a - T.xAt + h.c / 8; if (position(it[0].record->x[at / 2]) >> (8 * (at & 1) + h.c % 8) & 1) for (int i = 0; i < 8; i++) std::swap(fresh[h.d / 2 + i], fresh[h.b / 2 + i]); }
    }
    size_t settled = 0; for (u32 p = 0; p < P; p++) settled += __builtin_popcountll(known[p] = fresh[T.laneOf[p]]);
    // A row is a list of variables, each with the 64 images of its bits.
    using Form = std::map<u32, std::array<F, 64>>; std::vector<Form> rows;
    auto lanes = [&](Form& x, const u32* l, int count, u32 map, int half, F c) {
      for (int j = 0; j < count; j++) if (u32 v = var(l[j]); v != NOL) for (int z = 0; z < 64; z++) x[v][z] += c * T.image(map, 64 * half + z, F(5, 9));
    };
    std::vector<char> fixed(T.nw);   // wires that read no lane
    for (u32 w : cone.wire) {
      auto& q = G.w[w]; bool b = q.t != VIEW;
      if (q.t == SUM) { for (u32 j = 0; j < q.nx; j++) b &= fixed[G.X[q.x0 + j]]; for (u32 j = 0; j < q.nl; j++) b &= fixed[G.L[q.l0 + j].w]; for (u32 j = 0; j < q.np; j++) b &= fixed[G.P[q.p0 + j].u] && fixed[G.P[q.p0 + j].v]; }
      fixed[w] = b;
    }
    auto add = [&](auto& self, Form& x, u32 w, F c) -> bool {   // false if the wire is not linear
      auto& q = G.w[w]; if (fixed[w] || c.zero()) return true;
      if (q.t == VIEW) { lanes(x, q.ln, 2, q.map, 0, c); lanes(x, q.ln + 2, 2, q.map, 1, c); return true; }
      for (u32 j = 0; j < q.nx; j++) if (!self(self, x, G.X[q.x0 + j], c)) return false;
      for (u32 j = 0; j < q.nl; j++) if (!self(self, x, G.L[q.l0 + j].w, c * toF(G.kc[G.L[q.l0 + j].c]))) return false;
      for (u32 j = 0; j < q.np; j++) {
        u32 u = G.P[q.p0 + j].u, v = G.P[q.p0 + j].v; if (fixed[v]) std::swap(u, v);
        if (!fixed[u] || !self(self, x, v, c * o.value[8 * cone.number[u]])) return false;
      }
      return true;
    };
    for (u32 w : roots) {
      bool holds = true; for (int s = 0; s < 8; s++) holds &= o.value[8 * cone.number[w] + s].zero();
      Form x; if (holds && add(add, x, w, 1)) rows.push_back(std::move(x));
    }
    for (auto& q : G.fx) for (int h = 0; h < 2; h++) {
      u32 l[3] = {q.ln[2 * h], q.ln[2 * h + 1], q.ln[4 + h]}; V s = xor2(xor3(o.at(l[0]), o.at(l[1]), o.at(l[2])), _mm512_set1_epi64(u64(q.c >> 64 * h)));
      Form x; if (!_mm512_test_epi64_mask(s, s)) lanes(x, l, 3, 0, 0, 1), rows.push_back(std::move(x));
    }
    size_t kept = rows.size(); if (drop) for (size_t i = 0; i < kept; i += drop) rows[i].clear();
    std::vector<std::vector<u32>> rowsOf(nv), callsOf(P); std::vector<u32> todo; std::vector<bool> waits(kept, true);
    for (u32 i = kept; i--;) { todo.push_back(i); for (auto& x : rows[i]) rowsOf[x.first].push_back(i); }
    for (u32 l = 0; l < 25 * T.calls; l++) if (T.in[l].place != NOL) callsOf[T.in[l].place].push_back(l / 25);
    auto wake = [&](u32 v) { for (u32 i : rowsOf[v]) if (!waits[i]) waits[i] = true, todo.push_back(i); };
    auto run = [&](u32 m) {   // Out is settled once In is
      for (int l = 0; l < 25; l++) if (u32 p = T.in[25 * m + l].place; p != NOL && ~known[p]) return;
      for (int l = 0; l < 25; l++) known[P + 25 * m + l] = ~0ULL, wake(P + 25 * m + l);
    };
    for (u32 m = 0; m < T.calls; m++) run(m);
    while (!todo.empty()) {   // a bit is settled if no solution of the row in the open bits has it set
      Form& x = rows[todo.back()]; waits[todo.back()] = false; todo.pop_back();
      std::vector<std::pair<u32, int>> open; for (auto& [v, im] : x) for (int z = 0; z < 64; z++) if (!(known[v] >> z & 1) && !im[z].zero()) open.push_back({v, z});
      if (open.empty() || open.size() > 512) continue;
      std::vector<std::array<u64, 8>> eq(128);
      for (size_t j = 0; j < open.size(); j++) for (int i = 0; i < 128; i++) if (x[open[j].first][open[j].second].bit(i)) eq[i][j / 64] |= 1ULL << j % 64;
      size_t rank = 0;
      for (size_t j = 0; j < open.size() && rank < 128; j++) {
        size_t p = rank; while (p < 128 && !(eq[p][j / 64] >> j % 64 & 1)) p++;
        if (p == 128) continue;
        std::swap(eq[p], eq[rank]);
        for (size_t i = 0; i < 128; i++) if (i != rank && eq[i][j / 64] >> j % 64 & 1) for (int k = 0; k < 8; k++) eq[i][k] ^= eq[rank][k];
        rank++;
      }
      for (size_t i = 0; i < rank; i++) {
        int c = 0, j = 0; for (int k = 0; k < 8; k++) if (eq[i][k]) c += __builtin_popcountll(eq[i][k]), j = 64 * k + __builtin_ctzll(eq[i][k]);
        u32 v = open[j].first; if (c != 1 || v >= P) continue;
        known[v] |= 1ULL << open[j].second; wake(v); if (!~known[v]) for (u32 m : callsOf[v]) run(m);
      }
    }
    size_t left = 0; for (u32 p = 0; p < P; p++) { left += 64 - __builtin_popcountll(known[p]); if (~known[p] && getenv("SHOW")) printf("call %u lane %u open %016lx\n", T.laneOf[p] / 25, T.laneOf[p] % 25, ~known[p]); }
    printf("record %d: %zu committed bits, %zu from the body's %zu, %zu rows of %zu kept, %zu bits open\n", r, 64 * P, settled, body, kept, nr + 1 - JOINED + 2 * G.fx.size(), left);
    bad += left || settled != body;
  }
  return bad;
}
