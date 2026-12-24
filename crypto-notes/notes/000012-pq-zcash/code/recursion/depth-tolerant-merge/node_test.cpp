// Honest objects, cuts, altered bytes and cheating provers. 0 means accepted.
#include "faults.h"
#include "test_util.h"

// In-memory nodes, so that a cheating prover's bodies need not have an encoding.
struct Node {
  NodeRecord r;
  NodeBody b;
};
static LeafRecord LR[8];
static LeafBody LB[8];
static SlotInput slot(Node& n) {
  SlotInput s;
  s.node = &n.r, s.body = &n.b;
  return s;
}
static SlotInput slot(int o) {
  SlotInput s;
  for (int k = 0; k < 4; k++) s.leaf[k] = LR + o + k, s.leaf_body[k] = LB + o + k;
  return s;
}
struct Cheat : FoldHooks {
  std::function<void(KV*, K (*)[27], NodeBody&)> e;
  std::function<void(Columns&, NodeBody&)> c;
  void entries(KV* I, K (*X)[27], NodeBody& b) override {
    if (e) e(I, X, b);
  }
  void columns(Columns& C, NodeBody& b) override {
    if (c) c(C, b);
  }
  bool work = true;
  bool fix_sum() override { return true; }
  bool grinds() override { return work; }
};
static void fold2(SlotInput a, SlotInput b, Node& out, FoldHooks* h = 0) {
  SlotInput in[2] = {a, b};
  FoldStats st;
  fold_slots(in, out.r, out.b, st, h);
}
// The altered node is decided, then absorbed by two more cheating folds, then sealed. If the node is
// valid and only the decider's further demands fail, the folds and the final proof are accepted.
static void climb(const char* what, Node& bad, int want, bool valid = false) {
  static Node up[2];
  Cheat pass;
  int v = decide_node(bad.r, bad.b);
  fold2(slot(bad), slot(4), up[0], &pass);
  int v1 = decide_node(up[0].r, up[0].b);
  fold2(slot(up[0]), slot(0), up[1], &pass);
  int v2 = decide_node(up[1].r, up[1].b);
  bool sealed = check_seal(bad.r, seal_node(bad.r, bad.b));
  bool ok = v == want && (valid ? !v1 && !v2 && sealed : v1 && v2 && !sealed);
  failures += !ok;
  printf("  %-62s %5d %5d %5d %d%s\n", what, v, v1, v2, !sealed, ok ? "" : "  WRONG"), fflush(stdout);
}
// Steps the nonce of each round until it shows the wanted fault of the word test. The record gets
// the new digests and own values, and keeps its challenges.
static void program_digests(Node& x, int round = 0, int fault = W_NONE) {
  NodePages& pg = scratch_pages();
  static Col bits(N);
  for (int k = 0; k < 5; k++) pg.fill(x.b, k);
  pg.prehash(0, 5);
  for (int k = 0; k < 3; k++) {
    int page = k ? k + 2 : 0;
    u64& nonce = k == 0 ? x.b.a(12, 1024) : k == 1 ? x.b.cf[2][9] : x.b.cf[3][14];
    while (pg.digest(k, bits.data()),
           word_fault(pg.p[page], k ? 1 : 3, pg.g[k]) != (k == round ? fault : W_NONE))
      nonce++, pg.fill(x.b, page), pg.prehash(page, 1);
    memcpy(x.r.d[k], pg.g[k].d, DG);
  }
  Powers p(x.r.c, tau_count(x.r.id));
  Point at(p, x.r.r);
  own_values(x.r, p, at);
}
// Fills unused places of slot 0's copy with 63, and gives the record the fingerprint of that copy,
// as a prover can whose child is cut.
static void swell_copy(Node& x, int rows) {
  KV L = lagrange(x.r.c.nu, M), xi = pows(x.r.c.xi, 16);
  K lanes, theta = x.r.theta;
  for (auto& v : xi) lanes += v.s(63);
  lanes *= theta * (K(1) + theta * (K(1) + theta * (K(1) + theta)));
  for (int i = 0; rows; i++)
    if (i % 16 >= 6) std::fill_n(&x.b.mc[i * D], 64, 63), x.r.fp[0] += L[i] * lanes, rows--;
}
static void set_lane(Columns& C, int col, int row, int lane, u64 v) {
  C.vals[col][16 * row + lane] = v, put_digits(v, C.col[col] + row * D + 8 * lane);
}

int main() {
  setup_all();
  puts("objects");
  Object a = leaves(0, 12), b = leaves(12, 20), ab = merged(a, b), three = merged(ab, leaves(20, 23));
  expect("seven leaves", verify_object(leaves(0, 7)), 0);
  expect("twelve leaves, two nodes", verify_object(a), 0);
  expect("two nodes under one", verify_object(ab), 0);
  expect("a node and three leaves", verify_object(three), 0);
  ChainBytes cb = encode_graph(three);
  int refused = 0, tried = 0;
  for (size_t i = 0; i < cb.b.size(); i += 37, tried++) {
    Bytes x = cb.b;
    x[i] ^= 1 << i % 8;
    Object v;
    refused += verify(x, three.bodies, v) != 0;
  }
  printf("one bit of the chain bytes flipped: %d of %d refused\n", refused, tried),
      failures += refused != tried;
  for (int k = 0; k < 2; k++) {
    refused = tried = 0;
    for (size_t i = 0; i < three.bodies[k].size(); i += three.bodies[k].size() / 97, tried++) {
      Object v = three;
      v.bodies[k][i] ^= 1 << i % 8;
      refused += check_tops(v) != 0;
    }
    printf("one bit of the %s body flipped: %d of %d refused\n", k ? "leaf's" : "node's", refused, tried),
        failures += refused != tried;
  }
  {
    Object v = three;
    v.bodies[0].push_back(0);
    expect("a byte appended to a body", check_tops(v), V_BODY);
  }
  {
    Object v = three;
    std::swap(v.bodies[1], v.bodies[2]);
    expect("two leaf bodies swapped", check_tops(v), BAD_DIGEST);
  }
  {
    Object v;
    Bytes x = cb.b;
    x.push_back(0);
    expect("a byte appended to the chain bytes", verify(x, three.bodies, v), V_GRAPH);
  }
  {
    Object v = ab;
    v.tops[0] = std::make_shared<Vertex>(*v.tops[0]);
    std::swap(v.tops[0]->child[0], v.tops[0]->child[4]);
    expect("children swapped", verify_object(v), V_GRAPH);
  }
  {
    Object v = three;
    v.tops.push_back(load_leaf(30).tops[0]);
    v.bodies.push_back(load_leaf(30).bodies[0]);
    expect("tops of weight 8", verify_object(v), V_GRAPH);
  }

  {
    Object v = three;
    v.bodies.pop_back();
    expect("a body missing", verify_object(v), V_COUNT);
    v = three, v.bodies.push_back(v.bodies[1]);
    expect("a body too many", verify_object(v), V_COUNT);
    Cheat idle;
    idle.work = false;
    MergeStats st;
    v = leaves(0, 7), v.tops.push_back(three.tops[1]), v.bodies.push_back(three.bodies[1]);
    fold_tops(v, {0, 1, 2, 3, 4, 5, 6, 7}, st, &idle);
    expect("a node without its work bits: the decider alone", check_tops(v), 0);
    expect("a node without its work bits", verify_object(v), V_RECORD);
  }

  puts("the parser of the chain bytes");
  auto path = [](int n) {  // a path of n nodes whose other positions are cut
    Bytes x = {8};
    for (int i = 1; i <= n; i++) {
      x.push_back(16 | (i == n ? 0 : i == n - 1 ? 1 : 2));
      x.resize(x.size() + 66), x.push_back(i == n ? 0xff : 0xf0);
      x.resize(x.size() + (i == n ? 256 : 18));
    }
    x.resize(x.size() + 128 * (n - 1));
    return x;
  };
  auto parse = [](const char* what, const Bytes& x, int want) {
    Object v;
    expect(what, !parse_graph(x, v), want);
  };
  auto join = [](std::initializer_list<Bytes> parts) {
    Bytes x;
    for (auto& p : parts) x.insert(x.end(), p.begin(), p.end());
    return x;
  };
  const Bytes rest(66), lf(XBYTES + 2 * DG), sym(18),
      all_cut = join({{16}, rest, {0xff}, Bytes(256)});
  parse("1,024 nodes", path(MAX_NODES), 0), parse("1,025 nodes", path(MAX_NODES + 1), 1);
  parse("no bytes", {}, 1), parse("no tops", {0}, 1), parse("one leaf", join({{1}, lf}), 0);
  parse("a high bit in the header", join({{33}, lf}), 1), parse("a sealed leaf", join({{17}, lf}), 1);
  parse("a sealed node", join({{24}, all_cut}), 0),
      parse("a sealed node and a leaf", join({{25}, all_cut, lf}), 1);
  parse("a statement byte of 250", join({{1, 250}, Bytes(lf.size() - 1)}), 0);
  parse("a statement byte of 251", join({{1}, Bytes(XBYTES - 1), {251}, Bytes(2 * DG)}), 1);
  parse("a high bit in a shape byte", join({{8, 16 | 64}, rest, {0xff}, Bytes(256)}), 1);
  parse("a node in slot 1 alone", join({{8, 16 | 4}, rest, {0xf1}, Bytes(160)}), 1);
  parse("a fingerprint above q", join({{8, 16}, rest, {0xff}, Bytes(250), Bytes(6, 255)}), 1);
  parse("a symbol above q", join({{8, 17}, rest, {0xf0}, Bytes(6, 255), Bytes(12), all_cut, Bytes(128)}), 1);
  parse("an empty mask of cuts", join({{8, 16}, rest, {0}, lf, lf, lf, lf, lf, lf, lf, lf}), 1);
  parse("an empty mask of repeats", join({{8, 48}, rest, {0xff, 0}, Bytes(256)}), 1);
  parse("a cut at an unused position", join({{8, 17}, rest, {0xf3}, Bytes(160)}), 1);
  parse("a repeat at an unused position", join({{8, 49}, rest, {0xf1, 2}, Bytes(160)}), 1);
  parse("a position both cut and repeated", join({{8, 48}, rest, {0xff, 1}, Bytes(256)}), 1);
  parse("a leaf repeated", join({{8, 48}, rest, {0xfc, 2}, lf, {1, 0}, Bytes(192)}), 0);
  parse("a repeat of a later vertex", join({{8, 48}, rest, {0xfc, 2}, lf, {2, 0}, Bytes(192)}), 1);
  parse("a node repeated", join({{8, 32 | 5}, rest, {16}, sym, all_cut, sym, {1, 0}}), 0);
  parse("a node repeated under another shape", join({{8, 32 | 9}, rest, {16}, sym, all_cut, sym, {1, 0}}), 1);
  parse("a node as its own child", join({{8, 48 | 2}, rest, {0xf0, 1}, sym, {0, 0}, Bytes(128)}), 1);
  parse("a node repeated where a leaf belongs",
        join({{8, 48 | 1}, rest, {0xe0, 16}, sym, all_cut, {1, 0}, Bytes(96)}), 1);
  parse("a child of another shape", join({{8, 16 | 2}, rest, {0xf0}, sym, all_cut, Bytes(128)}), 1);
  for (int n : {MAX_NODES - 1, MAX_NODES}) {  // a true top over a long path
    Object v = ab, p, w;
    MergeStats st;
    parse_graph(path(n - 2), p);
    v.tops[0] = std::make_shared<Vertex>(*ab.tops[0]), v.tops[0]->child[0] = p.tops[0];
    expect(n < MAX_NODES ? "Merge makes node 1,024" : "Merge makes node 1,025",
           !merge(v, leaves(0, 4), w, st), n == MAX_NODES);
    w = merged(v, load_leaf(0));
    expect(n < MAX_NODES ? "Seal makes node 1,024" : "Seal makes node 1,025", !seal(w, st), n == MAX_NODES);
  }
  {
    Object v = three, w;
    MergeStats st;
    v.bodies[1] = three.bodies[2];
    expect("Merge on a wrong leaf body", !merge(v, load_leaf(30), w, st), 1);
    static NodeBody nb;
    v = three, parse_node(NN, v.bodies[0].data(), v.bodies[0].size(), nb), nb.z[5]++,
    encode_node(NN, nb, v.bodies[0]);
    expect("Merge on a node body with a wrong response", !merge(v, load_leaf(30), w, st = MergeStats()), 1);
    vector<int> z = nb.z;
    for (int c : {7999, 8000}) {
      for (int i = 0; i < N; i++) nb.z[i] = i < 2000 ? c : 0;
      bool coded = encode_node(NN, nb, v.bodies[0]);
      expect(("response cells of " + std::to_string(c) + " in the bytes").c_str(), coded ? check_tops(v) : 0,
             c < 8000 ? N_NORM : V_BODY);
    }
    nb.z = z;
    v = three, memset(&v.bodies[0][5 + 64], 255, 6);
    expect("a field value above q in the bytes", check_tops(v), V_BODY);
    for (int& c : nb.z) c *= 4;
    encode_node(NN, nb, v.bodies[0]);
    printf("  the cap on a node's body is %zu bytes\n", NODE_CAP);
    expect("a body above the cap", v.bodies[0].size() > NODE_CAP ? check_tops(v) : 0, V_BODY);
  }
  {
    auto section = [](const char* what, int want, int code, int n, std::function<void(Bytes&)> f) {
      Writer w;
      vector<i64> x(n);
      for (int i = 0; i < n; i++) x[i] = i * 37 % 11 - 5;
      if (n) put_gauss(w, x.data(), n);
      else w.bits(code, 10), w.bits(0, 18), w.bytes(&Coder::L, 8), w.bytes(&Coder::L, 8);
      f(w.b);
      Reader r(w.b.data(), w.b.size());
      get_gauss(r, x.data(), n);
      expect(what, !r.done(), want);
    };
    for (int code : {15, 16, 480, 481})
      section(("an empty section with the width code " + std::to_string(code)).c_str(),
              code == 15 || code == 481, code, 0, [](Bytes&) {});
    section("a coded section", 0, 0, 999, [](Bytes&) {});
    section("a word more in its stream", 1, 0, 999, [](Bytes& b) { b[1] += 4, b.resize(b.size() + 4); });
    for (int k = 0; k < 64; k += 9)
      section("a bit flipped in its last two words", 1, 0, 999,
              [=](Bytes& b) { b[b.size() - 8 + k / 8] ^= 1 << k % 8; });
    for (int bits : {48, 49}) {
      Bytes b(1 + 7, 0);
      b[0] = bits, b.resize((6 + bits + 7) / 8);
      Reader r(b.data(), b.size());
      i64 v;
      get_small(r, &v, 1);
      expect(bits == 48 ? "a value of 48 bits" : "a value of 49 bits", !r.done(), bits > 48);
    }
  }
  {  // two parties parse objects that overlap
    Object p, r, l = merged(a, leaves(20, 24)), m = merged(a, leaves(24, 28));
    verify(encode_graph(l).b, l.bodies, p), verify(encode_graph(m).b, m.bodies, r);
    Object w = merged(p, r);
    expect("overlapping objects merged from their bytes", verify_object(w), 0);
    expect("  leaves written twice", encode_graph(w).leaves - 20, 0);
  }

  puts("every input of a query changes the answer");
  {
    static NodeRecord n;
    auto input = [&](const char* what, std::function<void()> query, void* at, int count, int step,
                     u8* answer) {
      int same = 0;
      for (int i = 0; i < count; i++) {
        n = *ab.tops[0]->rec, query();
        u8 before[TG], *c = (u8*)at + i * step;
        memcpy(before, answer, TG), *c ^= 3, query(), *c ^= 3;
        same += !memcmp(before, answer, TG);
      }
      expect(what, same, 0);
    };
    auto q1 = [&] { node_query1(n); };
    auto q2 = [&] { node_query2(n); };
    auto q3 = [&] { node_query3(n); };
    K sy;
    auto link = [&] { node_link(n, sy); };
    Bytes clear(CLEAR_BYTES);
    static u8 digest[TG];
    auto prefix = [&] {
      Bytes p = seal_prefix(n, clear);
      Oracle(D_TEST).add(p.data(), p.size()).get(digest, TG);
    };
    input("q_1: the identifier", q1, ID_NODE, 32, 1, n.chain[0]);
    input("q_1: the shape", q1, &n.id.shape, 1, 0, n.chain[0]);
    input("q_1: the shapes of the children", q1, n.id.child, 2, 4, n.chain[0]);
    input("q_1: the tags", q1, n.tag_in, 8 * TG, 1, n.chain[0]);
    input("q_1: d_1", q1, n.d[0], DG, 1, n.chain[0]);
    input("q_2: the chain block", q2, n.chain[0], 32, 1, n.chain[1]);
    input("q_2: d_2", q2, n.d[1], DG, 1, n.chain[1]);
    input("q_3: the chain block", q3, n.chain[1], 32, 1, n.chain[2]);
    input("q_3: the fingerprints", q3, (u8*)n.fp + 5, 24, 8, n.chain[2]);
    input("q_3: d_3", q3, n.d[2], DG, 1, n.chain[2]);
    input("q_3: the counter", q3, &n.ctr, 3, 1, n.chain[2]);
    input("link: the chain block", link, n.chain[2], 32, 1, n.tag);
    input("link: the symbol", link, (u8*)&sy + 5, 3, 8, n.tag);
    input("final proof: the identifier", prefix, ID_NODE, 32, 1, digest);
    input("final proof: the shapes", prefix, n.id.child, 2, 4, digest);
    input("final proof: the chain block", prefix, n.chain[2], 32, 1, digest);
    input("final proof: the clear part", prefix, clear.data(), CLEAR_BYTES, 1, digest);
    int wrong = 0;
    n = *ab.tops[0]->rec;
    for (auto& c : n.cj) wrong += norm2(c, D) != WT;
    expect("challenges c_j without 34 entries of size 1", wrong, 0);
    puts("degenerate challenges");
    auto degenerate = [&](const char* what, int want, std::function<void()> f) {
      n = *ab.tops[0]->rec, f();
      expect(what, degenerate1(n) || degenerate2(n) || degenerate3(n), want);
    };
    degenerate("none", 0, [] {});
    degenerate("xi in F_q", 1, [&] { n.c.xi = K(5); });
    degenerate("nu_0 in H", 1, [&] { n.c.nu = K(om[7]); });
    degenerate("kappa in H", 1, [&] { n.c.kappa = K(om[7]); });
    degenerate("a long psi", 1, [&] { std::fill_n(n.psi[0], 16 * D, 9), std::fill_n(n.psi[16], 81 * D, 5); });
    degenerate("r = 0", 1, [&] { n.r = K(); });
    degenerate("r in H", 1, [&] { n.r = K(om[7]); });
    degenerate("r = kappa", 1, [&] { n.r = n.c.kappa; });
    degenerate("a in H", 1, [&] { n.a = K(om[7]); });
  }

  puts("ranges and norms: at each bound, and one beyond");
  for (int shape : {LL, NN}) {
    static NodeBody t;
    static Col b0(N), b1(N);
    int wrong = 0, tests = 0;
    auto test = [&](u64& cell, i64 v, bool inside) {
      cell = fq(v), wrong += range_bits(shape, t, b0.data(), b1.data()) != inside, cell = 0, tests++;
    };
    for (int j = 0; j < 24; j++) {
      int k = j % 12;
      bool gated = shape == LL || k < 7;
      i64 bound = shape == NN ? (k == 1 ? 60 * N : 65000000) : LEAF_BOUND[k];
      test(t.a(j / 2, g_off(j)), bound, true), test(t.a(j / 2, g_off(j)), bound + 1, !gated);
      test(t.a(j / 2, g_off(j) + 63), (1 << 26) - 1, true), test(t.a(j / 2, g_off(j) + 63), 1 << 26, !gated);
      test(t.a(j / 2, g_off(j) + 127), 1 << 26, true),
          test(t.a(j / 2, g_off(j) + 127), (1 << 26) + 1, !gated);
      gated = k < (shape == LL ? 8 : 7);
      i64 top = 1 << (shape == LL || k > 1 ? 25 : k ? 23 : 29);
      test(t.m3(j, 384), top - 1, true), test(t.m3(j, 384), top, !gated);
      test(t.m3(j, 511), -top, true), test(t.m3(j, 511), -top - 1, !gated);
    }
    printf("  shape %s, %d tests of (K3)\n", shape == LL ? "LL" : "NN", tests),
        expect("wrong answers", wrong, 0);
  }
  {
    static Col z0(N), z1(N);
    auto fits = [&](const char* what, int unit, int size, i64 norm, i64 pages, int want) {
      vector<int> z(N);
      for (int i = 0, v = size; norm; i++) {
        while (v * v > norm) v--;
        z[i] = v * unit, norm -= v * v;
      }
      expect(what, !z_fits(z, z0.data(), z1.data(), pages), want);
    };
    for (int over = 0; over < 2; over++) {
      fits("Z_0", 1, 31, 65000000 + over, 0, over), fits("Z_1", 64, 100, 60 * N + over, 0, over);
      fits("Z_0 and the pages", 1, 31, 1000 + over, 300000000 - 1000, over);
      fits("the size of a cell", 7999 + over, 1, 1, 0, over),
          fits("the size of a cell", -7999 - over, 1, 1, 0, over);
    }
  }

  puts("cuts");
  Vertex *n0 = ab.tops[0]->child[0].get(), *deep = n0->child[5].get();
  size_t full = encode_graph(ab).history();
  Object c1 = cut(ab, deep), c2 = cut(ab, n0);
  expect("a leaf cut two levels down", verify_object(c1), 0);
  printf("  bytes besides statements: %zu before, %zu after: 42 go, %zu stay\n", full,
         encode_graph(c1).history(), encode_graph(c1).history() + 42 - full);
  expect("a node cut", verify_object(c2), 0);
  expect("a merge after a cut", verify_object(merged(merged(c2, leaves(20, 24)), leaves(24, 28))), 0);
  {
    Object v = c2;
    v.tops[0] = std::make_shared<Vertex>(*v.tops[0]);
    v.tops[0]->fp[0] += K(1);
    expect("fingerprint of a cut changed", verify_object(v), V_RECORD);
  }
  {
    Object v = c2;
    v.tops[0] = std::make_shared<Vertex>(*v.tops[0]);
    v.tops[0]->tag[0][3] ^= 1;
    expect("tag of a cut changed", verify_object(v), V_RECORD);
  }
  {
    Object v = c1;
    Ptr t = v.tops[0] = std::make_shared<Vertex>(*v.tops[0]);
    Ptr m = t->child[0] = std::make_shared<Vertex>(*t->child[0]);
    m->child[5] = load_leaf(30).tops[0];
    expect("another leaf put in place of a cut", verify_object(v), V_RECORD);
  }

  puts("seals and repeats");
  MergeStats st;
  for (int extra : {0, 1, 3}) {
    Object v = extra ? merged(ab, leaves(20, 20 + extra)) : ab;
    seal(v, st);
    printf("a node and %d leaves sealed: final proof %zu bytes\n", extra, v.bodies[0].size());
    expect("  sealed", verify_object(v), 0);
    if (extra != 1) continue;
    Object w = cut(v, v.tops[0]->child[4].get());
    expect("  the repeated leaf cut after Seal", verify_object(w), 0);
    printf("  the cut leaves %zu bytes at its positions\n", encode_graph(w).history() - full - 67 - 18 - 1);
    w = cut(v, deep), expect("  a deep leaf cut after Seal", verify_object(w), 0);
    w = v, w.bodies[0][3] ^= 1, expect("  a clear base changed", verify_object(w), V_SEAL);
    w = v, memset(&w.bodies[0][0], 0, 8 * 18), expect("  clear bases of 0", verify_object(w), V_SEAL);
    w = v, memset(&w.bodies[0][0], 255, 6), expect("  a clear base above q", verify_object(w), V_SEAL);
    w = v, w.bodies[0].resize(100), expect("  a short clear part", verify_object(w), V_SEAL);
    w = v, w.bodies[0][200] ^= 1, expect("  a clear e_n changed", verify_object(w), V_SEAL);
    w = v, w.bodies[0][530] ^= 1, expect("  a clear norm changed", verify_object(w), V_SEAL);
    w = ab, w.sealed = true, w.bodies = v.bodies,
    expect("  the final proof of another node", verify_object(w), V_SEAL);
  }
  {
    Object v = leaves(0, 2);
    seal(v, st);
    expect("two leaves, one repeated seven times, sealed", verify_object(v), 0);
    size_t s = encode_graph(cut(v, v.tops[0]->child[7].get())).history();
    printf("  cutting it leaves %zu bytes at its positions\n", s - 1 - 67 - 1 - 42);
  }
  {
    Object v = ab;
    v.tops.push_back(ab.tops[0]->child[4]), v.bodies.push_back(b.bodies[0]);
    fold_tops(v, {0, 1}, st);
    expect("a node folded with its own child", verify_object(v), 0);
    printf("  it adds %zu bytes and no leaf\n", encode_graph(v).history() - full);
    expect("Merge on a sealed object", (seal(v, st), !merge(v, b, c1, st)), 1);
    expect("Merge drops a top that the other object has absorbed", merged(ab, b).tops.size() - 1, 0);
  }

  puts("cheating provers: decider at the node, one and two folds above, and the final proof");
  for (int i = 0; i < 8; i++) {
    Object l = load_leaf(i);
    LR[i] = *l.tops[0]->leaf;
    parse_leaf(LR[i], l.bodies[0].data(), l.bodies[0].size(), LB[i]);
    LB[i].solved.reset();
  }
  static Node ll, nl, x;
  fold2(slot(0), slot(4), ll), fold2(slot(ll), slot(0), nl);
  auto cols = [&](const char* what, bool node, std::function<void(Columns&, NodeBody&)> f, int want = V4,
                  bool valid = false) {
    Cheat c;
    c.c = f;
    fold2(node ? slot(nl) : slot(0), slot(4), x, &c);
    climb(what, x, want, valid);
  };
  auto ents = [&](const char* what, bool node, std::function<void(KV*, K(*)[27], NodeBody&)> f,
                  int want = V2 | V4) {
    Cheat c;
    c.e = f;
    fold2(node ? slot(nl) : slot(0), slot(4), x, &c);
    climb(what, x, want);
  };
  auto leaf = [&](const char* what, std::function<void(LeafRecord&, LeafBody&)> f, int want = V4) {
    LeafRecord r = LR[1];
    LeafBody k = LB[1];
    f(LR[1], LB[1]);
    Cheat c;
    fold2(slot(0), slot(4), x, &c);
    LR[1] = r, LB[1] = k;
    climb(what, x, want, !want);
  };
  auto child = [&](const char* what, std::function<void(Node&)> f) {
    static Node y;
    y = nl;
    f(y);
    Cheat c;
    fold2(slot(y), slot(4), x, &c);
    climb(what, x, V4);
  };
  auto own = [&](const char* what, int want, bool valid, std::function<void(Node&)> f, int round = 0,
                 int fault = W_NONE) {
    x = nl, f(x), program_digests(x, round, fault);
    climb(what, x, want, valid);
  };
  {
    Cheat c;
    fold2(slot(nl), slot(4), x, &c);
    expect("control: no fault", decide_node(x.r, x.b), 0);
  }
  leaf("leaf: a data cell of z", [](auto&, auto& b) { b.z[700]++; });
  leaf("leaf: a mask cell of z", [](auto&, auto& b) { b.z[8 * D + 5]++; });
  leaf("leaf: a blinder cell of z", [](auto&, auto& b) { b.z[(LI + 3) * D]++; });
  leaf("leaf: an error cell of z", [](auto&, auto& b) { b.z[(LI + LBL + 3) * D]++; });
  leaf("leaf: a cell at index 318", [](auto&, auto& b) { b.z[318 * D + 1] = 1; });
  leaf("leaf: a message u", [](auto&, auto& b) { b.at(row_u(2, 5))[9]++; });
  leaf("leaf: a message h", [](auto&, auto& b) { b.at(row_h(1, 3, 1))[9] ^= 1; });
  leaf("leaf: the statement", [](auto& r, auto&) {
    r.x[5] ^= 1;
    leaf_query1(r), leaf_query2(r), leaf_link(r);
  });
  leaf("leaf: the statement, old challenges", [](auto& r, auto&) { r.x[5] ^= 1; });
  leaf("leaf: a digest, old challenges", [](auto& r, auto&) { r.d[1][20] ^= 1; });
  ents("copy: tau of a leaf", 0, [](KV*, K(*X)[27], NodeBody&) { X[2][X_TAU] += K(1); });
  ents("copy: u of a leaf", 0, [](KV*, K(*X)[27], NodeBody&) { X[2][X_U] += K(1); }, V2);
  ents("copy: an x_I", 0, [](KV*, K(*)[27], NodeBody& b) { b.mc[500 * D + 16]++; });
  ents("copy: a c_j of a leaf", 0,
       [](KV*, K(*)[27], NodeBody& b) { b.a(x_lane(0, 1), x_off(1, 2) + 64) = 1; });
  ents("copy: an own value", 1, [](KV* I, K(*)[27], NodeBody&) { I[0][free_place(100)] += K(1); });
  ents("copy: the symbol", 1, [](KV* I, K(*)[27], NodeBody&) { I[0][free_place(I_SYM)] += K(1); });
  ents("copy: I_one", 1, [](KV* I, K(*)[27], NodeBody&) { I[0][free_place(I_ONE)] = K(2); });
  ents("copy: a digest word", 1, [](KV* I, K(*)[27], NodeBody&) { I[0][free_place(I_DIG)] += K(1); });
  ents("copy: psi", 1, [](KV*, K(*)[27], NodeBody& b) { b.mc[row_psi2(7) * D + 3]++; });
  ents("copy: an unused place of M_c", 1, [](KV*, K(*)[27], NodeBody& b) { b.mc[9 * D + 3]++; }, V2);
  cols("a 2 in a bit column", 0, [](Columns& C, NodeBody&) { C.col[B0][1200 * D] = 2; });
  cols("prehash bit", 0, [](Columns& C, NodeBody&) { C.col[B0][R_PRE * D] ^= 1; });
  cols("slack of a prehash word", 0, [](Columns& C, NodeBody&) { C.col[B0][lPS * D + 5] ^= 1; });
  cols("slack of a word of o_n", 1, [](Columns& C, NodeBody&) { C.col[B0][nOS * D + 5] ^= 1; });
  cols("slack of a word of e_n", 0, [](Columns& C, NodeBody&) { C.col[B1][lES * D + 5] ^= 1; });
  cols("window bit", 0, [](Columns& C, NodeBody&) { C.col[B1][30 * D + 70] ^= 1; });
  cols("quotient of B_2", 0, [](Columns& C, NodeBody&) { C.col[B0][lK2 * D + 3] ^= 1; });
  cols("hash trace bit", 0, [](Columns& C, NodeBody&) { C.col[25][40 * D + 9] ^= 1; });
  cols("hash carry bit", 1, [](Columns& C, NodeBody&) { C.col[24][40 * D + 3] ^= 1; });
  cols("hash message bit of an unused call", 1, [](Columns& C, NodeBody&) { C.col[24][300 * D + 12] ^= 1; });
  cols("understated norm of Z_2", 0, [](Columns&, NodeBody& b) { b.a(4, g_off(9)) -= 1000; });
  cols("understated norm of the top rows of Z_x", 0, [](Columns&, NodeBody& b) { b.a(1, g_off(3)) -= 1000; });
  cols("unused row of Z_x, not in its norm", 0, [](Columns& C, NodeBody&) { C.col[ZX][5 * D] = 9; });
  cols("understated norm of Z_1", 1, [](Columns&, NodeBody& b) { b.a(0, g_off(1)) -= 1000; });
  cols("a table value in T", 1,
       [](Columns& C, NodeBody&) { set_lane(C, TC, 7, 8, ad(C.vals[TC][16 * 7 + 8], 1)); });
  cols("a gate output", 1,
       [](Columns& C, NodeBody&) { set_lane(C, U0, 5, 6, ad(C.vals[U0][16 * 5 + 6], 1)); });
  cols("a wire on a row of the bit test", 1,
       [](Columns& C, NodeBody&) { set_lane(C, U1, 40, 0, ad(C.vals[U1][16 * 40], 1)); });
  cols("a range bit of a child's v", 1, [](Columns& C, NodeBody&) { C.col[B1][(nV + 3) * D] ^= 1; });
  cols("a base in X", 1, [](Columns&, NodeBody& b) { b.a(x_lane(0), 3 * bR) ^= 1; });
  child("child: z", [](Node& n) { n.b.z[77]++; });
  child("child: f", [](Node& n) { n.b.cf[2][16 * 5] ^= 1; });
  child("child: a commitment", [](Node& n) { n.b.a(3, 900) ^= 1; });
  child("child: a y", [](Node& n) { n.b.m3(20, 9) ^= 1; });
  child("child: a v", [](Node& n) { n.b.m3(9, 400) ^= 1; });
  child("child: a cell of M_c", [](Node& n) { n.b.mc[1000 * D + 100]++; });
  for (int j : {0 + B0, 0 + B1, 12 + B0, 12 + B1})
    cols("a -1 in a bit column", 0, [=](Columns& C, NodeBody&) { C.col[j][1290 * D + 127 * (j % 2)] = -1; });
  for (int k = 0; k < 10; k += 3)  // a true trace of a compression with a wrong input
    cols(k < 8 ? "a hash call from another initial value" : "a hash call with other flags", 1,
         [=](Columns& C, NodeBody&) {
           u32 cv[8], e[32] = {0}, a[8], o[8];
           memcpy(cv, B3_IV, 32), cv[k % 8] ^= k < 8;
           hash_trace(C.col + 24, 8, cv, e, k < 8 ? 1 : 3, a), hash_trace(C.col + 24, 9, a, e, 10, o);
         });
  cols("a second hash call that is not chained to the first", 1, [](Columns& C, NodeBody&) {
    u32 e[16] = {0}, o[8];
    hash_trace(C.col + 24, 9, B3_IV, e, 10, o);
  });
  auto regate = [](Columns& C, NodeBody& b, int j) {  // the true autocorrelation of column j
    i64 g[D];
    acorr(C.col[j], g);
    for (int l = 0; l < D; l++) b.a(j / 2, g_off(j) + l) = fq(g[l]);
  };
  cols(
      "the child's Z_0 above its bound, by another split", 1,
      [&](Columns& C, NodeBody& b) {
        for (int i = 0; i < 2500; i++) C.col[Z0][60 * i] += 64, C.col[Z1][60 * i]--;
        regate(C, b, Z0), regate(C, b, Z1);
      },
      N_RANGE);
  cols(
      "a leaf slot's Z_0 above its bound, by another split", 0,
      [&](Columns& C, NodeBody& b) {
        for (int i = 0; i < 1000; i++) C.col[Z0][60 * i] += 32, C.col[Z1][60 * i]--;
        regate(C, b, Z0), regate(C, b, Z1);
      },
      N_RANGE);
  cols(
      "a long response, from wide digits in T", 1,
      [](Columns& C, NodeBody&) {
        for (int i = 0; i < N; i += 16)
          C.col[TC][i] += 64 * (i % 32 ? 5 : -5), C.col[TC][i + 1] -= i % 32 ? 5 : -5;
      },
      N_NORM);
  cols(
      "a response cell above 8,000, from one wide digit in T", 1,
      [](Columns& C, NodeBody&) { C.col[TC][0] += 64 * 120, C.col[TC][1] -= 120; }, N_NORM, true);

  puts("one check fails: a message is changed, and the record gets the new digests with the old challenges");
  for (auto& f : leaf_faults())
    leaf(("leaf: " + f.what).c_str(), f.apply, f.still_valid ? 0 : f.mask == BAD_NORM ? N_RANGE : V4);
  auto step = [](u64& v) { v = ad(v, 1); };
  own("control: no change", 0, true, [](Node&) {});
  own("the commitment to T, first cell", N_T, false, [&](Node& n) { step(n.b.a(TC, 0)); });
  own("the commitment to a hash column, last cell", N_T, false, [&](Node& n) { step(n.b.a(27, 1023)); });
  for (int c = 0; c < 3; c++)
    own("y on an unused hash lane", N_Y, false, [&](Node& n) { step(n.b.m3(27, 3 * 127 + c)); });
  own("v of T", N_V, false, [&](Node& n) { step(n.b.m3(TC, 384)); });
  own("v of a hash column", N_V, false, [&](Node& n) { step(n.b.m3(27, 511)); });
  own("f off by Y", V4, false, [&](Node& n) { step(n.b.cf[2][16]); });
  own("f off by Y - r", V3, false, [&](Node& n) {
    step(n.b.cf[2][16]);
    for (int c = 0; c < 3; c++) n.b.cf[2][c] = sb(n.b.cf[2][c], n.r.r.a[c]);
  });
  for (int pos : {0, 4, 5, 6, 7}) own("a fingerprint", V2, false, [&](Node& n) { n.r.fp[pos] += K(1); });
  for (int base : {bXI16, bA128M})
    own("a copied power, with f set to pass (V3) and (V4)", V1, false, [&](Node& n) {
      static Native nat;
      static FV cfT(16 * M);
      step(n.b.a(x_lane(0), 3 * base));
      table_page(lagrange(n.r.r, M), cfT.data()), nat.run(n.r, n.b, cfT.data());
      K f0 = nat.constant.s(inv(M)), f1 = (nat.difference - f0) * kinv(n.r.r);
      for (int c = 0; c < 3; c++)
        n.b.cf[2][c] = sb(n.b.cf[2][c], f0.a[c]), n.b.cf[2][16 + c] = sb(n.b.cf[2][16 + c], f1.a[c]);
    });
  const char* part[] = {"", "p", "the even bits of o", "the odd bits of o", "e"};
  for (int n = 0; n < 3; n++)
    for (int k = W_P; k <= W_E; k++)
      own((std::string("the word test on ") + part[k] + " in round " + "123"[n]).c_str(), N_DIGEST, false,
          [](Node&) {}, n, k);
  for (int i : {0, 9, 20, 21 + 14, 42 + 19}) {
    x = nl, x.r.d[0][i] ^= 128;
    Powers p(x.r.c, tau_count(x.r.id));
    Point at(p, x.r.r);
    own_values(x.r, p, at), climb("a byte of a digest", x, N_DIGEST);
  }
  own("M_c above its bound, under a cut", N_NORM, false, [](Node& n) { swell_copy(n, 260); });
  own("Z_0 and the pages above 300 million, under a cut", N_NORM, true, [](Node& n) { swell_copy(n, 200); });
  for (int v : {63, 64, -64, -65})
    x = nl, x.b.mc[NONCE_ROW * D + 63] = v, program_digests(x),
    expect(("a cell of " + std::to_string(v) + " in M_c").c_str(), decide_node(x.r, x.b),
           v > 63 || v < -64 ? N_FORM : 0);
  for (auto c : {array<int, 3>{0, 3, 1200},
                 {0, 12, 1025},
                 {0, 13, 1024},
                 {1, 12, 81},
                 {1, 13, 0},
                 {1, 14, 81},
                 {1, 15, 1280},
                 {2, 9, 1},
                 {2, 10, 0},
                 {3, 0, 1024},
                 {3, 14, 1},
                 {3, 15, 0}})
    x = nl, x.b.cf[c[0]][16 * c[2] + c[1]] = 1, program_digests(x),
    expect("an unused coefficient of a page", decide_node(x.r, x.b), N_FORM);
  x = nl, x.b.cf[2][100 * 16] = q, expect("a coefficient of q", decide_node(x.r, x.b), N_FORM);
  {
    x = nl, x.r.c.xi = x.b.x(x_lane(1, 0), x_off(0, 0) + 3 * X_XI), program_digests(x);
    expect("a vanishing divisor", decide_node(x.r, x.b) & V_DIVISOR, V_DIVISOR);
    x = nl, swell_copy(x, 260);
    expect("M_c above its bound, with the old digests", decide_node(x.r, x.b), N_NORM);
    struct Base : SealHooks {
      u64 v;
      void table(Columns&, ClearPart& c) override { c.base[7] = K(v); }
    } h;
    for (u64 v : {1ULL, q})
      h.v = v, expect("a final proof with a clear base of 1 or q for a leaf slot",
                      !check_seal(nl.r, seal_node(nl.r, nl.b, &h)), 1);
  }
  return finish();
}
