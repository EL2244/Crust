// The leaf: honest proofs, faults, false witnesses, the simulator and replayed randomness.
#include "faults.h"
#include "leaf_prover.h"
#include <complex>
#include <functional>
typedef std::complex<double> Cx;

static void moments(const char* what, const vector<LeafBody>& v) {  // root mean squares of the parts
  double s[5] = {0};
  int n[5] = {0};
  for (auto& b : v) {
    vector<int> part[4];
    gather_z(b.z, part);
    for (int k = 0; k < 4; k++)
      for (double x : part[k]) s[k] += x * x, n[k]++;
    for (int i = 0; i < 96 * 64; i++) {
      double x = ce(b.at(row_u(1, 0))[i]);
      s[4] += x * x, n[4]++;
    }
  }
  printf("  %-10s data %.0f, masks %.0f, blinders %.0f, errors %.0f, u %.0f\n", what, sqrt(s[0] / n[0]),
         sqrt(s[1] / n[1]), sqrt(s[2] / n[2]), sqrt(s[3] / n[3]), sqrt(s[4] / n[4]));
}
// sum_j c_j W_j = z on the data rows
struct Equation {
  int c[4][D];
  vector<int> z;
  int group;
};
// Solves four equations at each of the 128 roots of X^128 + 1, for every choice of complements.
static bool recover(const vector<Equation>& eq, int groups, const u8* x) {
  static Cx root[256], ch[4][4][D], zh[4][D];
  for (int k = 0; k < 256; k++) root[k] = std::polar(1., M_PI * k / D);
  auto hat = [&](const int* a, Cx* o) {
    for (int f = 0; f < D; f++) {
      o[f] = 0;
      for (int k = 0; k < D; k++) o[f] += root[(2 * f + 1) * k % 256] * (double)a[k];
    }
  };
  int J[D] = {0};
  for (int n = 1; n <= LANES; n++) J[n] = 1;
  Cx jh[D];
  hat(J, jh);
  for (int e = 0; e < 4; e++)
    for (int j = 0; j < 4; j++) hat(eq[e].c[j], ch[e][j]);
  static Witness w;
  for (int flips = 0; flips < 1 << groups; flips++) {
    bool bits = true;
    for (int i = 0; i < SIGN_ROW && bits; i++) {
      if (!is_data(i)) continue;
      static Cx sol[4][D];
      for (int e = 0; e < 4; e++) hat(&eq[e].z[i * D], zh[e]);
      for (int f = 0; f < D; f++) {
        Cx a[4][5];
        for (int e = 0; e < 4; e++) {
          Cx sum = 0;
          for (int j = 0; j < 4; j++) sum += a[e][j] = ch[e][j][f];
          a[e][4] = flips >> eq[e].group & 1 ? sum * jh[f] - zh[e][f] : zh[e][f];
        }
        for (int p = 0; p < 4; p++) {
          int best = p;
          for (int e = p; e < 4; e++)
            if (abs(a[e][p]) > abs(a[best][p])) best = e;
          std::swap(a[p], a[best]);
          for (int e = 0; e < 4; e++)
            if (e != p) {
              Cx t = a[e][p] / a[p][p];
              for (int k = p; k < 5; k++) a[e][k] -= t * a[p][k];
            }
        }
        for (int j = 0; j < 4; j++) sol[j][f] = a[j][4] / a[j][j];
      }
      for (int j = 0; j < 4; j++)
        for (int k = 0; k < D; k++) {
          Cx s = 0;
          for (int f = 0; f < D; f++) s += sol[j][f] * conj(root[(2 * f + 1) * k % 256]);
          w.w[j][i][k] = lround(s.real() / D), bits &= w.w[j][i][k] == 0 || w.w[j][i][k] == 1;
        }
    }
    if (bits)
      for (int j = 0; j < 4; j++) bits &= is_witness(w.w[j], x + j * LANES);
    if (bits) return true;
  }
  return false;
}
int main(int ac, char** av) {
  setup_matrices(), setup_leaf(), setup_relation();
  int n = ac > 1 ? atoi(av[1]) : 200;
  printf(
      "widths: W_0 data %.0f, masks %.0f, blinders %.0f, errors %.0f; W_1 to W_4 masks %.0f, blinders %.0f, "
      "errors %.0f\n",
      SG_DATA0, SG_MASK0, SG_BLIND0, SG_ERR0, SG_MASK, SG_BLIND, SG_ERR);
  printf("filters: largest eigenvalue for the x_I at most %.0f, sum of c_j^2 at most %.0f at every place\n",
         CAP_X, CAP_C);
  printf("squared scaled shift at most %.3f, so the rejection step keeps 1 try in %.2f\n", SHIFT_CAP,
         exp(SHIFT_CAP / 2));
  Oracle g(D_TEST);
  static Witness w;
  static LeafRecord r, r2;
  LeafBody b, b2;
  Bytes enc;
  LeafStats st;
  u8 x[XBYTES], seed[32] = {1}, fresh[32];
  size_t lo = -1, hi = 0;
  int bad = 0;
  i64 top[6] = {0};
  vector<double> ms;
  vector<LeafBody> real, fake;
  double t_check = 0;
  for (int i = 0; i < n; i++) {
    random_witness(g, w, x), g.get(fresh, 32);
    double t = now_ms();
    prove_leaf(w, x, seed, fresh, r, b, enc, st);
    ms.push_back(now_ms() - t), t = now_ms();
    bad += !parse_leaf<Wide>(r, enc.data(), enc.size(), b2) || decide_leaf(r, b2) || b2.page != b.page ||
           b2.z != b.z;
    t_check += now_ms() - t;
    lo = std::min(lo, enc.size()), hi = std::max(hi, enc.size());
    i64 s[6];
    static Col page(N);
    leaf_planes_fit(b.z, s), digits16(b.page.data(), page.data()), s[5] = norm2(page.data());
    for (int k = 0; k < 6; k++) top[k] = std::max(top[k], s[k]);
    if (i < 40) real.push_back(b);
  }
  printf("%d honest leaves, %d refused; bodies of %zu to %zu bytes (cap %zu)\n", n, bad, lo, hi, LEAF_CAP);
  printf(
      "  %.1f tries a leaf; of %d tries, %d fail the filter on x, %d the rejection step, %d the public "
      "tests; %.0f nonces a try; largest shift %.2f\n",
      (double)st.tries / n, st.tries, st.fail_x, st.fail_reject, st.fail_public,
      (double)st.nonces / (st.tries - st.fail_x), st.shift);
  printf("  largest squared norms: Z_0 %lld, Z_1 %lld, low rows %lld, top rows %lld, Z_2 %lld, page %lld\n",
         top[0], top[1], top[2], top[3], top[4], top[5]);
  std::sort(ms.begin(), ms.end());
  double sum = 0;
  for (double t : ms) sum += t;
  fprintf(stderr, "leaf: mean %.0f ms, median %.0f ms, %.1f ms a try; parse and decide %.1f ms\n", sum / n,
          ms[n / 2], sum / st.tries, t_check / n);

  expect("honest leaves refused", bad, 0);
  if (ac > 2) return finish();  // the times alone
  puts("faults in a body or a record: the decider's mask of failed checks");
  auto fault = [&](const char* what, int want, std::function<void()> f) {
    b2 = b, r2 = r, f();
    expect(what, decide_leaf(r2, b2), want);
  };
  fault("none", 0, [] {});
  fault("a data cell", BAD_T | BAD_U | BAD_F, [&] { b2.z[100]++; });
  fault("a mask cell", BAD_T | BAD_U, [&] { b2.z[8 * D]++; });
  fault("a blinder cell", BAD_T | BAD_F, [&] { b2.z[LI * D]++; });
  fault("an error cell", BAD_T, [&] { b2.z[(LROWS - 1) * D]++; });
  fault("a cell at index 316", BAD_NORM, [&] { b2.z[316 * D] = 1; });
  fault("a cell at index 322", BAD_NORM, [&] { b2.z[322 * D] = 1; });
  fault("the statement, old challenges", BAD_F | BAD_L4, [&] { r2.x[7] ^= 1; });
  fault("the statement", BAD_T | BAD_U | BAD_F | BAD_L4,
        [&] { r2.x[7] ^= 1, leaf_query1(r2), leaf_query2(r2); });
  fault("first byte of d_1, old challenges", BAD_DIGEST, [&] { r2.d[0][0] ^= 1; });
  fault("last byte of d_2, old challenges", BAD_DIGEST, [&] { r2.d[1][DG - 1] ^= 1; });
  fault("a page value of q", BAD_FORM, [&] { b2.page[3] = q; });
  fault("a page with all digits -32", BAD_NORM, [&] {
    for (int i = 0; i < 16 * PG_G; i++) b2.page[i] = q - DIGIT_OFFSET;
    for (int i = 16 * PG_T0; i < 16 * PG_H; i++) b2.page[i] = q - DIGIT_OFFSET;
  });
  fault("kappa in the group of rows", BAD_FORM, [&] { r2.kappa = K(om[M - 4 * 7]); });
  puts("one check fails: a message is changed, and the record gets the new digests with the old challenges");
  for (auto& f : leaf_faults()) fault(f.what.c_str(), f.mask, [&] { f.apply(r2, b2); });
  puts("the bounds on the planes of z: at the bound, and one above");
  struct {
    const char* what;
    int row, unit, size;
    i64 bound;
  } planes[] = {{"Z_0", 0, 1, 15, LEAF_BOUND[0] / 4},
                {"Z_1", 0, 32, 15, LEAF_BOUND[1] / 4},
                {"Z_2", 0, 1024, 100, LEAF_BOUND[8]},
                {"low rows, first plane", LI, 1, 15, LEAF_BOUND[2] / 4},
                {"low rows, second plane", LI, 32, 15, LEAF_BOUND[2] / 4},
                {"top rows", LI, 1024, 100, LEAF_BOUND[3] / 4}};
  for (auto& p : planes)
    for (int over = 0; over < 2; over++) {
      vector<int> z(LROWS * D);
      i64 left = p.bound + over;
      for (int i = p.row * D, v = p.size; left; i++) {
        while (v * v > left) v--;
        z[i] = v * p.unit, left -= v * v;
      }
      expect(p.what, !leaf_planes_fit(z), over);
    }
  for (int v : {128, 129, -128, -129}) {
    vector<int> z(LROWS * D);
    z[5] = v * 1024;
    expect(("a cell of " + std::to_string(v) + " in Z_2").c_str(), !leaf_planes_fit(z), abs(v) > 128);
  }
  puts("the window: each of the 24 messages u_{j,e} of column 1 and of column 4, at the edge and beyond");
  for (int j : {1, 4}) {
    int wrong = 0;
    for (int e = 0; e < 24; e++)
      for (i64 v : {-(1 << 20) - 1, -(1 << 20), (1 << 20) - 1, 1 << 20}) {
        LeafBody t;
        t.at(row_u(j, e))[e] = fq(v);
        bool read = e >= j - 1 && e < j + 20, inside = v >= -(1 << 20) && v < 1 << 20;
        wrong += in_window(t) != (inside || !read);
      }
    expect("wrong answers", wrong, 0);
  }
  puts("the word test and the quotients of one round of digests");
  {
    u64 p[3 * D] = {0};
    expect("words with a zero among their top 16 bits", !word_test_p(p), 0);
    for (int i : {0, 3 * D - 1}) p[i] = 0xfffeULL << 32 | 0xffffffff;
    expect("the same, at the edge", !word_test_p(p), 0);
    for (int i : {0, 3 * D - 1})
      p[i] = 0xffffULL << 32, expect("a word with its top 16 bits set", !word_test_p(p), 1), p[i] = 0;
    static Col pre(144 * D), o(16 * D);
    for (int sign : {1, -1}) {  // bits chosen so that the sum at X^127 is far from 0
      for (int i = 0; i < 144 * D; i++) pre[i] = sign * MX.a2[i / D * D + 127 - i % D] > 0;
      Digest d;
      digest_round<Wide>(pre.data(), 1, 0, o.data(), d);
      expect("a quotient of B_2 out of range", !d.ok && std::abs(d.k2[63]) > 512, 1);
    }
  }
  puts("every input of a query changes the answer");
  auto input = [&](const char* what, void (*query)(LeafRecord&), u8* at, u8* answer) {
    r2 = r, query(r2);
    u8 before[TG];
    memcpy(before, answer, TG), *at ^= 1, query(r2), *at ^= 1;
    expect(what, !memcmp(before, answer, TG), 0);
  };
  input("q_1: the identifier", leaf_query1, ID_LEAF + 31, r2.chain[0]);
  input("q_1: the statement", leaf_query1, r2.x + XBYTES - 1, r2.chain[0]);
  input("q_1: d_1", leaf_query1, r2.d[0] + DG - 1, r2.chain[0]);
  input("q_2: the chain block", leaf_query2, r2.chain[0] + 31, r2.chain[1]);
  input("q_2: d_2", leaf_query2, r2.d[1] + DG - 1, r2.chain[1]);
  input("link: the chain block", leaf_link, r2.chain[1] + 31, r2.tag);
  {
    int wrong = 0;
    for (int j = 1; j <= 4; j++) {
      int count[3] = {0};
      for (int k = 0; k < 64; k++) count[abs(r.c[j][k])]++, wrong += k && r.c[j][D - k] != -r.c[j][k];
      wrong += count[0] != 16 || count[1] != 28 || count[2] != 20 || r.c[j][64] ||
               !memcmp(r.c[j], r.c[j % 4 + 1], 2 * D);
    }
    int lo = 0, hi = 0;
    for (auto& x : r.xs) {
      lo = std::min<int>({lo, x[0], x[14]}), hi = std::max<int>({hi, x[0], x[14]});
      for (int k = 1; k < 14; k++) wrong += abs(x[k]) > 1 || x[k] * x[k % 13 + 1] < 0;
      wrong += x[15] != 0;
    }
    expect("challenges outside their sets", wrong + (lo != -38) + (hi != 37), 0);
    r2 = r, r2.nu = K();
    expect("nu_0 = 0 is degenerate", r2.degenerate() && !r.degenerate(), 1);
  }
  puts("the parser");
  auto parse = [&](const char* what, int want, std::function<void(Bytes&)> f) {
    Bytes e = enc;
    f(e);
    expect(what, !parse_leaf<Wide>(r, e.data(), e.size(), b2), want);
  };
  parse("the honest bytes", 0, [](Bytes&) {});
  parse("a byte more", 1, [](Bytes& e) { e.push_back(0); });
  parse("a byte less", 1, [](Bytes& e) { e.pop_back(); });
  parse("a field value of 2^48 - 1", 1, [](Bytes& e) { memset(&e[4 + 16 * PG_G * 38 / 8], 255, 6); });
  parse("a padding bit set", 1, [](Bytes& e) {
    int at = 4 + 16 * PG_G * 38 / 8 + 6 * (12 + 16 * 168), code = (e[at] | e[at + 1] << 8) & 1023;
    e[at + 96 * 64 * (code / 16 - 3) / 8 + 3] |= 128;
  });
  parse("a body of wide cells, above the cap", 1, [&](Bytes& e) {
    b2 = b;
    for (int& v : b2.z) v *= 2;
    encode_leaf(b2, e);
    if (e.size() <= LEAF_CAP) e = enc;
  });
  for (int over = 0; over < 2; over++)
    parse(over ? "cells above 2^17" : "cells of 2^17", over, [&](Bytes& e) {
      b2 = b;
      for (int i = 0; i < LROWS * D; i++) b2.z[i] = i / D == LI ? (1 << 17) + over : 0;
      if (!encode_leaf(b2, e)) e = over ? enc : Bytes();
    });
  puts("a prover with a false witness: the decider on its body, and Verify's path from the bytes");
  auto liar = [&](const char* what, std::function<void(Witness&, u8*)> f) {
    static Witness v;
    u8 y[XBYTES];
    Bytes e;
    v = w, memcpy(y, x, XBYTES), f(v, y);
    prove_leaf(v, y, seed, fresh, r2, b2, e, st);
    expect(what, decide_leaf(r2, b2), BAD_L4);
    expect("  from bytes", parse_leaf<Wide>(r2, e.data(), e.size(), b2) ? decide_leaf(r2, b2) : -1,
           BAD_DIGEST);
  };
  liar("a wrong statement", [](Witness&, u8* y) { y[200] ^= 1; });
  for (int j = 0; j < 4; j++)
    liar("a flipped input bit", [&](Witness& v, u8*) { v.w[j][9 * 12 + 2 * j + 1][40] ^= 1; });
  liar("a 2 among the inputs", [](Witness& v, u8* y) { v.w[1][9 * 12][40] = 2, complete_witness(v, y); });
  liar("a -1 among the inputs", [](Witness& v, u8* y) { v.w[1][9 * 12][40] = -1, complete_witness(v, y); });

  puts("the simulator");
  bad = 0, lo = -1, hi = 0;
  for (int i = 0; i < 40; i++) {
    for (auto& c : x) c = g.below(251, 1);
    simulate_leaf(x, g, r2, b2, enc);
    bad += decide_leaf(r2, b2) != 0, fake.push_back(b2), lo = std::min(lo, enc.size()),
                                                         hi = std::max(hi, enc.size());
  }
  printf(
      "  40 simulated leaves for random statements, %d refused at the programmed record; %zu to %zu bytes\n",
      bad, lo, hi);
  failures += bad;
  moments("real", real), moments("simulated", fake);

  puts("replayed randomness: builds that differ in their first nonce, on the same inputs");
  for (int fixed = 1; fixed >= 0; fixed--)
    for (int run = 0; run < 3; run++) {
      random_witness(g, w, x), g.get(fresh, 32);
      std::map<std::string, std::pair<int, int>> first;  // by d_1: a proof and its group
      vector<LeafRecord> recs;
      vector<LeafBody> bodies;
      vector<Equation> eq;
      int groups = 0, builds = 0;
      while (eq.size() < 4 && builds < 24) {
        if (!fixed) g.get(fresh, 32);
        prove_leaf(w, x, seed, fresh, r2, b2, enc, st, {(u64)(1000 * builds++)});
        std::string key((char*)r2.d[0], DG);
        if (!first.count(key)) {
          first[key] = {recs.size(), -1}, recs.push_back(r2), bodies.push_back(b2);
          continue;
        }
        auto& f = first[key];
        if (f.second < 0) f.second = groups++;
        Equation e;
        e.group = f.second, e.z = b2.z;
        for (int i = 0; i < LROWS * D; i++) e.z[i] -= bodies[f.first].z[i];
        for (int j = 0; j < 4; j++)
          for (int k = 0; k < D; k++) e.c[j][k] = r2.c[j + 1][k] - recs[f.first].c[j + 1][k];
        eq.push_back(e);
      }
      bool found = eq.size() == 4 && recover(eq, groups, x);
      printf("  %s bytes: %d builds, %zu pairs with one mask, witness %s\n", fixed ? "fixed" : "fresh",
             builds, eq.size(), found ? "recovered" : "not recovered");
      failures += found != fixed;
    }
  return finish();
}
