// Helpers for the tests: expected results, and leaf bodies that fail exactly one check.
#pragma once
#include "leaf_code.h"
#include <functional>

static struct Failures {  // with STOP set, the first failure ends the program
  int n = 0;
  void operator+=(int k) {
    if ((n += k) && getenv("STOP")) exit(1);
  }
} failures;
static void expect(const char* what, int got, int want) {
  printf("  %-68s %5d%s\n", what, got, got == want ? "" : "  WRONG"), fflush(stdout);
  failures += got != want;
}
static int finish() {
  printf("%d unexpected results\n", failures.n);
  return failures.n != 0;
}

// Which part of the word test a round fails: none, a word of p, the even or the odd bits of o, or e.
enum WordFault { W_NONE, W_P, W_EVEN, W_ODD, W_E, W_OTHER };
static int word_fault(const u64* p, int npages, const Digest& g) {
  int n[5] = {0};
  for (int i = 0; i < npages * KA * D; i++) n[W_P] += i % (KA * D) < 3 * D && p[i] >> 32 == 0xffff;
  for (u32 w : g.o) n[W_EVEN] += !(~w & 0x55555500), n[W_ODD] += !(~w & 0xaaaaaa00);
  for (u32 w : g.e) n[W_E] += w >= 0xffff0000;
  int kinds = 0, last = W_NONE;
  for (int k = 1; k < 5; k++)
    if (n[k]) kinds++, last = k;
  return kinds > 1 ? W_OTHER : last;
}
// Steps the nonces until round n shows want[n], and puts the digests into the record.
static void program_digests(LeafRecord& r, LeafBody& b, int want1 = W_NONE, int want2 = W_NONE) {
  static Col page(N);
  static LeafDigests g;
  digits16(b.page.data(), page.data());
  for (int n = 0; n < 2; n++) {
    int row = n ? PG_N2 : PG_N1;
    while (leaf_digest(page.data(), n, g), word_fault(g.p[n], 1, g.g[n]) != (n ? want2 : want1))
      put_digits(++*b.at(row), &page[row * D]);
    memcpy(r.d[n], g.g[n].d, DG);
  }
  b.solved.reset();
}
struct LeafFault {
  std::string what;
  int mask;          // what the leaf's decider reports
  bool still_valid;  // only the decider's further demands fail, so a parent can absorb the body
  std::function<void(LeafRecord&, LeafBody&)> apply;
};
static vector<LeafFault> leaf_faults() {
  vector<LeafFault> f;
  auto cell = [&](const std::string& what, int mask, int row, int lane) {
    f.push_back({what, mask, mask == BAD_FORM || !mask, [=](LeafRecord& r, LeafBody& b) {
                   b.at(row)[lane] = ad(b.at(row)[lane], 1), program_digests(r, b);
                 }});
  };
  cell("control: a nonce", 0, PG_N2, 0);
  cell("t_0, first cell", BAD_T, row_t(0, 0), 0), cell("t_0, last cell", BAD_T, row_t(0, LER - 1) + 7, 15);
  cell("t_4", BAD_T, row_t(4, 5), 3);
  cell("u_{0,0}, first cell", BAD_U, row_u(0, 0), 0),
      cell("u_{0,23}, last cell", BAD_U, row_u(0, 23) + 3, 15);
  cell("u_{3,9}", BAD_U, row_u(3, 9), 7);
  cell("h_00, first cell", BAD_F, row_h(0, 0, 0), 0), cell("h_00, last cell", BAD_F, row_h(0, 0, 2) + 3, 15);
  cell("h_34", BAD_F, row_h(3, 4, 1), 2), cell("h_44, not its first cell", BAD_F, row_h(4, 4, 1), 2);
  cell("G'", BAD_L4, PG_G + 14, 0), cell("G_1", BAD_L4, PG_G, 0), cell("G_4", BAD_L4, PG_G + 11, 0);
  cell("an unused cell among the G_j", BAD_FORM, PG_G, 1), cell("an unused row of round 1", BAD_FORM, 370, 0);
  cell("an unused row of round 2", BAD_FORM, 1200, 0),
      cell("an unused cell beside a nonce", BAD_FORM, PG_N2, 1);
  for (int a : {0, 20})
    for (int sign : {1, -1})
      f.push_back({"v_" + std::to_string(a) + (sign > 0 ? " above" : " below") + " the window", BAD_WINDOW,
                   false, [=](LeafRecord& r, LeafBody& b) {
                     u64& u = b.at(row_u(2, a + 1))[a * 3];
                     u = ad(u, fq(sign << 21)), solve_leaf(r, b), program_digests(r, b);
                   }});
  const char* part[] = {"", "p", "the even bits of o", "the odd bits of o", "e"};
  for (int n = 0; n < 2; n++)
    for (int k = W_P; k <= W_E; k++)
      f.push_back({std::string("the word test on ") + part[k] + " in round " + "12"[n], BAD_DIGEST, false,
                   [=](LeafRecord& r, LeafBody& b) { program_digests(r, b, n ? 0 : k, n ? k : 0); }});
  f.push_back({"top rows of z above their share", BAD_NORM, true, [](LeafRecord& r, LeafBody& b) {
                 for (int k = 0; leaf_planes_fit(b.z); k++) b.z[(LI + 2) * D + k] = 50 * 1024;
                 solve_leaf(r, b), program_digests(r, b);
               }});
  f.push_back({"Z_2 above its bound", BAD_NORM, false, [](LeafRecord& r, LeafBody& b) {
                 for (int k = 0; k < 40; k++) b.z[8 * D + k] = 100 * 1024;
                 solve_leaf(r, b), program_digests(r, b);
               }});
  return f;
}
