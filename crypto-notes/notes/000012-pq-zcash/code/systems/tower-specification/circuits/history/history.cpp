// history.cpp: history.h on the prover and the verifier of code/sets/pruned-epoch-nonspend/child. -DROWS4096 picks the smaller format.
#include <immintrin.h>
#include <malloc.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <mutex>
#include <set>
#include <string>
#include <vector>
#include "history.h"
#ifdef ROWS4096
#define API(x) history4096_##x
#define SPACE short_format
#define SHAPE 10, "0,44,15,20;4,32,14,16;4,24,13,18"
#else
#define API(x) history16384_##x
#define SPACE long_format
#define SHAPE 12, "0,56,16,19;4,36,16,16;4,25,16,17:8,8"
#endif
namespace SPACE {
#include "chain.h"
#include "verifier.h"
#include "format_digest.h"
static Fmt format;
static Shape *shape;
static u64 digest[4];
static const u32 NOWHERE = ~0u;
static vector<u32> place;                   // variable -> word of the builder
static vector<std::pair<u32, u32>> one_bit; // variable -> control word of the node that shows it

// Runs the verifier on fresh words for the statement.
static int run(const u64 *statement, const u64 *proof, size_t words, int record) {
  cx = Cx();
  tpp = 0;
  cx.rec = record;
  cx.pf = proof;
  cx.pl = words;
  VF sw;
  for (int i = 0; i < NST; i++) sw.push_back(hintk(statement[i]));
  VT t;
  for (int i = 0; i < 4; i++) t.st[i] = F(digest[i]);
  child_verify(t, format, *shape, sw);
  if (cx.pp != cx.pl) cx.fail("length");
  return cx.bad;
}

// Numbers calls and hints as the text does: calls in order from 1; a group of hints at each row that first names them.
static void number(const vector<Step> &steps) {
  vector<u32> words;
  u32 call = 1, group = 1, last_call = 0, fresh = 0, stratum = 0;
  long loose = -1; // the 57 free words above the first layer follow the first copy
  auto put = [&](u32 variable, u32 key) {
    if (place.size() <= variable) place.resize((variable | 255) + 1, NOWHERE);
    place[variable] = key;
  };
  auto hints = [&](size_t from, int n) {
    for (int i = 0; i < n; i++) put(256 * group + 193 + i, words[from + i]);
    group++;
  };
  for (auto &s : steps) {
    if (s.kind == 'w') {
      words.push_back(s.key);
      fresh++;
      if (words.size() <= NST + 1) put(192 + words.size(), s.key);
      if (loose >= 0 && words.size() == loose + 57) hints(loose, 57), loose = -2;
      continue;
    }
    if (s.kind == 'c') {
      for (int j = 0; j < 22; j++) put(256 * call + 166 + j, s.key | j);
      call++;
      last_call = s.key;
    }
    if (s.kind == 'r') {
      std::string name = s.name;
      if (name == "inv" || name == "copy" || name == "end" || name == "norm") hints(words.size() - 3, 3);
      if (name == "copy" && loose == -1) loose = words.size();
      if (name == "stratum") hints(words.size() - 20 + 5 * (stratum++ % 4), 2);
      if (name == "bit" && !fresh) one_bit.push_back({256 * group + 193, last_call | wLF});
      if (name == "bit") hints(words.size() - fresh, fresh);
    }
    fresh = 0;
  }
}

// One read of the ledger's form as a row of the table; returns the port that the read ends, or -1.
static int table_row(const u64 *read, Rw &row, Wd &key) {
  auto word = [&](int i) { return read + 6 * i; };
  auto num = [&](int i) { return read[6 * i + 4]; };
  auto bit = [&](int i) { return read[6 * i + 5]; };
  const int d = DEP - 1;
  int depth = 1;
  while (depth <= d && !bit(2 * d + 4 + depth)) depth++;
  u64 leaf = 0;
  for (int l = 0; l < depth; l++) leaf |= (bit(2 * l + 3) | bit(2 * l + 4) << 1) << 2 * l;
  memcpy(key.data(), word(4 * d + 9), 32);
  row = {};
  row_tag(row, key, num(1));
  for (int l = 0; l <= DEP; l++)
    if (l < depth || l == DEP)
      for (int j = 0; j < 4; j++) memcpy(row.w + 16 * l + 4 * j, word(4 * l + 1 + j), 32);
  row_fin(row, depth, leaf, bit(2) ? 2 : bit(1), num(1) | num(0) << 24 | num(2) << 48 | cC, word(0));
  for (int j = 0; j < MR; j++)
    if (bit(3 * d + 6 + j)) return j;
  return -1;
}

static size_t prove(St &st, vector<Rw> &rows, u64 *proof) {
  size_t room = format.J << format.LR;
  for (size_t i = room; i < rows.size(); i++)
    for (u64 y : rows[i].w)
      if (y) return 0;
  if (rows.size() > room) rows.resize(room);
  for (;; st.z[0]++) {
    Tr t;
    memcpy(t.st, digest, 32);
    try {
      if (!child_prove(t, format, *shape, st, rows)) continue;
    } catch (int) { // grinding reached its cap of 64 times the mean
      continue;
    }
    memcpy(proof, t.pf.data(), 8 * t.pf.size());
    return t.pf.size();
  }
}

static void open(const u64 *chain_id, int log_rows, const char *text) {
  hc_init();
  pcs_init();
  memcpy(PK, chain_id, 32);
  format = {4, 2, NSL, log_rows};
  shape = new Shape(format, text);
  format_digest(format, *shape, text, digest);
  vector<Step> steps;
  u64 zero[NST] = {};
  trace = &steps;
  run(zero, 0, 0, 1);
  trace = 0;
  number(steps);
}
} // namespace SPACE
using namespace SPACE;

extern "C" void API(open)(const uint64_t chain_id[4]) {
  open(chain_id, SHAPE);
  fast = 1;
}

extern "C" size_t API(prove)(uint64_t *statement, const uint64_t *reads, size_t n, uint64_t *proof) {
  Ch chain;
  vector<Rw> rows;
  for (size_t i = 0; i < n; i++) {
    Wd key;
    rows.emplace_back();
    int port = table_row(reads + HISTORY_READ * i, rows.back(), key);
    if (port >= 0) chain.add(port, statement, key, rows), rows.clear();
  }
  return rows.empty() ? prove(*(St *)statement, chain.r, proof) : 0;
}

extern "C" size_t API(variables)(void) { return place.size(); }

extern "C" int API(values)(const uint64_t *statement, const uint64_t *proof, size_t words, uint64_t *value) {
  int bad = run(statement, proof, words, 0);
  for (size_t v = 0; v < place.size(); v++) value[v] = place[v] == NOWHERE ? 0 : cx.at(place[v]);
  for (auto &b : one_bit) value[b.first] = cx.at(b.second) != (LF0 | 3ull << 57);
  value[168] = 1;
  return bad;
}

#ifdef TOOL
#include "tool.h"
#endif
