// ledger.cc: what a validator computes besides checking the proof, by the recursive design's rules: the root of a list of payments, the
// header hash H(id, rank, key, root, acc), and the decision of the accumulator on the master table.
#include <bits/stdc++.h>
#include <immintrin.h>
#include <omp.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <unistd.h>
namespace {
#include "base.h"
#include "field.h"
#define BAD(c) \
  if (c) throw Reject{"circuit files: " #c};
#include "seal_tables.h"
#include "master_table.h"
Cy rules;
MasterTable master;
u32 header_key[16];
} // namespace
#include "ledger.h"

bool ledger_open(const u8 *tables, const u8 *end, const u8 *key_and_tag, u64 network) {
  try {
    memcpy(rules.key, key_and_tag, 32);
    memcpy(rules.tag, key_and_tag + 32, 64);
    BAD(memcmp(rules.tag + 6, &network, 8))
    rules.xe[0] = 1;
    rules.xe[1] = (F)TH_HI << 64 | TH_LO;
    master.read(tables, end, &rules);
    BAD(tables != end)
    rules.setup();
  } catch (Reject &r) {
    puts(r.why);
    return false;
  }
  u32 zero[16] = {};
  strcpy((char *)header_key, "pq shielded testagg");
  b3c(IV, header_key, 0, 19, 43, header_key); // BLAKE3 derive_key: the context, then empty key material
  b3c(header_key, zero, 0, 0, 75, header_key);
  return true;
}

bool ledger_root(const vector<u8> &list, u64 *root) {
  try {
    if (list.size() < 36) return false;
    rules.root(list, root);
  } catch (Reject &) {
    return false;
  }
  return true;
}

// Keyed BLAKE3 on 1,400 bytes: two chunks and their parent.
void ledger_header(u64 id, u64 rank, const u64 *root, const void *acc, u64 *h) {
  const u32 n = 80 + ACC_BYTES;
  u64 m[184] = {id, rank};
  u32 chunk[32], o[16];
  memcpy(m + 2, rules.key, 32);
  memcpy(m + 6, root, 32);
  memcpy(m + 10, acc, ACC_BYTES);
  for (u32 i = 0; i < n; i += 64) {
    bool first = i % 1024 == 0, last = i == 960 || i + 64 >= n;
    b3c(first ? header_key : o, (u32 *)m + i / 4, i / 1024, min(64u, n - i), 16 | first | 2 * last, o);
    memcpy(chunk + 8 * (i / 1024), o, 32);
  }
  b3c(header_key, chunk, 0, 64, 28, o);
  memcpy(h, o, 32);
}

bool ledger_decide(const void *acc) {
  E3 a[MasterTable::VARS + 1];
  RecursiveDesign::load(acc, a);
  E3 y = master.value(a) ^ a[MasterTable::VARS];
  return !(y.a | y.b | y.c);
}
