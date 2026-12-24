// The randomness of a process. Provers' tapes, their keys and the test accounts all derive from one 32-byte seed,
// drawn from the operating system at start. With FIXED_SEED set in the environment they derive from constants
// instead, which makes a run repeatable; run.sh uses this for the stored outputs.
#pragma once
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <sys/random.h>

struct ProcessSeed {
  std::array<unsigned char, 32> bytes = {};  // all zero if fixed
  bool fixed;
  ProcessSeed() : fixed(getenv("FIXED_SEED") != nullptr) {
    if (!fixed && getrandom(bytes.data(), 32, 0) != 32) {
      puts("no randomness from the operating system");
      exit(1);
    }
  }
};
static const ProcessSeed SEED;

// SHA-256 of the tag, the counter and the seed.
static void seeded_bytes(unsigned char out[32], const char* tag, u64 i) {
  unsigned char in[96] = {};
  strncpy((char*)in, tag, 48);
  memcpy(in + 48, &i, 8);
  memcpy(in + 64, SEED.bytes.data(), 32);
  SHA256(in, 96, out);
}

// A secret field element, uniform below 2^254.
static F seeded_field(const char* tag, u64 i) {
  if (SEED.fixed) return hashF(tag, i);
  F a;
  seeded_bytes((unsigned char*)a.l, tag, i);
  a.l[3] &= P3 - 1;
  return a;
}

// The key under which a prover derives its masks and column pads.
static void prover_key(unsigned char key[32]) {
  if (SEED.fixed) {
    memset(key, 0, 32);
    key[0] = 7;
  } else {
    seeded_bytes(key, "prover key", 0);
  }
}

// The seed of member i of test account id.
static void member_seed(unsigned char s[32], u64 id, int i) {
  if (SEED.fixed) {
    memset(s, 0, 32);
    memcpy(s, &id, 8);
    s[9] = i;
  } else {
    seeded_bytes(s, "member", id << 8 | i);
  }
}
