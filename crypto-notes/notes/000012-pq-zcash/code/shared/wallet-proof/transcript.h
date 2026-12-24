// transcript.h: the prover's transcript. It writes the record, hashes each message and searches for its nonce.
#pragma once
#include <functional>
#include "shape.h"
#include "simd.h"

namespace wallet {
struct Answer {
  u64 lane[25];
  F challenge(int i) const { return F(lane[4 + 2 * i], lane[5 + 2 * i]); }
};
inline bool outside_k(const F& x) {  // public x
  static const TableMap conjugate(LinearMap::of([](int i) { return frob(F::bit(i), 64); }));
  return conjugate(x) != x;
}

struct Transcript {
  using Test = std::function<bool(const Answer&)>;
  int domain = 0;
  u8* out = nullptr;  // where the next message goes
  Digest state{}, first_state{};
  int steps = 0;
  Answer answer;
  std::vector<Answer> log;                  // the answers of this run
  const std::vector<Answer>* replay = nullptr;  // for tests: answers to use in place of the hash
  std::function<void(int round, u8* message, int bytes)> tamper;  // for tests: changes a message before it is hashed

  void write(const void* p, size_t n) { std::copy_n((const u8*)p, n, out), MARK_PUBLIC(out, n), out += n; }
  // Absorbs the words of the first steps, which have no nonce.
  void begin(const Digest& start, const std::vector<u64>& cap) {
    state = start, steps = 0, log.clear();
    MARK_PUBLIC(cap.data(), 8 * cap.size());
    for (size_t o = 0; o < cap.size(); o += MESSAGE_LANES) {
      u64 x[25] = {};
      memcpy(x + 4, cap.data() + o, 8 * std::min<size_t>(MESSAGE_LANES, cap.size() - o));
      call(x);
    }
    first_state = state;
  }
  void seeds(u64* lanes, int calls) {  // 20 lanes a call
    for (int j = 0; j < calls; j++) {
      u64 x[25] = {first_state[0], first_state[1], first_state[2], first_state[3]};
      x[TAG_LANE] = tag(SEED + 16 * domain, j);
      keccak_f(x);
      memcpy(lanes + TAG_LANE * j, x, 8 * TAG_LANE);
    }
  }
  // Sends a message and takes the least nonce whose answer has its ground bits zero, all eight challenges outside K, and passes the test.
  // False if no nonce below 2^cap does.
  bool send(const void* message, int bytes, int ground, const Test& test = nullptr, int lag = 0, int cap = 0) {
    u8* m = out;
    write(message, bytes);
    if (tamper) tamper(log.size(), m, bytes);
    int calls = Format::calls_for((bytes + 7) / 8) + lag;
    u64 x[25];
    for (int j = 0; j < calls; j++) {
      memset(x, 0, sizeof x);
      memcpy(x + 4, m + std::min(bytes, 128 * j), std::clamp(bytes - 128 * j, 0, 128));
      if (j + 1 < calls) call(x);
    }
    u32 nonce = 0;
    if (replay) answer = (*replay)[log.size()], steps++;
    else if (!search(x, ground, cap ? cap : ground + 8, test, nonce)) return false;
    write(&nonce, Format::NONCE_BYTES);
    memcpy(state.data(), answer.lane, 32);
    log.push_back(answer);
    return true;
  }

 private:
  void call(u64* x) {
    memcpy(x, state.data(), 32);
    x[TAG_LANE] = tag(STEP + 16 * domain, steps++);
    keccak_f(x);
    memcpy(state.data(), x, 32);
  }
  bool search(u64* x, int ground, int cap, const Test& test, u32& nonce) {
    Simd in[25], result[25];
    memcpy(x, state.data(), 32);
    for (int i = 0; i < 25; i++) in[i] = splat(x[i]);
    u64 base = tag(STEP + 16 * domain, steps++);
    for (u64 from = 0; from >> cap == 0; from += 8) {
      Simd t = vec_of([&](int e) { return base + from + e; });
      hash_calls += 8;
      for (int found = keccak8_ground(in, &t, (1ull << ground) - 1, result); found; found &= found - 1) {
        int e = __builtin_ctz(found);
        for (int i = 0; i < 25; i++) answer.lane[i] = words(result + i)[e];
        bool pass = true;
        for (int i = 0; i < 8; i++) pass &= outside_k(answer.challenge(i));
        if (pass && (!test || test(answer))) return nonce = from + e, true;
      }
    }
    return false;
  }
};
}  // namespace wallet
