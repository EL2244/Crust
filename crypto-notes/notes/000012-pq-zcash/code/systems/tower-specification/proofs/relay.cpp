// relay FILES RECORDS : the relay rule on the wallet proofs of each record (item V, item S, proof V, proof S).
// A proof's last five rounds run on public data, so anyone can redo them with other nonces. The rule asks for the least winning ones.
// The program also moves each proof's last nonce to the next winning one, and tests that the result verifies and fails the rule.
#include <chrono>
#include <iterator>
#include "check.h"
#include "simd.h"
#include "verifier.h"
using namespace wallet;
using std::string;
using std::vector;

enum { ITEM = 32, PUBLIC_ROUNDS = 5, ROUND_DEGREE = 6 };

// Notes the size of each message of the transcript.
struct Recorder : ValueChannel {
  using ValueChannel::ValueChannel;
  vector<std::pair<int, int>> sizes;
  Step<F> step(int bytes, int lag) { return sizes.push_back({bytes, lag}), ValueChannel::step(bytes, lag); }
};

static string first_word(const string& file) {
  string s;
  std::ifstream(file) >> s;
  return s;
}

struct Lane {
  Circuit circuit;
  Checker checker;
  vector<std::pair<int, int>> sizes;
  Lane(const string& files, const string& name)
      : circuit(Shape::parse(first_word(files + "/" + name + ".shape").c_str()), read_words((files + "/" + name + ".circ").c_str())),
        checker((files + "/" + name + ".prog").c_str()) {
    vector<u8> zero(bytes() + 64);
    Recorder r(circuit, zero.data());
    Verifier<Recorder>(circuit, r).run();
    sizes = r.sizes;
  }
  size_t bytes() const { return circuit.format.record_bytes(); }

  // The least winning nonce from `from` on, for the call with input x and this tag.
  u64 winner(const u64* x, u64 base, u64 from) const {
    Simd in[25], out[25];
    for (int i = 0; i < 25; i++) in[i] = splat(x[i]);
    for (;; from += 8) {
      Simd t = vec_of([&](int e) { return base + from + e; });
      if (int found = keccak8_ground(in, &t, (1ull << circuit.format.grind(ROUND_DEGREE)) - 1, out)) return from + __builtin_ctz(found);
    }
  }

  // Runs the transcript. With `move`, the last nonce is replaced by the next winning one.
  bool least(u8* record, bool move = false) const {
    const Format& f = circuit.format;
    u8* p = record + 8 * f.head_words();
    u64 state[4];
    memcpy(state, p, 32), p += 32;
    int steps = Format::calls_for(f.cap_words());
    bool ok = true;
    for (size_t k = 0; k < sizes.size(); k++) {
      auto [bytes, lag] = sizes[k];
      int calls = Format::calls_for((bytes + 7) / 8) + lag;
      for (int j = 0; j < calls; j++) {
        u64 x[25] = {state[0], state[1], state[2], state[3]};
        memcpy(x + 4, p + std::min(bytes, 128 * j), std::clamp(bytes - 128 * j, 0, 128));
        u32 nonce = 0;
        if (j + 1 == calls) {
          memcpy(&nonce, p + bytes, Format::NONCE_BYTES);
          if (k + PUBLIC_ROUNDS >= sizes.size()) ok &= winner(x, tag(STEP, steps), 0) == nonce;
          if (move && k + 1 == sizes.size()) nonce = winner(x, tag(STEP, steps), nonce + 1), memcpy(p + bytes, &nonce, Format::NONCE_BYTES);
        }
        x[TAG_LANE] = tag(STEP, steps++, nonce);
        keccak_f(x);
        memcpy(state, x, 32);
      }
      p += bytes + Format::NONCE_BYTES;
    }
    return ok;
  }
};

int main(int argc, char** argv) {
  if (argc < 3) return puts("relay FILES RECORDS"), 2;
  Lane lanes[2] = {{argv[1], "V"}, {argv[1], "S"}};
  std::ifstream in(argv[2], std::ios::binary);
  vector<u8> pair(lanes[0].bytes() + lanes[1].bytes()), record[2];
  vector<double> ms;
  long passed = 0, verified = 0, relayed = 0;
  while (in.read((char*)pair.data(), pair.size())) {
    for (int i = 0; i < 2; i++) {
      const u8* rest = pair.data() + 2 * ITEM + (i ? lanes[0].bytes() - ITEM : 0);
      record[i].assign(pair.data() + ITEM * i, pair.data() + ITEM * (i + 1));
      record[i].insert(record[i].end(), rest, rest + lanes[i].bytes() - ITEM);
    }
    auto start = std::chrono::steady_clock::now();
    passed += lanes[0].least(record[0].data()) & lanes[1].least(record[1].data());
    ms.push_back(std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count());
    for (int i = 0; i < 2; i++) {
      lanes[i].least(record[i].data(), true);
      verified += lanes[i].checker.accepts(record[i].data(), lanes[i].bytes());
      relayed += lanes[i].least(record[i].data());
    }
  }
  if (ms.empty()) return puts("no records"), 2;
  std::sort(ms.begin(), ms.end());
  printf("payments %zu, passing the rule %ld; proofs with the last nonce moved %zu, verifying %ld, passing the rule %ld\n", ms.size(), passed,
         2 * ms.size(), verified, relayed);
  fprintf(stderr, "ms a payment: least %.3f, median %.3f, most %.3f\n", ms.front(), ms[ms.size() / 2], ms.back());
  return passed != long(ms.size()) || verified != long(2 * ms.size()) || relayed;
}
