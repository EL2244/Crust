// slot_test one|many              : tests of the slot program, on the stand-in for the link
// slot_test one|many list         : the classes of constraints
// slot_test one|many CLASS out    : 64 records, the first with one false constraint of this class; prints the batch prover's FAULT
#include <fstream>
#include <random>
#include "slot_rows.h"
using namespace slot;
using Names = std::map<std::string, F>;  // false constraints by class, with the sum of their values

// Runs a program that has no computed hints. flip changes an input lane just before its call, and block replaces the outputs of a call.
struct Run {
  const Builder& b;
  Vec<u64> lanes;
  u32 flip = NO_LANE, replaced = NO_LANE;
  int bit = 0;
  const u64* block = nullptr;
  u64 lane(u32 l) const { return l == NO_LANE ? 0 : lanes[l]; }
  Names operator()(const Vec<u8>& record) {
    const Program& p = b.p;
    auto word = [&](u32 at) { u64 w; return memcpy(&w, &record[at], 8), w; };
    lanes.assign(p.lanes(), 0);
    for (auto& o : p.ops) {
      if (o.type == LaneOp::READ) lanes[o.d] = word(o.a) ^ lane(o.b);
      if (o.type == LaneOp::XOR) lanes[o.d] = o.c ^ lane(o.a);
      if (o.type != LaneOp::CALL) continue;
      if (flip / 50 == o.d) lanes[flip] ^= 1ull << bit;
      u64 x[25];
      for (int l = 0; l < 25; l++) x[l] = lanes[in_lane(o.d, l)];
      keccak_f(x);
      for (int l = 0; l < 25; l++) lanes[out_lane(o.d, l)] = o.d == replaced && l < RATE ? block[l] : x[l];
    }
    Vec<F> v(p.wires.size());
    for (size_t i = 0; i < v.size(); i++) {
      const Wire& w = p.wires[i];
      if (w.type == Wire::PUBLIC) v[i] = F(word(8 * w.k));
      if (w.type == Wire::VIEW)
        for (int h = 0; h < 2; h++) for (u64 x = lane(w.lane[2 * h]); x; x &= x - 1) v[i] += p.maps[128 * w.map + 64 * h + __builtin_ctzll(x)];
      if (w.type != Wire::SUM) continue;
      v[i] = p.constants[w.k];
      for (u32 j = 0; j < w.plain; j++) v[i] += v[p.plain[w.first_plain + j]];
      for (u32 j = w.first_scaled; j < w.first_scaled + w.scaled; j++) v[i] += v[p.scaled[j].wire] * p.constants[p.scaled[j].constant];
      for (u32 j = w.first_product; j < w.first_product + w.products; j++) v[i] += v[p.products[j].u] * v[p.products[j].v];
    }
    Names bad;
    for (size_t i = 0; i < p.zero.size(); i++) if (!v[p.zero[i]].zero()) bad[b.zero_name[i]] += v[p.zero[i]];
    for (size_t i = 0; i < p.fixed.size(); i++) {
      auto& r = p.fixed[i];
      F e = F(lane(r.lane[0]) ^ lane(r.lane[1]), lane(r.lane[2]) ^ lane(r.lane[3])) + r.value;
      if (!e.zero()) bad[b.fixed_name[i]] += e;
    }
    return bad;
  }
  void stream(int n, u64* x) const { for (int l = 0; l < RATE; l++) x[l] = lanes[out_lane(b.stream[n], l)]; }
};

// SampleInBall of FIPS 204 on one block; false if it needs more
static bool sample_in_ball(const u64* block, int* c) {
  const u8* at = (const u8*)block + 8;
  std::fill(c, c + 256, 0);
  for (int i = 196; i < 256; i++) {
    int j;
    do { if (at == (const u8*)block + 136) return false; j = *at++; } while (j > i);
    c[i] = c[j], c[j] = block[0] >> (i - 196) & 1 ? -1 : 1;
  }
  return true;
}

// The equations of Lean's ManyImage, on bits placed by pos0 and the tables of the lane section
static bool many_relation(const Vec<u32>& section, std::function<long(long)> bit) {
  const long q = 8380417, T1 = many_set::FORM_BOUND;
  auto number = [&](int count, auto at) { long v = 0; for (int b = 0; b < count; b++) v += bit(at(b)) << b; return v; };
  Vec<long> x(4096), z(256), t(256);
  long norm = number(63, [](int b) { return 64 * 1816 + b; });
  for (int i = 0; i < 4096; i++) {
    x[i] = number(16, [&](int b) { return 16 * i + b; }) + (bit(64 * 1024 + i) << 16) + (i < 2560 ? -(1 << 16) : (bit(64 * 1088 + i - 2560) << 17) - (1 << 17));
    norm += x[i] * x[i];
  }
  for (int u = 0; u < 256; u++) z[u] = number(3, [&](int b) { return 64 * 1656 + 256 * b + u; }) - 8 * bit(64 * 1656 + 768 + u);
  bool ok = norm == many_set::NORM_BOUND;
  for (int i = 0; i < 512; i++) {
    long s = number(16, [&](int b) { return 64 * 1672 + 16 * i + b; }) + (bit(64 * 1800 + i) << 16) + bit(64 * 1800 + 512 + i) * (2 * T1 + 1 - (1 << 17)), form = 0;
    for (int u = 0; u < 256; u++) form += z[u] * int(section[67648 / 4 + (u + 64 * (i / 128)) * (2 * (i % 128) + 1) % 512]);
    ok &= form - s + T1 == 0;
  }
  for (int k = 0; k < 6; k++) {
    for (int m = 0; m < 256; m++) t[m] = number(14, [&](int b) { return 64 * (1304 + 32 * ((6 * b + k) / 8) + m / 8) + 8 * (m % 8) + (6 * b + k) % 8; });
    for (int i = 0; i < 256; i++) {
      long e = x[2560 + 256 * k + i] - 32736 * number(8, [&](int b) { return 64 * 1112 + 8 * (256 * k + i) + b; });
      for (int m = 0; m < 256; m++) {
        long d = (i - m) & 255, y = (int(section[16 + 256 * (11 * k + 10) + d]) - 512 * t[d]) * z[m];
        for (int j = 0; j < 10; j++) y += int(section[16 + 256 * (11 * k + j) + d]) * x[256 * j + m];
        e += m > i ? -y : y;
      }
      ok &= e % q == 0;
    }
  }
  return ok;
}

int main(int argc, char** argv) {
  if (argc < 2) return puts("slot_test one|many [list | CLASS out]"), 2;
  Signatures s(*argv[1] == 'm');
  const Form& f = s.f;
  Program link = chains_only(f, s.id);
  Builder full(f, link, s.id);
  std::mt19937_64 g(1);
  Vec<Vec<u8>> rows(8, Vec<u8>(s.wire_rows())), records(8, Vec<u8>(full.p.record_bytes));
  u64 items[8][4];
  for (int i = 0; i < 8; i++) {
    for (u64& w : items[i]) w = g();
    s.sample_rows(i, (u8*)items[i], rows[i].data()), s.record((u8*)items[i], 0, rows[i].data(), records[i].data());
  }
  // What the prover chooses freely follows the fault: the ball's hints, and the listed item.
  auto follow = [&](Run& run, Vec<u8>& r, Fault fault = {}, int row = 0) {
    run(r);
    bool ends = true;
    for (int n = 0; n < ROWS && !f.many; n++) {
      u64 x[RATE];
      F ball[ONE.ball_hints()];
      run.stream(n, x), ends &= solve_ball(x, ball, n == row ? fault : Fault()) == END, memcpy(&r[full.ball_at[n]], ball, sizeof ball);
    }
    for (int l = 0; l < 4 && f.many; l++) memcpy(&r[8 * l], &run.lanes[out_lane(full.item, l)], 8);
    return ends;
  };
  struct Part { const char* name; Fault fault; int count; };
  const Part parts[] = {{"ball: byte", {Fault::BYTE}, BYTES}, {"ball: positions", {Fault::POSITIONS}, 4}, {"ball: step", {Fault::STEP}, STEPS},
                        {"ball: read", {Fault::READ}, STEPS}, {"ball: result", {Fault::RESULT}, 4}};
  if (argc == 3) {
    for (auto& t : full.tied) puts(t.first.c_str());
    if (f.many) puts("item: listed");
    else for (auto& q : parts) puts(q.name);
    return 0;
  }
  if (argc > 3) {
    std::string name = argv[2];
    bool known = full.tied.count(name) || (f.many && name == "item: listed");
    for (auto& q : parts) known |= !f.many && name == q.name;
    if (!known) return fprintf(stderr, "no class %s\n", argv[2]), 2;
    Run run{full};
    if (full.tied.count(name)) run.flip = full.tied[name].back(), run.bit = 5, follow(run, records[0]), printf("%u,0,5,0\n", run.flip);
    for (auto& q : parts)
      if (name == q.name) follow(run, records[0], {q.fault.part, 3, q.fault.part == Fault::BYTE ? 2 * PLACE[CARRY + 7] : q.fault.part == Fault::READ ? 62 : 2});
    if (name == "item: listed") records[0][0] ^= 1;
    std::ofstream o(argv[3], std::ios::binary);
    for (int i = 0; i < 64; i++) o.write((char*)records[i ? 1 + i % 7 : 0].data(), full.p.record_bytes);
    return 0;
  }
  int failures = 0;
  auto report = [&](const std::string& what, long good, long of) { printf("%-58s %ld of %ld\n", what.c_str(), good, of), failures += good != of || !of; };

  long good = 0, same = 0;
  for (int i = 0; i < 8; i++) {
    Run run{full};
    good += run(records[i]).empty();
    for (int n = 0; n < ROWS; n++) {
      Vec<u64> w(f.words);
      s.words(&rows[i][(f.many ? 64 : 0) + n * s.wire_row()], f.many ? &rows[i][32] : (u8*)items[i], n, w.data());
      bool ok = true;
      for (int k = 0; k < f.words; k++) ok &= w[k] == (run.lane(full.lanes[0][n * f.words + k]) ^ run.lane(full.lanes[1][n * f.words + k]));
      same += ok;
    }
  }
  report("honest records accepted", good, 8), report("rows whose lane words are the verifier's witness", same, 8 * ROWS);

  for (auto& [name, lanes] : full.tied) {  // every tied lane
    Builder control(f, link, s.id, name);
    long refused = 0, passed = 0;
    for (u32 l : lanes) {
      Run run{full, {}, l, NO_LANE, int(g() % 64)}, other{control, {}, l, NO_LANE, run.bit};
      Vec<u8> r = records[g() % 8];
      follow(run, r);
      Names bad = run(r);
      refused += bad.size() == 1 && bad.count(name), passed += other(r).empty();
    }
    report(name + ", refused by it alone", refused, lanes.size()), report("  accepted without it", passed, lanes.size());
  }
  if (f.many) {
    Vec<u32> section = s.section(full, nullptr);
    long hold = 0;
    for (int i = 0; i < 8 * ROWS; i++) {
      Run run{full};
      run(records[i / ROWS]);
      hold += many_relation(section, [&](long at) { int k = i % ROWS * f.words + at / 64; return long((run.lane(full.lanes[0][k]) ^ run.lane(full.lanes[1][k])) >> at % 64 & 1); });
    }
    report("rows whose lane words meet the lane's equations", hold, 8 * ROWS);
    Builder control(f, link, s.id, "item: listed");
    for (auto [what, at] : {std::pair("listed item", 0u), {"link's item", u32(ITEM)}, {"token", link.record_bytes + ITEM}, {"message", link.record_bytes + 2 * ITEM}}) {
      long refused = 0, passed = 0;
      for (int i = 0; i < 32; i++) {
        Vec<u8> r = records[i % 8];
        r[at + i] ^= 1 << g() % 8;
        Names bad = Run{full}(r);
        refused += bad.size() == 1 && bad.count("item: listed"), passed += Run{control}(r).empty();
      }
      report(std::string("another ") + what + ", refused by the listed item alone", refused, 32), report("  accepted without it", passed, 32);
    }
    return failures;
  }

  for (auto& q : parts) {  // every bit of a hint, at a place where the other constraints can still be solved
    Builder control(f, link, s.id, q.name);
    long refused = 0, passed = 0;
    for (int bit = 0; bit < 128; bit++) {
      int row = bit & 1, tries = 0;
      u64 small[RATE];  // a false top bit of the counter leaves 64 more bytes to take, so it needs a block of small bytes
      for (u64& w : small) w = g() & 0x7f7f7f7f7f7f7f7f;
      u32 replaced = q.fault.part == Fault::BYTE && bit == 2 * PLACE[6] ? full.stream[row] : NO_LANE;
      Run run{full, {}, NO_LANE, replaced, 0, small}, other{control, {}, NO_LANE, replaced, 0, small};
      Vec<u8> r;
      do r = records[g() % 8]; while (!follow(run, r, {q.fault.part, int(g() % q.count), bit}, row) && ++tries < 999);
      Names bad = run(r);
      refused += bad.size() == 1 && bad[q.name] == F::bit(bit), passed += other(r).empty();
    }
    report(std::string(q.name) + ", one false bit, refused by it alone", refused, 128), report("  accepted without it", passed, 128);
  }

  // Chosen blocks in place of the stream: uniform, with few small bytes, with many repeats, and near the index
  Builder control(f, link, s.id, "ball: end");
  long ended = 0, right = 0, over = 0, refused = 0, passed = 0;
  for (int i = 0; i < 4000; i++) {
    u64 block[RATE];
    for (u64& w : block) w = g();
    for (int t = 8; t < 136; t++) {
      u8& x = ((u8*)block)[t];
      if (i % 4 == 1 && g() % 100 < 53) x = 255;
      if (i % 4 == 2) x = g() % 4 ? x % 3 * 97 : x;
      if (i % 4 == 3) x = 190 + x % 66;
    }
    Run run{full, {}, NO_LANE, full.stream[0], 0, block}, other{control, {}, NO_LANE, full.stream[0], 0, block};
    Vec<u8> r = records[0];
    follow(run, r);
    Names bad = run(r);
    int c[256];
    if (sample_in_ball(block, c)) {
      bool ok = bad.empty();
      for (int d = 0; d < 256; d++) { u64 w = run.lane(full.lanes[0][f.c + d / 32]) >> 2 * (d % 32); ok &= int(w & 1) - int(w >> 1 & 1) == c[d]; }
      ended++, right += ok;
    } else over++, refused += bad.size() == 1 && bad.count("ball: end"), passed += other(r).empty();
  }
  report("blocks on which SampleInBall ends: accepted, with its c", right, ended);
  report("blocks too short: refused by ball: end alone", refused, over), report("  accepted without it", passed, over);
  return failures;
}
