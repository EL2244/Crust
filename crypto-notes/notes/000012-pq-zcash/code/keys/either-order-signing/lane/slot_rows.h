// From a link and two rows to the record of a slot
#pragma once
#include "../../../shared/shifted-keys/include/shifted_keys.h"
#include "../link/schemes.h"
#include "slot_build.h"

namespace slot {
namespace many_set {
using u32 = uint32_t;
#include "../../rerandomisable-lattice-signatures/table_full.h"
inline constexpr long FORM_BOUND = T1C, NORM_BOUND = B2S;
#undef Q
}  // namespace many_set
enum { Z = 507783, U = 392960 };

struct Signatures : link_proof::Scheme {
  const Form& f;
  Digest id;
  explicit Signatures(bool many) : Scheme(many), f(many ? MANY : ONE) { memcpy(id.data(), pid, 32); }
  int wire_row() const { return many ? SKM_ROW : SK_ROW; }
  int key_bytes() const { return 8 * (f.c - f.t); }
  int wire_rows() const { return ROWS * wire_row() + (many ? 64 : 0); }  // many messages: token and message first

  // The lane section. even is the program of the slot's even half, if it has one.
  Vec<u32> section(const Builder& b, const Program* even) const {
    Vec<u32> s(f.lanes_at() / 4);
    Vec<int32_t> a(66 * 256);
    s[0] = many ? 0x65646977 : 0x656e616c, s[1] = ROWS, s[2] = even ? even->calls : 0, s[3] = even ? even->hints : 0;
    if (many) skm_matrix(many_params, 0, a.data()), memcpy(&s[16], a.data(), 66 * 1024), memcpy(&s[67648 / 4], many_set::CS, 2048);
    else {
      sk_matrix(one_params, 0, a.data());
      for (int k = 0; k < 8; k++) for (int j = 0; j < 7; j++) memcpy(&s[8 + 256 * (8 * j + k)], &a[256 * (7 * k + j)], 1024);
    }
    for (auto& l : b.lanes) s.insert(s.end(), l.begin(), l.end());
    return s;
  }

  // The words of a row that the verifier outside the circuit accepts, in the order of Lean's pos
  bool words(const u8* row, const u8* message, int n, u64* o) const {
    int32_t z0[256], z[2560], u[2048], w[2048], forms[512];
    memset(o, 0, 8 * f.words);
    auto put = [&](long word, long at, long value, int from, int count, int step = 1) {
      for (int q = 0; q < count; q++) { long i = 64 * word + at + q * step; o[i / 64] |= u64(value >> (from + q) & 1) << i % 64; }
    };
    auto code = [](long v, int bits, long top) { return v >> bits ? (v - top) | 1l << bits : v; };  // with one more weight, top
    if (many) {
      if (!skm_verify(many_params, row, message, n, z0, z, u, w, forms)) return false;
      long slack = many_set::NORM_BOUND;
      for (int i = 0; i < 4096; i++) {
        long x = i < 2560 ? z[i] : u[i - 2560], v = x + (i < 2560 ? 1 << 16 : 1 << 17);
        slack -= x * x, put(0, 16 * i, v, 0, 16), put(1024, i, v, 16, 1);
        if (i >= 2560) put(1088, i - 2560, v, 17, 1);
      }
      for (int i = 0; i < 1536; i++) put(f.w, 8 * i, w[i], 0, 8);
      u8* key = (u8*)(o + f.t);
      memcpy(key, row, 2560);
      for (int i = 0; i < 256; i++) key[2560 + i] = row[2560 + i / 2] >> 4 * (i % 2) & 15;
      for (int i = 0; i < 256; i++) put(f.c, i, z0[i], 0, 4, 256);
      for (int i = 0; i < 512; i++) {
        long v = code(forms[i] + many_set::FORM_BOUND, 17, 2 * many_set::FORM_BOUND + 1 - (1 << 17));
        put(1672, 16 * i, v, 0, 16), put(1800, i, v, 16, 2, 512);
      }
      return o[1816] = slack, true;
    }
    u8 kd[32], mu[64];
    sk_kd(one_params, n, row, kd), sk_mu(one_params, kd, message, n, 0, mu);
    if (!sk_verify(one_params, row, mu, row + SK_KEY, z, u, w, z0)) return false;
    for (int i = 0; i < 1792; i++) { long v = code(z[i] + Z, 19, 2 * Z + 1 - (1 << 19)); put(0, 16 * i, v, 0, 16), put(448, 4 * i, v, 16, 4); }
    for (int i = 0; i < 2048; i++) {
      if (u[i] == -U) return false;
      long v = code(u[i] + U - 1, 19, 2 * U - (1 << 19));
      put(560, 16 * i, v, 0, 16), put(1072, 4 * i, v, 16, 4), put(f.w, 4 * i, w[i], 0, 4);
    }
    memcpy(o + f.t, row, SK_KEY);
    for (int i = 0; i < 256; i++) put(f.c, 2 * i, z0[i] > 0 ? 1 : z0[i] < 0 ? 2 : 0, 0, 2);
    return true;
  }

  static Digest hash(u64 tag, std::initializer_list<const u8*> in) {
    u64 x[25] = {}, *at = x;
    for (const u8* w : in) memcpy(at, w, 32), at += 4;
    x[TAG_LANE] = tag, keccak_f(x);
    return {x[0], x[1], x[2], x[3]};
  }
  // link: the link's item, then its proof. False if a row is refused.
  bool record(const u8* link, long proof_bytes, const u8* rows, u8* out) const {
    const u8* message = many ? rows + 32 : link;
    Vec<u64> w(ROWS * f.words);
    auto put = [&](const void* from, long bytes) { memcpy(out, from, bytes), out += bytes; };
    for (int n = 0; n < ROWS; n++)
      if (!words(rows + (many ? 64 : 0) + n * wire_row(), message, n, &w[n * f.words])) return false;
    if (many) put(hash(ITEM_TAG, {link, message, (u8*)hash(COVER_TAG, {rows}).data()}).data(), ITEM);
    put(link, ITEM);
    for (int n = 0; n < ROWS; n++) put(&w[n * f.words + f.t], key_bytes());
    put(link + ITEM, proof_bytes);
    if (many) put(rows, 64);
    for (int n = 0; n < ROWS; n++) {
      put(&w[n * f.words], 8 * f.t), put(&w[n * f.words + f.free], 8 * (f.end - f.free));
      if (many) continue;
      u64 x[25] = {};
      F ball[ONE.ball_hints()];
      memcpy(x, rows + n * wire_row() + SK_KEY, 64), x[8] = 0x1f, x[RATE - 1] = 0x80ull << 56, keccak_f(x);
      if (solve_ball(x, ball) != END) return false;
      put(ball, sizeof ball);
    }
    return true;
  }

  // Two rows under throwaway keys, on this item
  void sample_rows(u64 seed, const u8* item, u8* rows) const {
    if (many) memset(rows, 0, 64), memcpy(rows, &seed, 8), memcpy(rows + 32, item, 32), rows[32] ^= 1;
    for (int n = 0; n < ROWS; n++) {
      u8 key[32] = {u8(n)}, build[32] = {}, ex[SK_EXPORT], rq[164] = {}, reply[SKM_REPLY], *row = rows + (many ? 64 : 0) + n * wire_row();
      memcpy(key + 8, &seed, 8);
      if (many) {
        skm_export(many_params, key, ex), rq[0] = 4, rq[97] = n, memcpy(rq + 130, rows + 32, 32);
        while (!skm_try(many_params, ex, rq + 1, rq + 65, n, row, rq + 98, 0, 0, 0, 0, 0)) rq[1]++;
        if (skm_reply(many_params, key, build, key, rq, reply) != SKM_REPLY) throw std::runtime_error("no reply");
        memcpy(row + SKM_KEY, reply, SKM_SIG);
      } else {
        sk_export(one_params, key, ex), rq[0] = 1, rq[99] = n, memcpy(rq + 132, item, 32);
        if (!sk_draw(one_params, ex, rq, 164, row, 0, 0, 0, 0, 0) || sk_reply(one_params, key, build, rq, 164, reply) != SK_SIG) throw std::runtime_error("no reply");
        memcpy(row + SK_KEY, reply, SK_SIG);
      }
    }
  }
};
}  // namespace slot
