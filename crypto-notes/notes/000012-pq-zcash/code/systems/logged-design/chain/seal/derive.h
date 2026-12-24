// derive.h: the challenges of a group proof and of an approval proof, from their stubs (LogForm.lean, RoundPoints.lean, Coin.lean).
#pragma once
#include "tables.h"
namespace seal {
/// The last call of oracle a on a long input; its answer is read block by block.
struct Answer {
  u64 w[16];
  Answer(int a, const char* role, const u8* d, size_t n) {
    size_t k = n ? (n - 1) / 80 : 0, r = n - 80 * k; char c[48]; snprintf(c, 48, "pq logged G %-28s", role);
    memset(w, 0, 128); memcpy(w + 1, c, 40); memcpy(w + 6, d, r); d += r;
    u64 tag = a | 256 | r << 16, y[8];
    for (size_t i = 0; i < k; i++, d += 80, tag = a) { w[0] = tag | i << 32; blake2b(w, y); memcpy(w + 1, y, 40); memcpy(w + 6, d, 80); }
    w[0] = tag | 512;
  }
  /// n bytes from block j on
  void out(u8* o, size_t n, u32 j) const {
    if (n <= 64) { u64 m[16], y[8]; memcpy(m, w, 128); m[0] |= u64(j) << 32; blake2b(m, y); memcpy(o, y, n); return; }
    Lanes m[16], y[8]; for (int i = 0; i < 16; i++) m[i] = Lanes{} + w[i];
    for (size_t at = 0; at < n; at += 512, j += 8) {
      m[0] = w[0] | (Lanes{0, 1, 2, 3, 4, 5, 6, 7} + j) << 32; blake2b(m, y);
      u64 t[64]; for (int u = 0; u < 8; u++) for (int i = 0; i < 8; i++) t[8 * u + i] = y[i][u];
      memcpy(o + at, t, std::min<size_t>(512, n - at));
    }
  }
};
inline u32 le32(const u8* p) { u32 x; memcpy(&x, p, 4); return x; }
inline u32 le16(const u8* p) { return p[0] | p[1] << 8; }

/// The 784 bytes that state one group.
struct Head {
  u8 b[784];
  u32 K() const { return le32(b + 4); }
  u32 e() const { return le32(b + 8); }
  u32 p() const { return le32(b + 12); }
  u32 n() const { return le32(b + 20) & 4095; }
  u32 g() const { return le32(b + 20) >> 12; }
  u32 groups() const { return (n() + 1) / 2; }
  u32 R() const { return b[720]; }
  enum { L = 16, FEE = 24, VP = 32, VN = 40, PID = 48, M = 80, A = 112, ID = 144, AL = 208, AP = 240, TY = 272, NX = 304, NR = 336, NF = 368, CM = 496, RT = 624 };
  /// Widths and ranges (Stmt.Fits).
  bool fits() const {
    u64 v[3]; memcpy(v, b + FEE, 24); bool ok = le32(b) == 2 && K() < 1023 && e() <= K() && p() < 2 && le32(b + L) < 1 << 25 && n() >= 2 && 2 * g() < n() &&
      !((v[0] | v[1] | v[2]) >> 51) && R() <= 16 && !b[PID + 31] && !le16(b + CM + 62) && !le16(b + CM + 126);
    for (int i = 721; i < 784; i++) ok &= !b[i];
    // what the form rules also ask, and the group proof's own Derive tests again
    ok &= R() >= std::min(groups(), 2u) && R() <= groups() && (g() ? !(v[0] | v[1] | v[2]) : v[0] > 0) && !(v[1] && v[2]);
    for (int i = NF + 64; i < CM && !p(); i++) ok &= !b[i];
    return ok;
  }
  /// The 33 public words of the rows.
  void pubs(F* w) const {
    u8 s[528] = {}; memcpy(s, b + PID, 32); memcpy(s + 33, b + PID, 31); memcpy(s + 64, b + AL, 32); memcpy(s + 96, b + ID, 64); memcpy(s + 160, b + CM, 192);
    u64 v[3]; memcpy(v, b + FEE, 24); bool first = !g();
    F t[11] = {u64(e()), u64(e() + 1), v[0], u64(le32(b + L)), v[1], v[2], u64(n() + 4096 * g()), u64(n() + 4096 * ((g() + groups() - 1) % groups())),
      first ? F(~0ULL, ~0ULL) : F(), u64((first ? 65535 : 0) + (R() <= g() ? 65536 : 0)), u64(first ? 0xffffffff : 0)};
    memcpy(s + 352, t, 176);
    for (int i = 0; i < 33; i++) w[i] = phi(F::load(s + 16 * i));
  }
};
/// The order of strata after the swaps that X draws.
inline void swaps(u8* a, int i, u32 x) { std::swap(a[i], a[i + (u64(x) * (64 - i) >> 32)]); }

/// The element with coordinates x is none of wt(0), .., wt(n - 1). For n < 2^16 these lie in the subfield of the first 16 coordinates.
inline bool offAxis(F x, u32 n) { if (x.hi() || x.lo() >> 16) return true; F v = phi(x); for (u32 j = 0; j < n; j++) if (wt(j) == v) return false; return true; }

/// The coins of the octet of group h, as bytes; empty if they are refused.
inline Bytes groupCoins(const Tables& T, const Head& h, const u8* stub) {
  Bytes co(T.nco()); u8 in[128 + 64 * 7] = {}, y[512], *o = co.data(); memcpy(in, h.b + Head::TY, 96);
  auto first = [&](int k, auto test) { for (int i = k; i < k + 4; i++) if (test(F::load(y + 16 * i))) { memcpy(o, y + 16 * i, 16); o += 16; return true; } return false; };
  for (u32 i = 0; i < 7; i++) {
    u32 t = h.g() / 8 | (i + 1) << 24; memcpy(in + 128 + 64 * i, stub + 60 * i, 60); memcpy(in + 188 + 64 * i, &t, 4);
    Answer a(4, "q", in, 192 + 64 * i); a.out(y, 64, 0);
    if (le32(y) & ((1u << (i == 6 ? 20 : 18)) - 1)) return {};
    memcpy(in + 96, y + 32, 32);
    if (i < 2) { size_t n = i ? 16 * T.nv() : 20480; a.out(o, n, 1); o += n; }
    else if (i < 5) {
      u32 n = i == 2 ? 64 : i == 3 ? 32 : T.m3(); a.out(y, 64, 1);
      if (!first(0, [&](F x) { return offAxis(x, n); })) return {};
    } else if (i == 5) {
      a.out(y, 128 + 2 * T.nO, 1); memcpy(o, y, 16); o += 16;
      if (!first(1, [](F x) { return x.hi() != 0; })) return {};
      memcpy(o, y + 128, 2 * T.nO); o += 2 * T.nO; a.out(o, 10240, 8); o += 10240;
    } else {
      a.out(y, 256, 1); u8 s[64]; bool shut[64] = {}; for (int j = 0; j < 64; j++) s[j] = j;
      for (int k = 0; k < 24; k++) swaps(s, k, le32(y + 4 * (40 + k))), shut[s[k]] = true;
      for (u32 j = 0, q = 0; j < 64; j++) if (!shut[j]) { u32 x = 1024 * j + (le32(y + 4 * q) >> 22); memcpy(o, &x, 4); o += 4; q++; }
    }
  }
  return co;
}
/// The 1,454 bytes of coins of the approval of group g under txid m.
inline Bytes approvalCoins(const u8* type, const u8* m, u32 g, const u8* stub) {
  Bytes co(1454); u8 in[128 + 192] = {}, y[64], *o = co.data(); memcpy(in, type, 32); memcpy(in + 32, m, 32); memcpy(in + 100, &g, 4);
  static const int len[3] = {416, 816, 222};
  for (u32 i = 0; i < 3; i++) {
    in[96] = i + 1; memcpy(in + 128 + 64 * i, stub + 60 * i, 60);
    Answer a(4, "q a", in, 188 + 64 * i); a.out(y, 64, 0); memcpy(in + 64, y + 32, 32); a.out(o, len[i], 1); o += len[i];
  }
  return co;
}
}
