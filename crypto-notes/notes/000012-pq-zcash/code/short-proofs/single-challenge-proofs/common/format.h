// The one-digest format: a prehash of two SIS levels, the digest h, the challenge oracle G, and grinding.
#pragma once
#include <cpuid.h>
#include <link.h>
#include <cstdio>
#include "modq.h"
#include "payment.h"

// One SIS level over Z_Q[X]/(X^d + 1), with "rows" ring rows.
struct SisLevel {
  const Mod& m; Ntt ntt; int d, rows; size_t len, groups; Buf<V> key;
  SisLevel(const Mod& m_, int d_, int r, size_t n, Stream& g)
      : m(m_), ntt(m_, d_), d(d_), rows(r), len(n), groups((n + 8 * d_ - 1) / (8 * d_)), key(groups * r * d_) {
    for (size_t i = 0; i < key.n * 8; i++) ((u64*)key.p)[i] = g.below(m.q);
  }
  std::vector<u64> apply(const std::vector<int32_t>& x) const {  // the image, as values at the roots of X^d + 1
    Buf<V> t(d), lo(rows * d), hi(rows * d);
    for (size_t g = 0; g < groups; g++) {
      for (int k = 0; k < d; k++) {
        size_t i = (g * d + k) * 8; __mmask8 in = i + 8 <= len ? 0xff : i >= len ? 0 : (1 << (len - i)) - 1;
        t[k] = m.lift(_mm512_cvtepi32_epi64(_mm256_maskz_loadu_epi32(in, x.data() + i)));
      }
      ntt.fwd(t.p);
      const V* b = &key[g * rows * d];
      for (int i = 0; i < rows * d; i++) lo[i] = LO(lo[i], t[i & (d - 1)], b[i]), hi[i] = HI(hi[i], t[i & (d - 1)], b[i]);
    }
    std::vector<u64> y(rows * d);
    for (int i = 0; i < rows * d; i++) y[i] = u64(_mm512_reduce_add_epi64(m.reduce(lo[i], hi[i]))) % m.q;
    return y;
  }
};

static inline u128 norm2(const std::vector<int32_t>& x) { u128 s = 0; for (i64 v : x) s += v * v; return s; }

struct Format {
  static constexpr int N1 = 4096, D2 = 256, R2 = 2, DIGIT = 3;  // n_1 = 4096, n_2 = 512, digits of three bits
  int bits, g, gh, gs;  // digest bits; zero bits of the answer; zero bits of the digest; omitted bits
  u8 ctx[32]; int qbits, ndig; u128 bound1, bound2;
  SisLevel l1, l2;
  Format(const Mod& m, size_t len, u128 b1, int bits_, int g_, int gh_, int gs_, const u8* c, Stream& s)
      : bits(bits_), g(g_), gh(gh_), gs(gs_), qbits(64 - __builtin_clzll(m.q)), ndig((qbits + DIGIT - 1) / DIGIT),
        bound1(b1), bound2(u128(N1) * ndig * 11 / 2), l1(m, N1, 1, len, s), l2(m, D2, R2, size_t(N1) * ndig, s) {
    u64 sizes[] = {m.q, len, u64(bits), u64(g), u64(gh), u64(gs), N1, D2, R2, DIGIT};  // c names the scheme, its layout, keys and bounds
    Sponge(24).absorb("net-0", 5).absorb(c, 32).absorb(sizes, sizeof sizes).finish(0x1f).squeeze(ctx, 32);
  }
  int sent() const { return (bits - gh - gs + 7) / 8; }

  // The state of h before the nonce. x_1 is centered. x_2 holds digits d in [0, 7], and its norm is taken on 2d - 7, against 4 bound2.
  bool absorb(const std::vector<int32_t>& x1, const u8* salt, Sponge& h) const {
    if (x1.size() != l1.len || norm2(x1) > bound1) return false;
    std::vector<u64> y = l1.apply(x1); std::vector<int32_t> x2(l2.len); u128 n2 = 0;
    for (int k = 0; k < N1; k++) for (int t = 0; t < ndig; t++) { int d = y[k] >> (DIGIT * t) & 7; x2[t * N1 + k] = d; n2 += (2 * d - 7) * (2 * d - 7); }
    if (n2 > 4 * bound2) return false;
    y = l2.apply(x2);
    h.absorb(ctx, 32);
    for (u64 v : y) h.absorb(&v, (qbits + 7) / 8);
    h.absorb(salt, 32);
    for (u8 z = 0; h.pos;) h.absorb(&z, 1);
    return true;
  }
  struct Digest { u64 w[6]; };
  void trim(u64* w) const { for (int i = 0; i < 6; i++) { int b = bits - 64 * i; if (b < 64) w[i] &= b <= 0 ? 0 : (1ULL << b) - 1; } }
  Digest digest(Sponge h, u64 nonce) const { Digest d; h.absorb(&nonce, 8).finish(0x03).squeeze(d.w, 48); trim(d.w); return d; }
  Bytes publish(const Digest& d) const {  // what stays on chain
    Bytes o(sent()); int sh = gh + gs;
    for (int i = 0; i < sent(); i++) { int b = sh + 8 * i; o[i] = (d.w[b / 64] >> b % 64) | (b % 64 > 56 ? d.w[b / 64 + 1] << (64 - b % 64) : 0); }
    return o;
  }
  Sponge oracle_prefix(const Statement& st) const { Sponge s(24); s.absorb(ctx, 32).absorb(st.pub, sizeof st.pub); return s; }
  // The first completion of d's omitted bits, below "limit", whose answer is valid; -1 if there is none.
  int first_valid(const Sponge& pre, const Digest& d, int from, int limit) const {
    Sponge base = pre; Digest e = d; e.w[0] &= ~(((1ULL << gs) - 1) << gh);
    base.absorb(e.w, 44); ((u8*)base.s)[base.pos] ^= 0x1f; ((u8*)base.s)[135] ^= 0x80;
    for (int c = from & ~7; c < limit; c += 8) {
      U8x s[25]; for (int i = 0; i < 25; i++) s[i] = U8x{} + base.s[i];
      s[pre.pos / 8] ^= (U8x{0, 1, 2, 3, 4, 5, 6, 7} + u64(c)) << gh;
      keccak(s, 24);
      for (int i = 0; i < 8; i++) if (c + i >= from && c + i < limit && !(s[0][i] & ((1ULL << g) - 1))) return c + i;
    }
    return -1;
  }
  Sponge answer(const Sponge& pre, const Digest& d) const { Sponge s = pre; s.absorb(d.w, 44).finish(0x1f); s.next(); return s; }
  // A validator's side: from the bytes on chain to the full digest.
  bool complete(const Sponge& pre, const Bytes& pub, Digest& d) const {
    if (int(pub.size()) != sent()) return false;
    memset(d.w, 0, 48);
    for (int i = 0; i < sent(); i++) { int b = gh + gs + 8 * i; d.w[b / 64] |= u64(pub[i]) << b % 64; if (b % 64 > 56) d.w[b / 64 + 1] |= pub[i] >> (64 - b % 64); }
    Digest t = d; trim(t.w); if (memcmp(t.w, d.w, 48)) return false;
    int c = first_valid(pre, d, 0, 1 << gs);
    if (c < 0) return false;
    d.w[0] |= u64(c) << gh; return true;
  }
  // The least nonce from "start" on whose digest meets the format.
  u64 grind(const Sponge& h, const Sponge& pre, u64 start) const {
    for (u64 n = start & ~7ULL;; n += 8) {
      U8x s[25]; for (int i = 0; i < 25; i++) s[i] = U8x{} + h.s[i];
      s[0] ^= U8x{0, 1, 2, 3, 4, 5, 6, 7} + n; s[1] ^= 0x03; s[16] ^= 1ULL << 63;
      keccak(s, 12);
      for (int hit = _mm512_testn_epi64_mask((V)s[0], splat((1ULL << gh) - 1)); hit; hit &= hit - 1) {
        u64 c = n + __builtin_ctz(hit); if (c < start) continue;
        Digest d = digest(h, c); int own = d.w[0] >> gh & ((1 << gs) - 1);
        if (first_valid(pre, d, own, own + 1) == own && first_valid(pre, d, 0, own) < 0) return c;
      }
    }
  }
};

// Floating point is reproducible only for one program, one set of libraries and one kind of processor. This digest
// names them: the files of the program and of every library it has loaded, the processor's model and features,
// the rounding modes, and the setting that can override the C library's choice of routines.
using Machine = std::array<u8, 32>;
static Machine machine_digest() {
  Sponge s(24);
  dl_iterate_phdr([](dl_phdr_info* i, size_t, void* p) {
    bool self = !*i->dlpi_name; FILE* f = fopen(self ? "/proc/self/exe" : i->dlpi_name, "rb");
    if (!f) { if (self || *i->dlpi_name == '/') abort(); return 0; }  // the kernel's vDSO is no file
    Sponge h(24); static u8 buf[1 << 16]; u8 d[32];
    for (size_t n; (n = fread(buf, 1, sizeof buf, f));) h.absorb(buf, n);
    if (ferror(f)) abort();
    fclose(f); h.finish(0x1f).squeeze(d, 32); ((Sponge*)p)->absorb(d, 32); return 0;
  }, &s);
  u32 r[16] = {}, skip; uint16_t x87; asm("fnstcw %0" : "=m"(x87));
  __cpuid(0, r[0], r[1], r[2], r[3]); __cpuid(1, r[4], skip, r[5], r[6]); __cpuid_count(7, 0, r[7], r[8], r[9], r[10]);
  __cpuid(0x80000001, skip, skip, r[11], skip); r[12] = _mm_getcsr() & ~0x3fu; r[13] = x87;
  if (r[5] >> 27 & 1) asm("xgetbv" : "=a"(r[14]), "=d"(r[15]) : "c"(0));  // the register states that the system has enabled
  const char* t = getenv("GLIBC_TUNABLES"); u8 d[32]; Sponge h(24);
  h.absorb(t ? t : "", t ? strlen(t) : 0).finish(0x1f).squeeze(d, 32);
  Machine m; s.absorb(d, 32).absorb(r, sizeof r).finish(0x1f).squeeze(m.data(), 32); return m;
}
static Machine machine = machine_digest();
static bool use_machine = true;  // tests and timings turn this off, so that their outputs are the same everywhere

// The randomness rule: everything that shapes an attempt goes through one pseudorandom function.
static void attempt_key(u8* key, const u8* seed, const u8* fresh, const u8* ctx, const Statement& st, const Witness& w, const char* build, u64 attempt) {
  Sponge s(24);
  s.absorb(seed, 32).absorb(fresh, 64).absorb(ctx, 32).absorb(&st, sizeof st).absorb(w.m, sizeof w.m).absorb(w.dir, sizeof w.dir);
  if (use_machine) s.absorb(machine.data(), 32);
  s.absorb(build, 8).absorb(&attempt, 8).finish(0x1f).squeeze(key, 32);
}
