// code.h: a table of polynomials over B, its values on the points om(0), .., om(n - 1), their Merkle tree and its openings.
#pragma once
#include <memory>
#include "transform.h"
namespace block {
/// Eight rows of eight words become eight columns.
inline void transpose8(Lanes* a) {
  __m512i b[8], c[8], *v = (__m512i*)a;
  for (int i = 0; i < 8; i += 2) b[i] = _mm512_unpacklo_epi64(v[i], v[i + 1]), b[i + 1] = _mm512_unpackhi_epi64(v[i], v[i + 1]);
  for (int h = 0; h < 8; h += 4) for (int i = 0; i < 2; i++) c[h + i] = _mm512_shuffle_i64x2(b[h + i], b[h + i + 2], 0x88), c[h + i + 2] = _mm512_shuffle_i64x2(b[h + i], b[h + i + 2], 0xdd);
  for (int i = 0; i < 4; i++) v[i] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0x88), v[i + 4] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0xdd);
}
inline void putDigests(Lanes* h, Digest* out) {   // h[0..3] hold eight digests by word
  Lanes t[8] = {h[0], h[1], h[2], h[3]}; transpose8(t);
  for (int i = 0; i < 8; i++) _mm256_storeu_si256((__m256i*)out[i].data(), _mm512_castsi512_si256((__m512i)t[i]));
}
/// Chain::column for the columns q[0..7], of nb bytes at c + i stride. Bytes past nb are not read. It fetches 8 stride bytes at ahead on the way.
inline void columnDigests(const Digest& sid, int level, Lanes q, const u8* c, size_t stride, size_t nb, Digest* out, const u8* ahead = nullptr) {
  int n = (nb + 87) / 88; Lanes d[11 * 12 + 8], m[16], h[4];
  if (n > 12) throw std::runtime_error("column too long");
  for (size_t o = 0; o < size_t(88 * n); o += 64) {
    __mmask64 k = o + 64 <= nb ? ~0ULL : o >= nb ? 0 : (1ULL << (nb - o)) - 1;
    for (int i = 0; i < 8; i++) d[o / 8 + i] = (Lanes)_mm512_maskz_loadu_epi8(k, c + i * stride + o);
    transpose8(d + o / 8);
  }
  for (int i = 0; i < 4; i++) { u64 w; memcpy(&w, sid.data() + 8 * i, 8); h[i] = Lanes{} + w; }
  for (int i = 0; i < n; i++) {
    m[0] = q << 8 | tagWord(4 + 16 * level, n - 1 - i, i == 0, 0, 0);
    for (int j = 0; j < 4; j++) m[1 + j] = h[j];
    for (int j = 0; j < 11; j++) m[5 + j] = d[11 * i + j];
    if (ahead) for (size_t o = 8 * stride * i / n & ~63; o < 8 * stride * (i + 1) / n; o += 64) __builtin_prefetch(ahead + o, 0, 2);
    blake2b<Lanes, 4>(m, h);
  }
  putDigests(h, out);
}
/// Chain::node for the nodes x[0..7] at this height, with children in[2 i] and in[2 i + 1].
inline void nodeDigests(const Digest& sid, int level, int height, Lanes x, const Digest* in, Digest* out) {
  Lanes m[16], h[4];
  for (int i = 0; i < 8; i++) m[5 + i] = (Lanes)_mm512_loadu_si512(in + 2 * i);
  transpose8(m + 5);
  m[0] = x << 8 | tagWord(5 + 16 * level, height, 0, 0, 0);
  for (int i = 0; i < 4; i++) { u64 w; memcpy(&w, sid.data() + 8 * i, 8); m[1 + i] = Lanes{} + w; }
  m[13] = m[14] = m[15] = Lanes{};
  blake2b<Lanes, 4>(m, h); putDigests(h, out);
}
const Lanes STEP = {0, 1, 2, 3, 4, 5, 6, 7};
/// The nodes x0 .. x0 + count - 1 at a height of the given width; those past the width are zero. in and out have room for a multiple of 8 nodes.
inline void nodeRow(const Digest& sid, int level, int height, u64 x0, size_t count, u64 width, const Digest* in, Digest* out) {
  for (size_t i = 0; i < count; i += 8) nodeDigests(sid, level, height, STEP + (x0 + i), in + 2 * i, out + i);
  for (size_t i = width > x0 ? width - x0 : 0; i < (count + 7) / 8 * 8; i++) out[i] = Digest{};
}

/// Reader::columns, with eight hash calls at a time.
inline std::vector<const u8*> readColumns(Reader& r, size_t tree, int level, size_t nb, u32 n, const std::vector<u32>& qs) {
  std::vector<u32> x = qs; std::sort(x.begin(), x.end()); x.erase(std::unique(x.begin(), x.end()), x.end());
  size_t m = x.size(); const u8* c = r.raw(nb * m); std::vector<const u8*> out; std::vector<Digest> h(m + 8), in(2 * m + 16);
  for (u32 q : qs) out.push_back(c + nb * (std::lower_bound(x.begin(), x.end(), q) - x.begin()));
  auto lanes = [&](size_t i) { Lanes v; for (size_t j = 0; j < 8; j++) v[j] = x[std::min(i + j, m - 1)]; return v; };
  for (size_t i = 0; i < m; i += 8) {
    if (i + 8 <= m) { columnDigests(r.sid, level, lanes(i), c + nb * i, nb, nb, &h[i]); continue; }
    Bytes tail(8 * nb); memcpy(tail.data(), c + nb * i, nb * (m - i)); columnDigests(r.sid, level, lanes(i), tail.data(), nb, nb, &h[i]);
  }
  for (u32 ht = 1, width = n; int(ht) <= lg(n); ht++, width = (width + 1) / 2) {
    size_t k = 0;
    for (size_t i = 0; i < m; i++, k++) {
      u32 p = x[i]; in[2 * k + (p & 1)] = h[i]; Digest& other = in[2 * k + (~p & 1)];
      if (p % 2 == 0 && i + 1 < m && x[i + 1] == p + 1) other = h[++i];
      else if ((p ^ 1) < width) memcpy(other.data(), r.raw(32), 32); else other = Digest{};
      x[k] = p / 2;
    }
    m = k;
    for (size_t i = 0; i < m; i += 8) nodeDigests(r.sid, level, ht, lanes(i), &in[2 * i], &h[i]);
  }
  need(h[0] == r.rootAt(tree));
  return out;
}

/// The group width for a number of lanes: 32 if that pads less.
inline int groupWidth(size_t lanes) { return ((lanes + 31) / 32) & 1 ? 32 : 64; }

/// The bytes of columns and siblings of each opening so far, for reports.
inline std::vector<size_t> openedBytes;

class Code {
 public:
  const int level, W; const size_t lanes, size, k, n;   // size: bytes of a stored coefficient; k: coefficients in use
  Code(int level, const u8* coef, size_t lanes, size_t k, size_t n)
      : level(level), W(groupWidth(lanes)), lanes(lanes), size((lanes + W - 1) / W * W * 4), k(k), n(n), coef(coef) {}
  size_t wireBytes() const { return 4 * lanes; }
  /// A column as it is hashed and sent: a last group of e lanes goes as four planes of e bytes.
  void pack(u8* o, const u8* c) const {
    size_t full = lanes / W * W * 4, e = lanes % W; memcpy(o, c, full);
    for (int t = 0; e && t < 4; t++) memcpy(o + full + t * e, c + full + t * W, e);
  }
  /// Element number i of a packed column of this many lanes, as a word in the basis TF.
  static u32 element(const u8* c, size_t lanes, size_t i) {
    size_t W = groupWidth(lanes), g = i / W, e = std::min(W, lanes - g * W); c += 4 * W * g + i % W;
    return c[0] | c[e] << 8 | c[2 * e] << 16 | u32(c[3 * e]) << 24;
  }

  Digest commit(const Chain& ch) {
    CHEAT(cheat::OtherTable other(level, coef)); sid = ch.sid; int top = lg(n); low = std::min(top, 4); tree.assign(top + 1, {});
    tree[low].resize(width(low) + 1024);
    encode([&](u64 x, int s, const u8* a) { subtree(x, s, a, &tree[low][x >> low], nullptr); });
    for (int h = low + 1; h <= top; h++) {
      tree[h].resize(width(h) + 16); size_t w = width(h);
      parallel((w + 4095) / 4096, [&](size_t i) { nodeRow(sid, level, h, 4096 * i, std::min<size_t>(4096, w - 4096 * i), w, &tree[h - 1][8192 * i], &tree[h][4096 * i]); });
    }
    return tree[top][0];
  }
  /// Writes the columns at these points and their siblings, as Reader::columns reads them. It gives the packed columns in the order of the points.
  std::vector<Bytes> open(Writer& wr, const std::vector<u32>& points) const {
    CHEAT(cheat::OtherTable other(level, coef));
    std::vector<u32> x = points, y; std::sort(x.begin(), x.end()); x.erase(std::unique(x.begin(), x.end()), x.end());
    for (u32 q : x) if (y.empty() || y.back() != q >> low) y.push_back(q >> low);
    Buffer v = cosets(y, low); std::vector<std::vector<Digest>> sub(y.size()); std::vector<Bytes> cols, r;
    for (size_t i = 0; i < y.size(); i++) { sub[i].resize(64); Digest d[8]; subtree(u64(y[i]) << low, low, v.p + (size * i << low), d, sub[i].data()); }
    auto at = [&](u32 c) { return std::lower_bound(y.begin(), y.end(), c) - y.begin(); };
    for (u32 q : x) { Bytes c(wireBytes()); pack(c.data(), v.p + size * ((at(q >> low) << low) + (q & ((1 << low) - 1)))); wr.raw(c.data(), c.size()); cols.push_back(c); }
    openedBytes.push_back(x.size() * wireBytes());
    for (u32 q : points) r.push_back(cols[std::lower_bound(x.begin(), x.end(), q) - x.begin()]);
    for (int h = 0; h < lg(n); h++) {
      size_t m = 0;
      for (size_t i = 0; i < x.size(); i++, m++) {
        u32 p = x[i], s = p ^ 1;
        if (p % 2 == 0 && i + 1 < x.size() && x[i + 1] == s) i++;
        else if (s < width(h)) openedBytes.back() += 32, wr.raw(h >= low ? tree[h][s].data() : sub[at(s >> (low - h))][16 * h + (s & ((1 << (low - h)) - 1))].data(), 32);
        x[m] = p / 2;
      }
      x.resize(m);
    }
    return r;
  }
  /// Calls f(x, s, a) with the stored columns x .. x + 2^s - 1 at a, for blocks that cover the domain; s >= 4 if n > 8.
  template <class Fn> void encode(Fn f) const { if (W == 64) encodeW<64>(f); else encodeW<32>(f); }
  /// The stored columns of the cosets y (sorted, distinct) of size 2^h, in order. They need not lie in the domain.
  Buffer cosets(const std::vector<u32>& y, int h) const { return W == 64 ? cosetsW<64>(y, h) : cosetsW<32>(y, h); }

 private:
  const u8* coef; Digest sid; int low = 0; std::vector<std::vector<Digest>> tree;   // from height low on
  size_t width(int h) const { return ((n - 1) >> h) + 1; }
  int fit(size_t bytes) const { int s = 0; while (size << (s + 1) <= bytes) s++; return s; }

  /// Hashes 2^s columns up to height low. keep, if given, takes the digests of height h at 16 h.
  void subtree(u64 x, int s, const u8* a, Digest* out, Digest* keep) const {
    thread_local std::vector<Digest> d[2]; thread_local Bytes packed;
    size_t cnt = std::max<size_t>(8, size_t(1) << s), nb = wireBytes();
    d[0].resize(cnt + 16); d[1].resize(cnt + 16); packed.resize(8 * nb);
    for (size_t i = 0; i < cnt && x + i < n; i += 8) {
      if (nb == size && s >= 3) columnDigests(sid, level, STEP + (x + i), a + i * size, size, nb, &d[0][i], keep ? nullptr : a + (cnt + i) * size);   // the next block follows
      else { for (size_t j = 0; j < 8 && i + j < size_t(1) << s; j++) pack(&packed[j * nb], a + (i + j) * size); columnDigests(sid, level, STEP + (x + i), packed.data(), nb, nb, &d[0][i]); }
    }
    for (size_t i = n > x ? n - x : 0; i < cnt + 16; i++) d[0][i] = Digest{};
    for (int h = 0; h < low; h++) {
      if (keep) memcpy(keep + 16 * h, d[h & 1].data(), 32 << (s - h));
      nodeRow(sid, level, h + 1, x >> (h + 1), size_t(1) << (s - h - 1), width(h + 1), d[h & 1].data(), d[~h & 1].data());
    }
    memcpy(out, d[low & 1].data(), 32 << (s - low));
  }
  /// o = the entries i .. i + c - 1 of the table reduced to the coset of size 2^C at x0
  template <int w> void reduced(u8* o, size_t i, size_t c, int C, u64 x0) const {
    size_t up = i + (size_t(1) << C), both = up >= k ? 0 : std::min(c, k - up), one = i >= k ? 0 : std::min(c, k - i);
    if (both) Transform<w>::axpy(o, coef + i * size, coef + up * size, x0 >> C, both * size);
    memcpy(o + both * size, coef + (i + both) * size, (one - both) * size); memset(o + one * size, 0, (c - one) * size);
  }
  template <int w, class Fn> void encodeW(Fn f) const {
    using T = Transform<w>;
    int C = std::max(std::min(4, lg(n)), 4 * k > size_t(3) << lg(k) ? lg(k) : lg(k) - 1), S = std::min(C, fit(1 << 20));
    if (S == C) {
      parallel(((n - 1) >> C) + 1, [&](size_t j) { thread_local Buffer b; if (b.n < size << C) b = Buffer(size << C);
        reduced<w>(b.p, 0, size_t(1) << C, C, j << C); T::run(b.p, size, C, j << C, n); f(j << C, C, b.p); });
      return;
    }
    Buffer buf(size << C);
    for (u64 x0 = 0; x0 < n; x0 += u64(1) << C) {
      for (int b = C; b > S;) {   // a pass does the layers below b, down to s, on strided entries
        int passes = (b - S + S - 1) / S, t = (b - S + passes - 1) / passes, s = b - t, c = std::min(s, S - t);
        size_t jobs = size_t(1) << (C - t - c), e = size << c, run = std::min<size_t>(jobs, 64);
        parallel(jobs / run, [&](size_t part) {
          thread_local Buffer tmp; if (tmp.n < size << (S + 1)) tmp = Buffer(size << (S + 1));
          auto first = [&](size_t job) { return ((job >> (s - c)) << b) + ((job & ((size_t(1) << (s - c)) - 1)) << c); };
          // the entries that lie whole in the source are copied during the job before
          auto whole = [&](size_t i) { return e % 256 ? 0 : b < C ? size_t(1) << t : i + (size_t(1) << c) > k ? 0 : std::min(size_t(1) << t, ((k - i - (size_t(1) << c)) >> s) + 1); };
          auto start = [&](size_t job) { size_t i = first(job); gather = {(b == C ? coef : buf.p) + i * size, tmp.p + (job & 1) * (size << S), e, size << s, whole(i), 0}; };
          start(part * run);
          for (size_t job = part * run; job < (part + 1) * run; job++) {
            size_t i = first(job), base = i >> b << b; u8* a = tmp.p + (job & 1) * (size << S); gather.finish();
            if (x0 + base >= n) return;
            for (size_t u = 0; u < size_t(1) << t; u++) {
              size_t p = i + (u << s);
              if (b < C) { if (u >= whole(i)) memcpy(a + u * e, buf.p + p * size, e); }
              else if (u >= whole(i) || p + (size_t(1) << C) < k) reduced<w>(a + u * e, p, size_t(1) << c, C, x0);
            }
            if (job + 1 < (part + 1) * run) start(job + 1);
            u64 X = (x0 + base) >> s, end = ((n - 1) >> s) + 1;
            T::run(a, e, t, X, end);
            for (size_t u = 0; u < size_t(1) << t && X + u < end; u++)
              for (size_t o = 0; o < e; o += 64) _mm512_stream_si512((__m512i*)(buf.p + (i + (u << s)) * size + o), _mm512_load_si512(a + u * e + o));
          }
        });
        _mm_sfence(); b = s;
      }
      parallel(size_t(1) << (C - S), [&](size_t j) { u64 x = x0 + (j << S); if (x < n) { u8* a = buf.p + (size * j << S); T::run(a, size, S, x, n); f(x, S, a); } });
    }
  }
  /// a holds len <= 2^b entries of e bytes. It reduces them to the cosets y[i0..i1) of size 2^h, which share y >> (b - h), and calls leaf(i, entries, len).
  template <int w, class Fn> static void prune(const u8* a, size_t len, size_t e, int b, int h, const u32* y, size_t i0, size_t i1, u8* scratch, Fn& leaf) {
    if (b == h) { leaf(i0, a, len); return; }
    size_t half = size_t(1) << (b - 1);
    if (len <= half) {   // no upper half: all cosets below see the same entries
      for (size_t i = i0, j; i < i1; i = j) { for (j = i; j < i1 && y[j] >> (b - 1 - h) == y[i] >> (b - 1 - h);) j++; prune<w>(a, len, e, b - 1, h, y, i, j, scratch, leaf); }
      return;
    }
    size_t both = (len - half) * e, mid = i0; while (mid < i1 && !(y[mid] >> (b - 1 - h) & 1)) mid++;
    Transform<w>::axpy(scratch, a, a + half * e, y[i0] >> (b - 1 - h), both); memcpy(scratch + both, a + both, half * e - both);
    if (mid > i0) prune<w>(scratch, half, e, b - 1, h, y, i0, mid, scratch + half * e, leaf);
    if (mid == i1) return;
    if (mid > i0) for (size_t o = 0; o < both; o += 32) *(__m256i*)(scratch + o) ^= *(const __m256i*)(a + half * e + o);
    prune<w>(scratch, half, e, b - 1, h, y, mid, i1, scratch + half * e, leaf);
  }
  template <int w> Buffer cosetsW(const std::vector<u32>& y, int h) const {
    Buffer out(size * y.size() << h); if (y.empty()) return out;
    int top = std::max({lg(k), h + lg(u64(y.back()) + 1), h}), c = std::max(h, lg(k) - fit(1 << 19));
    std::vector<u32> z; for (u32 q : y) if (z.empty() || z.back() != q >> (c - h)) z.push_back(q >> (c - h));
    Buffer res(size * z.size() << c);   // the table reduced to the cosets z of size 2^c
    int m = std::min(c, std::max(0, fit(1 << 19) - std::max(0, lg(k) - c)));
    parallel(size_t(1) << (c - m), [&](size_t job) {
      size_t e = size << m, len = ((k - 1) >> c) + 1; thread_local Buffer t; size_t need = e * (len + (size_t(2) << lg(len))); if (t.n < need) t = Buffer(need);
      for (size_t u = 0; u < len; u++) reduced<w>(t.p + u * e, (u << c) + (job << m), size_t(1) << m, 40, 0);
      auto leaf = [&](size_t i, const u8* a, size_t) { memcpy(res.p + size * ((i << c) + (job << m)), a, e); };
      prune<w>(t.p, len, e, top - c, 0, z.data(), 0, z.size(), t.p + len * e, leaf);
    });
    parallel(z.size(), [&](size_t j) {
      thread_local Buffer t; if (t.n < size << c) t = Buffer(size << c);
      size_t i0 = std::lower_bound(y.begin(), y.end(), z[j] << (c - h)) - y.begin(), i1 = i0; while (i1 < y.size() && y[i1] >> (c - h) == z[j]) i1++;
      auto leaf = [&](size_t i, const u8* a, size_t) { u8* o = out.p + (size * i << h); memcpy(o, a, size << h); Transform<w>::run(o, size, h, u64(y[i]) << h); };
      prune<w>(res.p + (size * j << c), size_t(1) << c, size, c, h, y.data(), i0, i1, t.p, leaf);
    });
    return out;
  }
};
}
