// Tests of the arithmetic, hashes, coder and challenges against plain computations and known values.
#include <cstdio>
#include "transcript.h"
using namespace fold;

static Poly plain(const Poly &a, const Poly &b) {
  Poly r{};
  for (int i = 0; i < D; i++)
    for (int j = 0; j < D; j++) {
      u64 t = mul(from_int(a[i]), from_int(b[j]));
      int s = (i + j) % D;
      r[s] = i + j < D ? add(r[s], t) : sub(r[s], t);
    }
  return r;
}
static std::string hex(const uint8_t *p, int n) {
  std::string s;
  char b[3];
  for (int i = 0; i < n; i++) snprintf(b, 3, "%02x", p[i]), s += b;
  return s;
}

int main() {
  Bytes id = {1};
  Stream rng = key_stream(id, "test");
  int bad = 0;
  for (int t = 0; t < 1000; t++) {
    K a, b;
    for (int i = 0; i < 4; i++) a.c[i] = rng.residue(), b.c[i] = rng.residue();
    KV v = splat(montgomery(a)) * splat(b);
    K c = a * b;
    for (int i = 0; i < 4; i++) bad += lane(v.c[i], t % 8) % P != c.c[i];
    bad += !(a * inverse(a) == K(1));
  }
  printf("products and inverses in K: 1000 pairs, %d mismatches\n", bad);

  int rows = 5, cols = 19;
  Matrix m(rows, cols, key_stream(id, "matrix"));
  Stream again = key_stream(id, "matrix");
  Polys key(rows * cols), x(cols);
  for (Poly &a : key)
    for (i64 &c : a) c = again.residue();
  bad = 0;
  for (int t = 0; t < 20; t++) {
    for (Poly &a : x)
      for (i64 &c : a) c = t ? (i64)(rng.word() % (1 << 21)) - (1 << 20) : 1 << 20;
    Polys y = m.apply(Hat(x));
    for (int r = 0; r < rows; r++) {
      Poly s{};
      for (int c = 0; c < cols; c++) {
        Poly u = plain(key[r * cols + c], x[c]);
        for (int i = 0; i < D; i++) s[i] = add(s[i], u[i]);
      }
      bad += s != y[r];
    }
  }
  printf("matrix products: 20 vectors, %d mismatches\n", bad);

  uint8_t out[64];
  Sponge shake(136);
  shake.absorb("abc", 3), shake.pad(), shake.squeeze(out, 16);
  printf("SHAKE256(abc) %s\n", hex(out, 16) == "483366601360a8771c6863080cc4114d" ? "matches" : "DIFFERS");
  Sha512 sha;
  sha.update("abc", 3), sha.finish(out);
  printf("SHA-512(abc) %s\n", hex(out, 16) == "ddaf35a193617abacc417349ae204131" ? "matches" : "DIFFERS");
  uint8_t zero[32] = {0};
  Stream aes(zero);
  aes.fill(out, 16);
  printf("AES-256 of zero %s\n", hex(out, 16) == "dc95c078a2408989ad48a21492842087" ? "matches" : "DIFFERS");

  for (double sigma : {1.9, 9000., 50000.}) {
    GaussianCode code(sigma);
    std::vector<i64> v(20000), w(v.size());
    for (i64 &a : v) {
      double u = ((rng.word() >> 11) + 1) * 0x1p-53, s = (rng.word() >> 11) * 0x1p-53;
      a = std::llround(sigma * std::sqrt(-2 * std::log(u)) * std::cos(2 * M_PI * s));
    }
    BitWriter bw;
    code.write(bw, v.data(), v.size());
    Bytes b = bw.finish();
    BitReader br(b.data(), b.size());
    code.read(br, w.data(), w.size());
    printf("coder at width %.1f: %s, %.3f bits a value, entropy %.3f\n", sigma, br.ok && v == w ? "inverts" : "FAILS",
           8. * b.size() / v.size(), std::log2(sigma * std::sqrt(2 * M_PI * M_E)));
  }

  ChallengeShape shape;
  int pass = 0, total = 200000, wrong = 0;
  for (int t = 0; t < total; t++) {
    std::array<u64, 8> b;
    rng.fill(b.data(), 64);
    Poly c = candidate(b, shape);
    double top = 0;
    for (int j = 1; j < D; j += 2) {
      double re = 0, im = 0;
      for (int i = 0; i < D; i++) re += c[i] * std::cos(M_PI * i * j / D), im += c[i] * std::sin(M_PI * i * j / D);
      top = std::max(top, re * re + im * im);
    }
    bool ok = small_norm(c, shape.norm);
    pass += ok, wrong += ok != (top <= 289);
  }
  double all = (std::lgamma(65) - std::lgamma(33) - std::lgamma(15) - std::lgamma(19)) / M_LN2 + 46;
  printf("challenges: log2 candidates %.1f, passing %.1f; %d of %d differ from the floating-point test\n", all,
         all + std::log2((double)pass / total), wrong, total);

  for (DigestShape s : {DigestShape{8, 3, 136, 40}, DigestShape{11, 4, 104, 55}}) {
    Transcript t{s, 12, Bytes(300, 7)};
    Bytes pi(s.rank2 * 288, 9);
    uint8_t nonce[NONCE];
    int good = 0;
    for (int r = 1; r <= 4; r++) good += t.grind(r, pi, rng, nonce).worked(12);
    printf("grinding with %d-byte digests: %d of 4 rounds have 12 zero bits\n", s.bytes, good);
  }
}
