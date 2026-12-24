// Test rows, from the signer in shared/shifted-keys.
#pragma once
#include "layout.h"
namespace sig {
#ifdef MANY
namespace table {
#pragma push_macro("F0")
#undef F0
#include "../../rerandomisable-lattice-signatures/table_full.h"
#pragma pop_macro("F0")
#undef Q
#undef DEL
#undef GAM
}
struct Rows {
  Matrix A;
  std::vector<u64> words;
  Rows(int n) : words(FILE_ROW * n) {
    u8 chain[32];
    memset(chain, 0x11, 32);
    auto *par = skm_params(1, chain);
    skm_matrix(par, 0, A.a[0]), memcpy(A.cs, table::CS, 2048);
    for (int i = 0; i < n; i++) {
      u8 seed[32] = {(u8)i, 1}, ex[SKM_EXPORT], rq[SKM_REQUEST] = {4}, row[SKM_ROW], reply[SKM_REPLY];
      int32_t t[1536], x[4096], w[1536], z[256], forms[512];
      skm_export(par, seed, ex), rq[97] = i & 1, rq[130] = i / 2;
      while (!skm_try(par, ex, rq + 1, rq + 65, i & 1, row, rq + 98, 0, 0, t, 0, 0)) rq[1]++;
      if (skm_reply(par, seed, seed, seed, rq, reply) != SKM_REPLY) abort();
      memcpy(row + SKM_KEY, reply, SKM_SIG);
      if (!skm_verify(par, row, rq + 130, i & 1, z, x, x + 2560, w, forms)) abort();
      encode_row(x, w, t, z, forms, &words[FILE_ROW * i]);
    }
  }
};
#else
struct Rows {
  const sk_params_t *par;
  Matrix A;
  std::vector<u64> words; // 1656 a row
  static const sk_params_t *params() { u8 chain[32]; memset(chain, 0x11, 32); return sk_params(1, 1, chain); }
  static Matrix matrix(const sk_params_t *p) { Matrix A; static int32_t a[56 * 256]; sk_matrix(p, 0, a); for (int k = 0; k < 8; k++) for (int j = 0; j < 7; j++) memcpy(A.a[8 * j + k], a + 256 * (7 * k + j), 1024); return A; }
  Rows(int n) : par(params()), A(matrix(par)), words(1656 * n) {
    for (int i = 0; i < n; i++) {
      u8 seed[32] = {(u8)i, 1}, ex[SK_EXPORT], rq[164] = {1}, key[SK_KEY], sig[4704], mu[64];
      int32_t t[2048], z[1792], u[2048], w[2048], c[256];
      sk_export(par, seed, ex);
      rq[33] = i, rq[99] = i & 1, rq[132] = i / 2;
      if (!sk_draw(par, ex, rq, 164, key, 0, 0, t, 0, 0) || sk_reply(par, seed, rq + 1, rq, 164, sig) != SK_SIG) abort();
      sk_mu(par, rq + 100, rq + 132, i & 1, 0, mu);
      if (!sk_verify(par, key, mu, sig, z, u, w, c)) abort();
      encode_row(z, u, w, t, c, &words[1656 * i]);
    }
  }
};
#endif
} // namespace sig
