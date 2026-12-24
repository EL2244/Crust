// The prover's work on linear claims: values at the pin points, and the weights of a batch of claims.
#include "tree.h"

static E8 *lanes(const E *w, size_t K) { E8 *r = aligned_alloc(64, 32 * K); for (size_t i = 0; i < K / 8; i++) r[i] = vload(w + 8 * i); return r; }
static void powers8(E z, E c, E8 *start, E8 *step) {   // c z^0, ..., c z^7 and z^8
  E p[8]; p[0] = c; for (int i = 1; i < 8; i++) p[i] = emul0(p[i - 1], z);
  *start = vload(p); *step = vbc(esqr(esqr(esqr(z))));
}
// y_j = sum_i w_i z_j^i: K products for each point, by Horner's rule on the eight residue classes of i.
static void values(const E8 *w, size_t K, const E *z, int s, E *y) {
  for (int j = 0; j < s; j += 2) {
    int two = j + 1 < s; E8 p0, p1, q0, q1, a0 = vbc(E0), a1 = a0; E o[8];
    powers8(z[j], E1, &p0, &q0); powers8(z[j + two], E1, &p1, &q1);
    if (two) for (size_t i = K / 8; i--;) a0 = vadd(vmul(a0, q0), w[i]), a1 = vadd(vmul(a1, q1), w[i]);
    else for (size_t i = K / 8; i--;) a0 = vadd(vmul(a0, q0), w[i]);
    vstore(o, vmul(a0, p0)); y[j] = E0; for (int i = 0; i < 8; i++) y[j] = eadd(y[j], o[i]);
    if (two) { vstore(o, vmul(a1, p1)); y[j + 1] = E0; for (int i = 0; i < 8; i++) y[j + 1] = eadd(y[j + 1], o[i]); }
  }
}
// g_i += sum_j c_j z_j^i: K products for each point.
static void point_weights(E8 *g, size_t K, const E *z, const E *c, int s) {
  for (int j = 0; j < s; j += 2) {
    int two = j + 1 < s; E8 p0, p1, q0, q1;
    powers8(z[j], c[j], &p0, &q0); powers8(z[j + two], c[j + two], &p1, &q1);
    if (two) for (size_t i = 0; i < K / 8; i++) g[i] = vadd(g[i], vadd(p0, p1)), p0 = vmul(p0, q0), p1 = vmul(p1, q1);
    else for (size_t i = 0; i < K / 8; i++) g[i] = vadd(g[i], p0), p0 = vmul(p0, q0);
  }
}
// g_{rm+j} += nu^j sum_i c_i B_r(xi_{I_i}): k products by a point for each opened row, and K more. Needs k >= 8.
static void row_weights(E8 *g, const Shape *p, const u32 *I, const E *c, E nu) {
  size_t k = 1u << p->lk, m = 1u << p->lm; E *v = aligned_alloc(64, 64 * k), *T = v + k, *np = malloc(32 * (m + 8)), a[8];
  memset(v, 0, 32 * k);
  for (int i = 0; i < p->t; i++) {
    T[0] = c[i]; for (int j = 0; j < 4; j++) T[1].w[j] = kmul(c[i].w[j], omega(I[i]));
    for (int b = 1; b < p->lk; b++) {
      V s = _mm512_set1_epi64(omega(I[i] >> b));
      for (size_t r = 0; r < 1u << b; r += 2) VS(T + r + (1u << b), vkmul(VL(T + r), s));
    }
    for (size_t r = 0; r < k; r += 2) VS(v + r, vx(VL(v + r), VL(T + r)));
  }
  np[0] = E1; for (size_t j = 1; j < m; j++) np[j] = emul0(np[j - 1], nu);
  for (size_t j = m; j < 8; j++) np[j] = np[j - m];
  E8 *nl = lanes(np, m < 8 ? 8 : m);
  for (size_t i = 0; i < k * m / 8; i++) {
    if (m >= 8) { g[i] = vadd(g[i], vmul(vbc(v[8 * i / m]), nl[i % (m / 8)])); continue; }
    for (int l = 0; l < 8; l++) a[l] = v[(8 * i + l) / m];
    g[i] = vadd(g[i], vmul(vload(a), nl[0]));
  }
  free(v); free(np); free(nl);
}
