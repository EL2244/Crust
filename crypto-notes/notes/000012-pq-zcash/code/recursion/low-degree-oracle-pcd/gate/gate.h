// gate.h: gate step for f = nl quadratic layers of Keccak-p[1600,12] and the next linear step.
// K = F2[x]/(x^128+x^7+x^2+x+1), 16 bytes little endian (bit i = x^i). All arguments are in this basis.
// f: state = x (mb bytes) || dom || 0.. , byte 167 ^= 0x80, the 32 capacity bytes set to 0 (TurboSHAKE128 layout);
// rounds 12..12+nl-1 of 24, then theta,rho,pi.
//    nl = 11 is the function; nl < 11 is a test device. D = 2^nl. Output bit k = 64*lane+z, lanes 0..4*nq-1 (nq <= 5
//    quads of 256 bits).
// Packing: J = 2*nq values F_j = sum eps(k) f_k over lane = 4*(j/2)+l (l<4), z = 32*(j%2)+u (u<32); eps = e0^l0 e1^l1
// e2^u0 .. e6^u4
//    (bits of l, u; seven fixed constants gate_epsc); the 128 eps are an F2-basis of K, so packing is injective on
//    bits.
// Basis: v_0 = 1, v_i^2+v_i = v_(i-1), bit 0 of v_i clear; w_a = sum a_i v_i; V_k = {w_a: a < 2^k}; s_0 = t, s_(i+1) =
// s_i^2+s_i;
//    X_a(t) = prod s_i(t)^(a_i). Polynomials are coefficient vectors in X_a, so evaluation weights are the tensor
//    (1,s_i(rho)). Facts: p on V_k depends on the first 2^k coefficients only; sum of p over V_k = coefficient 2^k-1;
//    Lagrange weight of w_a in V_k: L_a(t) = prod_(i<k) (s_i(t)+w_(a>>i)+1).
// Round 1 (boolean rows, G groups of n1 <= 128 rows): gamma_g = curve of degree < n1 with gamma_g(w_r) = x_gr;  N(t) =
// prod_(r<n1) (t+w_r);
//    p1(t) = sum_g sum_j w[g][j] F_j(gamma_g(t)), degree <= D(n1-1);  q1 = p1 div N, degree <= D(n1-1)-n1.
//    Check: S1 = q1(rho) N(rho) + sum_g,j w[g][j] sum_r lag_r(rho) pack_j(y_gr) is the claimed value of sum_g,j w[g][j]
//    F_j(gamma_g(rho)).
// Round 2 (rows over K; G groups of R rows, 2^(k-1) < R <= 2^k; G = 1 is the last round): Gamma_g = curve of degree <
// R, Gamma_g(w_r) = Z_gr;
//    W_gj = polynomial of degree < 2^k with W(w_r) = w[g][r][j], 0 for r >= R;  p2(t) = sum_g sum_j W_gj(t)
//    F_j(Gamma_g(t)), degree <= D(R-1)+2^k-1. Check: coefficient 2^k-1 of p2 = S1 + sum over accumulator rows of w v.
//    End: Z' = Gamma(rho), v'_j = F_j(Z'), p2(rho) = sum_j W_j(rho) v'_j.
// Round errors for every f of degree <= D (one candidate word): weights 1/|K| per degree of w in the coin; deg p1/|K|;
// deg p2/|K|.
#ifndef GATE_H
#define GATE_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef struct {
  uint64_t lo, hi;
} __attribute__((aligned(16))) gk;
typedef struct {
  int nl, mb, dom, nq, n1, threads, path;
} gate_par; // 3 <= nl <= 11, mb <= 166; path 0 = best for this CPU, 1 = portable, 2 = slow reference
typedef struct gate_ctx gate_ctx;
gate_ctx *gate_new(const gate_par *);
void gate_free(gate_ctx *); // stops the threads; the work buffers stay mapped and are not erased
gk gate_mul(gk, gk);
gk gate_omega(uint64_t a);
void gate_epsc(gk e[7]);
gk gate_eps(int k);
int gate_chunk(int k); // eps(k), j(k) for output bit k
void gate_hash(const gate_ctx *, size_t n, const uint8_t *x,
               uint8_t *y); // n calls on the cube: x[n][mb] -> y[n][32*nq]
void gate_hashw(const gate_ctx *, size_t n, const uint8_t *x, size_t xs, int nq,
                gk *v); // call i reads x+i*xs (mb bytes), writes v[2*nq*i..]; one thread, reentrant
uint64_t
gate_grind(gate_ctx *, const uint8_t *x, int off,
           int g); // least u64 nonce at byte offset off (multiple of 8) with bits 32..32+g-1 of output lane 12 zero
void gate_pack(const gate_ctx *, const uint8_t *y, gk *v); // v[J]
void gate_eval(gate_ctx *, const gk *Z, gk *v);            // Z[8*mb] -> v[J] = F_j(Z), the off-cube query
void gate_svals(gk rho, int n, gk *s);                     // s_0(rho)..s_(n-1)(rho)
gk gate_peval(const gk *p, size_t len, gk rho);
void gate_lagv(int k, gk rho, gk *L); // L[2^k] on V_k
size_t gate_len1(const gate_ctx *);   // D*n1: size of the buffer for p1 and q1 (zero above the degree)
void gate_p1(gate_ctx *, size_t G, const uint8_t *x, const gk *w,
             gk *p1); // x[G*n1][mb], w[G][J]; quads with zero weights are skipped
void gate_q1(gate_ctx *, size_t G, const uint8_t *x, const gk *w,
             gk *q1); // same buffer size; entries from D(n1-1)-n1+1 on are zero
// weight-free part of round 1: one opaque blob a group (first nqg quads; format depends on nl, n1 and the back end;
// 64-byte aligned); test blobs by one gate_q1_prep with random weights
size_t gate_prep_size(const gate_ctx *, int nqg);
void gate_prep(gate_ctx *, size_t G, const uint8_t *x, int nqg, void *out); // out[G][gate_prep_size]
void gate_q1_prep(gate_ctx *, size_t Gp, int nqg, const void *const *blob, const gk *wp, size_t G, const uint8_t *x,
                  const gk *w, gk *q1); // wp[Gp][J] (zero above 2*nqg); G more groups as in gate_q1
gk gate_nod(int R, gk rho);             // N(rho) for R nodes
void gate_fold1(gate_ctx *, size_t G, const uint8_t *x, gk rho, gk *Z); // Z[G][8*mb]
size_t gate_len2(const gate_ctx *, int R);                              // D*R (zero above the degree); needs 2^k <= D
void gate_p2(gate_ctx *, size_t G, int R, const gk *Z, const gk *w, gk *p2); // Z[G*R][8*mb], w[G*R][J]
void gate_p2x(gate_ctx *, int R, const gk *Z, const gk *wA, const gk *wB, gk *pA,
              gk *pB);               // two gate_p2 calls (G = 1) in one evaluation pass
void gate_lag(int R, gk rho, gk *L); // L[R], nodes w_0..w_(R-1), degree < R (both rounds)
void gate_fold2(gate_ctx *, size_t G, int R, const gk *Z, gk rho, gk *Zo); // Zo[G][8*mb]
#ifdef __cplusplus
}
#endif
#endif
