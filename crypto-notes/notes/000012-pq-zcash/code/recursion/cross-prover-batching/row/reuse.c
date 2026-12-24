// reuse k: what two proofs from the same randomness reveal (Section F, proving twice).
// The selector's component of z1 is linear in the 52 selector bits and in 512 bits of the masks N1 and M1. We eliminate the masks and solve for what is left.
#include "prover.h"
enum { NV_ = 512 + CALLS, WORDS = 10 };      // unknowns: N1, M1, the selector bits; then the right-hand side
static u64 eqs[768][WORDS]; static int neq;
static void add_column(int first, int var, u128 lo, int top, int shift, int len) {      // (lo + top T^128) T^shift (1 + .. + T^(len-1))
  for (int i = 0; i <= 128; i++) if (i < 128 ? lo >> i & 1 : top) for (int j = 0; j < len; j++) eqs[first + i + shift + j][var / 64] ^= 1ULL << var % 64; }
static void add_proof(const u8* w) { static Dv d; Chal c; if (!coins(w, &c)) abort(); derive2(w, &c, &d); derive3(&c, &d); int f = neq; neq += 384; memset(eqs[f], 0, 384 * 8 * WORDS);
  u128 z = fu(binary(&d.inv1, d.Z)); for (int j = 0; j < 256; j++) add_column(f, j, z, 0, j, 1), add_column(f, 256 + j, d.m1, 1, j, 1);
  for (int n = 0; n < CALLS; n++) add_column(f, 512 + n, fu(binary(&d.inv1, d.L[MUX(n)])), 0, 0, 256);
  for (int j = 0; j < 384; j++) eqs[f + j][NV_ / 64] |= (u64)(((u16*)(w + W_Z))[2 * j + (C_SEL & 1)] >> (C_SEL >> 1) & 1) << NV_ % 64; }
// Returns the number of selector bits that the equations determine, and counts those that are right; -1 if the equations have no solution
static int solve(const Path* p, int* right) { int r = 0, piv[NV_], known = 0; *right = 0;
  for (int v = 0; v < NV_; v++) { int i = r; while (i < neq && !bit(eqs[i], v)) i++; piv[v] = -1; if (i == neq) continue;
    for (int k = 0; k < WORDS; k++) { u64 t = eqs[i][k]; eqs[i][k] = eqs[r][k]; eqs[r][k] = t; } for (i = 0; i < neq; i++) if (i != r && bit(eqs[i], v)) for (int k = 0; k < WORDS; k++) eqs[i][k] ^= eqs[r][k]; piv[v] = r++; }
  for (int i = r; i < neq; i++) if (bit(eqs[i], NV_)) return -1;
  for (int n = 0; n < CALLS; n++) { int i = piv[512 + n]; if (i >= 0 && __builtin_popcountll(eqs[i][8] & ~(1ULL << NV_ % 64)) == 1) known++, *right += bit(eqs[i], NV_) == (p->sel[n][0] & 1); } return known; }
int main(int c, char** v) { int K = c > 1 ? atoi(v[1]) : 0; if (K < 1) return fputs("usage: reuse k\n", stderr), 2; wallet_init(); static u8 a[RWIRE + 256], b[RWIRE + 256], key[32], fresh[32], x[32]; static Path p; int same = 0, one = 0, known[5] = {0}, right[5] = {0}, other = 0, spare = 0, r;
  for (u64 k = 0; k < K; k++) { u64 s[4] = {k, 7}; make_path((u8*)s, 0, &p, x); b3(key, 32, s, 8); b3(fresh, 32, s, 16); if (!prove(key, fresh, x, &p, a, 0) || !prove(key, fresh, x, &p, b, 0)) abort(); same += !memcmp(a, b, RWIRE);
    for (int j = 8; j < 30; j++) if (j % 15 >= 8) for (int q = 0; q < 4; q++) spare += __builtin_popcountll(wb[R_PAD8][j][q]);
    neq = 0; add_proof(a); one += solve(&p, &r);
    for (int i = 1; i <= 4; i++) { u64 n = 0; memcpy(&n, a + W_NONCE + 6 * (i - 1), 6); first_nonce[i] = n + 1; if (!prove(key, fresh, x, &p, b, 0)) abort(); first_nonce[i] = 0; neq = 0; add_proof(a); add_proof(b); known[i] += solve(&p, &r); right[i] += r; }
    prover_tag[0] ^= 1; prove(key, fresh, x, &p, b, 0); prover_tag[0] ^= 1; neq = 0; add_proof(a); add_proof(b); other += solve(&p, &r) < 0; }
  printf("equal inputs give equal bytes %d/%d; selector bits determined by one proof %d/%d\n", same, K, one, K * CALLS);
  for (int i = 1; i <= 4; i++) printf("same randomness, another nonce in round %d: selector bits determined %d/%d, right %d\n", i, known[i], K * CALLS, right[i]);
  printf("another prover tag: no common masks fit the two proofs %d/%d\n", other, K);
  printf("bits set in the pad rows outside the pads and the tails: %d\n", spare); }
