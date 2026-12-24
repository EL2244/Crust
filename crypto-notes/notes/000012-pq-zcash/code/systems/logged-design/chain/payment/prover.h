// prover.h: C ABI of libpay (not reentrant: one call at a time a process). K = 16 bytes, tower basis
#include <stdint.h>
#include <stddef.h>
#ifdef __cplusplus
extern "C"{
#endif
#pragma GCC visibility push(default)
// a Stm is never received: pay_stm makes it (m, e, p, id, nx, nr too) from the node's pid, roots and timing and the form; 0 ok. prove, check, weights refuse (-2) any but the last one made (not under -DTEST)
int pay_stm(void*stm,const uint8_t*pid,const uint8_t*form,size_t n,uint32_t g,const uint8_t*rt/*rt | zid, 96 B*/,const uint8_t*R,uint32_t nR,uint32_t E,uint32_t lag,uint32_t life);
typedef struct{uint64_t w[2];} PayK;
typedef struct{PayK y0,la[1792],X1[320],X2[192],X3[640],WE[64],ga[64],AL[1664],RC[3][64],Psi[256],XT[1792],xi,r[3],th; int32_t x[128]/*TQ used*/; uint8_t lk[32],pad[32];} PayW; // AL, XT by entry I; RC[j][z]
void pay_init(const uint8_t*pid/*32 B; pay_stm refuses any other*/); void pay_sizes(uint64_t*s); // Stm, Wit, body, beta, M3, Delta, sizeof PayW, symbols
void pay_offsets(uint64_t*o); // ports, g, P1, P2, P3, v, v0, z, nonces, columns, column size
void pay_params(uint8_t*d),pay_build(uint8_t*d); // params: verifier (source id, tables, public words), in id; build: digest of the sources, in the tape
int pay_prove(const void*stm,const void*wit,const uint8_t*ck,uint8_t*stub,uint8_t*body,int mode); // mode (-DTEST only): 0 honest, 1 any witness
size_t pay_wire(uint8_t*body,uint8_t*wire,int unpack/*1 unpack, + 2 if p = 0*/); // the wire form and its length
size_t pay_wire2(const void*stm,const uint8_t*stub,uint8_t*body,uint8_t*wire,int unpack);
size_t pay_head(const void*stm,const uint8_t*stub,const uint8_t*body,uint8_t*head); // key | ports | rt | nonce of a body that passes; its length
int pay_open(const void*stm,const uint8_t*stub,const uint8_t*head); // 1 d_1, 2 Tie
int pay_wflag(const void*stm); // flags of pay_wire for this statement (p, siblings that are 0 and unsent)
int pay_sheaf(const uint8_t*pid,const uint8_t*core,size_t n,uint32_t u,const uint8_t*rt,const uint8_t*R,uint32_t nR,uint32_t E,uint32_t lag,uint32_t life,const uint8_t*nr/*header*/,const void*wit/*of this sheaf*/,const uint8_t*ck,uint8_t*stub,uint8_t*bodies); // sheaf u; ck = ck_1. -DTEST only: pid = 0, core = the heads (HDS each), R = one whole Stm, rest unread
int pay_derive(const void*stm,const uint8_t*stub); // queries and zero bits only
void pay_pc(const uint8_t*body,uint8_t*pc112);
size_t pay_hwire(uint8_t*head,uint8_t*wire,int flags/*as pay_wire*/); void pay_hm(uint8_t*hm144);
void pay_lens(const void*stm,uint64_t*wire_head); // callers test these lengths before unpacking. Owed by V beside pay_stm: branch, expiry, floor, lam of parts, the K that (branch, l) fix
void pay_lean(int on); // before pay_init
int pay_anchor(const uint8_t*nr/*32 B, from the header of the anchor*/); // after pay_stm, before each proof and before check, weights (else -3); 0 ok
int pay_keys(const void*stm,void*wit,const uint8_t*ck); // k is the caller's (never 0, never twice); writes the nu, ke that pay_prove uses at mode 0, whatever the caller's
int pay_check(const void*stm,const uint8_t*stub,const uint8_t*body); // bits: 1 derive, 2 digests, 4, 8, 16, 32, 64 the sums, 128 g, 256 z, 512 tie
int pay_weights(const void*stm,const uint8_t*stub,PayW*w); // derive + public words; 0 ok; sets the record for the three calls below
void pay_big(uint16_t*r); // [TQ][beta+1][64][3]: alpha_0, alpha_1, R + a m_theta at x_q; PN: word m & 7 of W_(8k + m / 8), beta on the first eight, R; out[0] below weighs W_a by ds[8 (a & 7)]
// out[0] = sum be_q db_k ds_m (alpha_0 + kappa_1 alpha_1), out[1] likewise for the third word
void pay_fold(const PayK*be,const PayK*db,const PayK*ds,PayK*out);
size_t pay_coins(uint8_t*o); // rho_1, K words, r_1..3, xi, theta, a, x (i32)
void pay_mul(const PayK*a,const PayK*b,PayK*o,size_t n);
#pragma GCC visibility pop
#ifdef __cplusplus
}
#endif
