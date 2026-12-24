// prover.h: C ABI of libpay (not reentrant: one call at a time a process). K = 16 bytes, tower basis
#include <stdint.h>
#include <stddef.h>
#ifdef __cplusplus
extern "C"{
#endif
#pragma GCC visibility push(default)
// a Stm is never received: pay_stm makes it (m, e, p, id, nx, nr too) from the node's pid, roots and timing and the form; 0 ok. prove, check, weights refuse (-2) any but the last one made (not under -DTEST)
int pay_stm(void*stm,const uint8_t*pid,const uint8_t*form,size_t n,const uint8_t*rt/*rt | zid, 96 B*/,const uint8_t*R,uint32_t nR,uint32_t E,uint32_t lag,uint32_t life);
typedef struct{uint64_t w[2];} payK;
typedef struct{payK y0,la[1152],X1[320],X2[192],X3[640],WE[64],ga[64],AL[1664],RC[3][64],Psi[256],XT[1792],xi,r[3],th; int32_t x[128]/*TQ used*/; uint8_t lk[32],pad[32];} payW; // AL, XT by entry index; RC[j][z]
void pay_init(const uint8_t*pid/*32 B; pay_stm refuses any other*/); void pay_sizes(uint64_t*s); // Stm, Wit, body, beta, M3, Delta, sizeof payW, symbols
void pay_offsets(uint64_t*o); // ports, g, P1, P2, P3, v, v0, z, nonces, columns, column size
void pay_params(uint8_t*d),pay_build(uint8_t*d); // params: verifier (source id, tables, public words), in id; build: sources and flags, in the tape
int pay_prove(const void*stm,const void*wit,const uint8_t*ck,uint8_t*stub,uint8_t*body,int forcing); // forcing (-DTEST only): 0 honest, 1 any witness, 2 P_i forced, 3 v_0 too, 4 z too
int pay_keys(const void*stm,void*wit,const uint8_t*ck); // writes the k, nu, ke, wr that pay_prove uses at forcing 0, whatever the caller's
int pay_check(const void*stm,const uint8_t*stub,const uint8_t*body); // bits: 1 derive, 2 digests, 4 to 64 the five tests on rounds and values, 128 g, 256 z, 512 tie
int pay_weights(const void*stm,const uint8_t*stub,payW*w); // derive + public words; 0 ok; sets the record for pay_big
void pay_big(uint16_t*r); // [TQ][beta+1][64][3]: alpha_0, alpha_1, R + a m_theta at x_q
#ifdef TEST
extern void(*pay_hook)(int i,uint8_t*body); // tests: called before digest i (0-6) and, i = 7, at the end
void pay_del(int fam);
#endif
#pragma GCC visibility pop
#ifdef __cplusplus
}
#endif
