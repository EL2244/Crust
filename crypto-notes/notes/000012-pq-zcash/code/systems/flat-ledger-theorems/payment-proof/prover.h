// prover.h: C ABI of libpay (not reentrant: one call at a time a process). K = 16 bytes, tower basis
#include <stdint.h>
#include <stddef.h>
#ifdef __cplusplus
extern "C"{
#endif
#pragma GCC visibility push(default)
// a Stm is never received: pay_stm makes it (m, e, p, id, nx, nr too) from the node's pid, roots and timing and the form; 0 ok. prove, check, weights refuse (-2) any but the last one made (not under -DTEST)
int pay_stm(void*stm,const uint8_t*pid,const uint8_t*form,size_t n,const uint8_t*rt,const uint8_t*R,uint32_t nR,uint32_t E,uint32_t lag,uint32_t life);
typedef struct{uint64_t w[2];} payK;
#ifdef MIDDLE
#define PAY_X 160
#else
#define PAY_X 128
#endif
typedef struct{payK y0,la[1152],X1[320],X2[192],X3[1280],WE[64],ga[64],AL[1664],RC[3][64],Psi[384],XT[1792],xi,r[3],th; int32_t x[PAY_X]; uint8_t lk[32],pad[32];} payW; // AL, XT by entry index; RC[j][z]
void pay_init(void); void pay_sizes(uint64_t*s); // Stm, Wit, body, beta, M3, Delta, sizeof payW, symbols
void pay_offsets(uint64_t*o); // ports, g, P1, P2, P3, v, v0, z, nonces, columns, column size
void pay_params(uint8_t*d),pay_build(uint8_t*d); // params: verifier (source id, tables), in id; build: sources and flags, in the tape
int pay_prove(const void*stm,const void*wit,const uint8_t*ck,uint8_t*stub,uint8_t*body,int forcing); // forcing (-DTEST only): 0 honest, 1 any witness, 2 P_i forced, 3 v_0 too, 4 z too
int pay_check(const void*stm,const uint8_t*stub,const uint8_t*body); // bits: 1 derive, 2 digests, 4 first sum, 8 and 16 links of rounds, 32 gate test, 64 read-out of z, 128 g, 256 z, 512 tie
int pay_weights(const void*stm,const uint8_t*stub,payW*w); // derive + public words; 0 ok; sets the record for the two calls below
void pay_alpha(uint16_t*a);  // [7, or 8 in the middle set][beta+1][64], 0 / 1 on slots that are no f_i
void pay_R(uint16_t*r);      // [128, or 151][beta+1][64]
#ifdef TEST
extern void(*pay_hook)(int i,uint8_t*body); // tests: called before digest i (0-5) and, i = 6, at the end
void pay_del(int fam);
#endif
#pragma GCC visibility pop
#ifdef __cplusplus
}
#endif
