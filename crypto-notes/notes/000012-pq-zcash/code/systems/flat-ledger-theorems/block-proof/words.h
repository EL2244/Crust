// words.h: public words of a record, in F = GF(2)[x]/(x^128+x^7+x^2+x+1). Portable C (PCLMUL; wider forms optional).
#pragma once
#include <stdint.h>
// -DMIDDLE: the middle set. TQ columns in strata of SWD points, SD parts of alpha, C0 bytes in block 0 of a column; R has room for QS columns
#ifdef MIDDLE
enum{TQ=151,SWD=432,SD=8,QS=256};
#else
enum{TQ=128,SWD=512,SD=7,QS=128};
#endif
enum{C0=76+2*SD,RS=64*QS};
typedef uint64_t GF_ __attribute__((vector_size(16)));
typedef struct{int beta,M3,p,pad; uint8_t d[6][64],a[32],nf[2][2][32]/*[0,1][input]; nf[1] = 0 if p = 0*/,item[32]; uint16_t x[QS]/*SWD q + low; 0 from TQ on*/;
 GF_ r[3],xi,th,y0,la[1094],WE[23],ga[64],AL[1664],RC[3][64]; /* phi applied */ uint16_t alpha[SD][32][64];}Rec;
enum{K0=1664,KK=13312,KZ=14336,NPORT=1094,PD_=0,PA_=24,PN_=26,PP_=34,PY_=35,PB_=36,PL_=PB_+9*TQ,PX1=PL_+NPORT,PX2=PX1+316,PW_=PX2+156,PAL=PW_+23*64,PRC=PAL+K0,PT_=PRC+192,PX3=PT_+1792};
static inline int n3(int M3){return 5*(M3-1)+1;} static inline int dlt(int M3){return 93+M3;} static inline int m3(int beta){return beta<=15?64:128;}
static inline int PS_(int M3){return PX3+n3(M3);} static inline int PU_(int M3){return PS_(M3)+dlt(M3);} static inline int npub(int M3){return (PU_(M3)+dlt(M3)+3)&-4;}
// body offsets (bytes): key|ports, g, P1, P2, P3, v, v0, z, nonces, columns
enum{B_PORT=32,B_G=17536,B_GB=B_G+8*KK,B_GC=B_GB+4*KK,B_P1=B_G+2*SD*KK,B_P2=B_P1+16*316,B_P3=B_P2+16*156};
static inline long B_V(int M3){return B_P3+16*n3(M3);} static inline long B_Z(int M3){return B_V(M3)+16*(K0+dlt(M3));} static inline long B_N(int M3){return B_Z(M3)+2*KZ;}
static inline long B_C(int beta,int q){return B_N(m3(beta))+24+q*(C0+128L*beta+576);} static inline long blen(int beta){return B_C(beta,TQ);}
#ifdef __cplusplus
extern "C"{
#endif
void pw_init(void); extern GF_ pw_img[128]/*phi(zeta_b)*/; extern uint16_t pw_wb[65536]/*WB[x]*/;
extern GF_ pw_kap; // the weight of the test on z beside the tests on g: phi(kappa_7); in the middle set g fills F, and the caller sets this to a challenge of the block proof
GF_ pw_phi(const void*k16),pw_phib(uint16_t b); void pw_unphi(GF_ y,void*k16);
void pw_pub(const Rec*,GF_*o);                       // npub(M3) words; digests, a, nf as raw bits; PW_+64y+z = WE_y ga_z
void pw_big(const Rec*,GF_*A,uint16_t*R);            // A[blk][64] = phi(sum kappa_p alpha_p) on f slots (M too), phi(kappa_p) on U_p, else 0; R[blk][QS][64] in B (m_theta(T_q) on M, 0 on U, salt, zero slots)
// sum over blk <= beta, q < TQ, slot of fb fq fs (A + pw_kap phi(R)); fs[j] = fs[j & 31] fs[32 (j >> 5) + 31] / fs[31] is a tensor, as are fb, fq (not needed)
GF_ pw_cols(const Rec*,const GF_*fb,const GF_*fq,const GF_*fs),pw_cols_slow(const Rec*,const GF_*fb,const GF_*fq,const GF_*fs);
// sum over I < KZ, q of nu_q X_I(x_q) prod_(i < 14, bit i of I is 0) y_i
GF_ pw_msg(const Rec*,const GF_*nu,const GF_*y);
GF_ pw_dot(const Rec*,const GF_*o);                  // <o, pw_pub>
#ifdef __cplusplus
}
#endif
