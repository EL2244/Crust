// words.h: public words of a record, in F = GF(2)[x]/(x^128+x^7+x^2+x+1). Portable C (PCLMUL; wider forms optional).
#pragma once
#include <stdint.h>
// macros from config.sh. ROUTE: 1 key, 2 pins; C_WD, C_OM, C_LK, C_KR, C_MM, C_TQ
#if C_TQ>64||C_TQ<33||C_MM%2==0||C_MM<1537||C_MM>1791
#error range of the kernels; strata are 1,024 points
#endif
#define KP 32 // first index in pw_img of the third word of an entry of T
enum{TQ=C_TQ,C0=80,KG=13313+C_MM,NJ=C_MM+32&-32/*u = 0 above MM*/,NPORT=1140-4*C_LK,NWD=ROUTE>1?112:16*C_KR,SH=624,STUB=7*C_WD};
typedef uint64_t GF_ __attribute__((vector_size(16)));
typedef struct{int beta,M3,p,pad; uint8_t d[7][64],a[32],nf[2][2][32]/*[0,1][input]; nf[1] = 0 if p = 0*/,item[32]; uint16_t x[64]/*1024q + low; 0 from TQ on*/;
 GF_ r[3],xi,th,y0,la[NPORT],WE[23],ga[64],AL[1664],RC[3][64]; /* phi applied */ uint32_t al[NJ][4]/*u, a, b, c*/; uint16_t aw[128]/*0 from NWD on*/; uint8_t cm[2][64],idw[32],pid[32];/*read by Tie, ROUTE 2*/}Rec;
enum{K0=1664,KK=13312,KZ=14336,PD_=0,PA_=28,PN_=30,PP_=38,PY_=39,PC_=40,PI_=48,PJ_=50,PB_=ROUTE>1?52:40,PL_=PB_+10*TQ,PX1=PL_+NPORT,PX2=PX1+316,PW_=PX2+156,PAL=PW_+23*64,PRC=PAL+K0,PT_=PRC+192,PX3=PT_+1792};
static inline int n3(int M3){return 5*(M3-1)+1;} static inline int dlt(int M3){return 93+M3;} static inline int m3(int beta){return beta<=15?64:128;}
static inline int PS_(int M3){return PX3+n3(M3);} static inline int PU_(int M3){return PS_(M3)+dlt(M3);} static inline int npub(int M3){return (PU_(M3)+dlt(M3)+3)&-4;}
// body offsets (bytes): key|ports, g, P1, P2, P3, v, v0, z, nonces, columns
enum{B_PORT=32,B_G=32+16*NPORT,B_B=B_PORT+256,B_O=B_B+224/*ROUTE 2: (ow, tv, vx) x 2*/,B_P1=B_G+4*KG,B_P2=B_P1+16*316,B_P3=B_P2+16*156};
static inline long B_V(int M3){return B_P3+16*n3(M3);} static inline long B_Z(int M3){return B_V(M3)+16*(K0+dlt(M3));} static inline long B_N(int M3){return B_Z(M3)+2*KZ;}
static inline long B_C(int beta,int q){return B_N(m3(beta))+28+q*(C0+128L*beta+640);} static inline long blen(int beta){return B_C(beta,TQ);}
#ifdef __cplusplus
extern "C"{
#endif
void pw_init(void); extern GF_ pw_img[128]/*phi(zeta_b)*/; extern uint16_t pw_wb[65536]/*WB[x]*/;
GF_ pw_phi(const void*k16),pw_phib(uint16_t b); void pw_unphi(GF_ y,void*k16);
void pw_pub(const Rec*,GF_*o);                       // npub(M3) words; digests, a, nf, cm, id, 00 | pid as raw bits; PW_+64y+z = WE_y ga_z
void pw_big(const Rec*,uint16_t*T); // T[blk][q][64][3] = (alpha_0, alpha_1, R + a m_theta) at x_q; unit vectors on U_p, m_theta on M, 0 on salt and zero slots
// sum over blk <= beta, q, slot of fb fq fs phi(T as 6 bytes); fast if fs is a tensor with fs[63] = 1 and fb[0..31] one on the coins fb[32..36]; x_q lies in stratum q
GF_ pw_cols(const Rec*,const GF_*fb,const GF_*fq,const GF_*fs),pw_cols_slow(const Rec*,const GF_*fb,const GF_*fq,const GF_*fs);
// sum over I < KG, q of nu_q X_I(x_q) prod_(i < 14, bit i of I is 0) y_i
GF_ pw_msg(const Rec*,const GF_*nu,const GF_*y);
GF_ pw_dot(const Rec*,const GF_*o);                  // <o, pw_pub>
#ifdef __cplusplus
}
#endif
