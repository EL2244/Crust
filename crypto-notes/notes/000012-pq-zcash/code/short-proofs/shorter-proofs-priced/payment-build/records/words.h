// words.h: public words of a record of set A (standard signer with MU = 8, or our signer with MU = 4), in F = GF(2)[x]/(x^128+x^7+x^2+x+1). Portable C (PCLMUL; wider forms optional).
#pragma once
#include <stdint.h>
// C_WD: bytes of a commitment. TQ points in TQ of 64 strata of 1,024; MD: degree of the modulus; KD: entries of a row left out; TN: room for tops in a file's record of RL lanes
// TH: mask entries; SM, SW, SF: slots of M, the wide rows and f' in block 0; XS: salt bytes after the blocks, hashed first with the salt slots; H24: row blocks of 24-round calls; NSY: symbols
#if MU==8
enum{TQ=59,MD=860,KD=44,TH=16,C0=96,NPORT=1136,SM=16,SF=44,XS=0,H24=13,NSY=23};
#else
enum{TQ=40,MD=640,KD=40,TH=20,C0=128,NPORT=1217,SM=8,SF=62,XS=16,H24=0,NSY=25};
#endif
enum{C_WD=59,NJ=MD+16&-16,NWD=16,SH=688,STUB=7*C_WD,TN=342,RL=10+8*TN,NSEL=65-TQ,SW=SM+8,GM_=SM/8,RP=8/MU,YB=MU>4?14:13,YK=1<<YB};
typedef uint64_t GF_ __attribute__((vector_size(16)));
typedef struct{int beta,p,pad[2]; uint8_t d[7][64],a[32],nf[2][2][32]/*[0,1][input]; nf[1] = 0 if p = 0*/,item[32]; uint16_t x[64]/*1024 stratum + low, rising; 0 from TQ on*/;
 GF_ r[3],xi,th,y0,la[NPORT],WE[NSY],ga[64],AL[1664],RC[3][64],M[NJ]/*monic, M[MD] = 1*/,al[NJ],S[NJ]; /* phi applied */ uint16_t aw[NWD]; GF_ sg[NJ+1],be[64];/*pw_mod: S / X_1024 in powers of 1 / X, beta at the points*/ GF_ wf[512];/*weight of each file's tops*/}Rec;
enum{K0=1664,KZ=1792*MU,KY=KZ-MU*KD,PD_=0,PA_=28,PN_=30,PP_=38,PY_=39,PB_=40,PE_=PB_+10*TQ,PL_=PE_+NSEL*TQ,PX1=PL_+NPORT,PX2=PX1+316,PW_=PX2+156,PAL=PW_+NSY*64,PRC=PAL+K0,PT_=PRC+192,PX3=PT_+1792};
static inline int nb(int beta){return RP*beta+1;} // column blocks
static inline int m3(int beta){return 4*beta+1;} static inline int n3(int M3){return 5*M3-4;} static inline int dlt(int M3){return 93+M3;}
static inline int PS_(int M3){return PX3+n3(M3);} static inline int PU_(int M3){return PS_(M3)+dlt(M3);} static inline int npub(int M3){return (PU_(M3)+dlt(M3)+3)&-4;}
// slots of column block k that hold no polynomial and are 0
static inline uint64_t idle(int k){return !k?~0ULL<<SF+1:MU>4?(k<13?1ULL<<63:k>13?0xff800000ff800000:0):k>4?0xff800000ff800000|(k&1?0:1ULL<<54):k==2?3ULL<<62:0;}
// groups of eight slots that the modulus test weighs, in block k
static inline int groups(int k){return k?255:(2<<SF/8)-(1<<GM_);}
// body offsets (bytes): key|ports, y, P1, P2, P3, v, v0, z, nonces, columns; then what the receiver restores: the 64 subroots, and omega at the points
enum{B_PORT=32,B_G=32+16*NPORT,B_B=B_PORT+256,B_P1=B_G+16*MD,B_P2=B_P1+16*316,B_P3=B_P2+16*156};
static inline long B_V(int M3){return B_P3+16*n3(M3);} static inline long B_Z(int M3){return B_V(M3)+16*(K0+dlt(M3));} static inline long B_N(int M3){return B_Z(M3)+2*KZ;}
static inline long B_C(int beta,int q){return B_N(m3(beta))+28+q*(C0+128L*RP*beta+XS+640);} static inline long B_S(int beta){return B_C(beta,TQ);} static inline long B_W(int beta){return B_S(beta)+4096;} static inline long blen(int beta){return B_W(beta)+1024;}
typedef struct{uint16_t R[64]; GF_ W[8];}Ent; // T[blk][q]: R + a m_theta at x_q by slot, 0 on salt and idle slots of block 0; W_a at x_q by group, beta on the group of M
#ifdef __cplusplus
extern "C"{
#endif
void pw_init(void); extern GF_ pw_img[128]/*phi(zeta_b)*/; extern uint16_t pw_wb[65536]/*WB[x]*/;
GF_ pw_phi(const void*k16),pw_phib(uint16_t b); void pw_unphi(GF_ y,void*k16);
int pw_mod(Rec*);                                    // sg and be from M, S, x; 0 iff M has no root among the points
void pw_sum3(int M3,GF_*o);                          // o[j] = sum of X_j over the third domain, j < 128
void pw_pub(const Rec*,GF_*o);                       // npub(M3) words; digests, a, nf as raw bits; PE_+NSEL q+d = [x_q in stratum q + d]; PW_+64y+z = WE_y ga_z
void pw_big(const Rec*,Ent*T);                       // T[64 blk + q]
// sum over blk < nb(beta), q, slot of fb fq fs phi(R); fast if fs[j] = fs[31] fs[32+j] for j < 32
GF_ pw_cols(const Rec*,const GF_*fb,const GF_*fq,const GF_*fs),pw_cols_slow(const Rec*,const GF_*fb,const GF_*fq,const GF_*fs);
// sum over blk < nb(beta), q, group < 8 of fb fq fa W
GF_ pw_mods(const Rec*,const GF_*fb,const GF_*fq,const GF_*fa),pw_mods_slow(const Rec*,const GF_*fb,const GF_*fq,const GF_*fa);
int pw_mods_lean(Rec*,const GF_*fb,const GF_*fq,const GF_*fa,GF_*sum); // pw_mod and pw_mods in one pass, before pw_msg; returns as pw_mod
// message weights: o[I] = sum_q nu_q X_I(x_q) for I < KY, o[YK+i] = sum_q nu_(64+q) beta_q X_i(x_q) for i < MD, else 0; YK + 1,024 words
void pw_msgw(const Rec*,const GF_*nu,GF_*o);
// sum over k of o[k] prod_(i <= YB, bit i of k is 0) y_i
GF_ pw_msg(const Rec*,const GF_*nu,const GF_*y);
GF_ pw_dot(const Rec*,const GF_*o);                  // <o, pw_pub>
#ifdef __cplusplus
}
#endif
