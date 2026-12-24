// shared parameters and interfaces; field.h statics are per file, so each part calls f_init().
#include "field.h"   // CB[32] Cantor basis, WF[65536]=omega_d; F type = element of K=GF(2^128)
typedef uint16_t u16; typedef uint32_t u32;
#ifndef SR
#define SR 12      // rounds of the statement hash (12 TurboSHAKE128, 24 SHAKE128)
#endif
#ifndef HR
#define HR 12      // rounds of the wallet proof's hash h (12 TurboSHAKE128, 24 SHAKE128)
#endif
#ifndef NC
#define NC 43      // statement calls
#endif
#ifndef NA
#define NA 10      // aux words (upper bound; unused ones are zero cells)
#endif
#ifndef TQ
#define TQ 16      // queries = strata
#define AR 4       // tree arity
#define DEP 5      // depth per stratum
#define SZ 1024
#define NL 9       // test: one coin a in K[Y]/(Y^NL+Y^YK+1)
#define G4 17      // ground bits at positions
#endif
#define YK (NL==11?2:1)
#ifndef MR
#define MR 0       // 1: coins squeezed from h, no stub
#endif
#ifndef MQ
#define MQ 0       // 1: coins native, hints committed
#endif
#define PX (32*MR) // prefix (previous digest) of root message, m2, m3, m4
#define G2 8       // ground bits at tau
#define G3 (3*K1+256<=2048?11:3*K1+256<=4096?12:3*K1+256<=8192?13:3*K1+256<=16384?14:15) // at z
#define NX 32      // statement x = NX words of 16 B
#define K1 (NC*SR)
#define LA (K1<1024?10:K1<2048?11:K1<4096?12:K1<8192?13:14)
#define KC 108
#define DD (KC+TQ)
#define MM_ (TQ*SZ)
#define WO K1            // out words
#define WA (K1+NC)       // aux words
#define WM (WA+NA)       // mu (128), then mu' (8), mu1 (8), mu2 (8)
#define NS ((WM+152+7)/8)
#define WT (8*NS)        // test masks
#define WW (WT+8*NL)
#define BOFF (2<<LA)     // glue domain omega_(BOFF+s), s<128; quotient coset omega_((1<<LA)+e)
#define NS2 ((NS+NL-1)/NL)
#define L1 (PX+32*TQ)
#define L2 (PX+NL*DD*16+8)
#define L3 (PX+(K1+1)*16+8)
#define L4 (PX+19*DD*16+8)
#define LL (32+2*WW)
#define NBK(L) (((L)+1)/168+1)   // blocks of msg|tag|0x1F..0x80
// wire: x | stub d1..d4 | m2 | m3 | m4 | leaves | siblings (per query, level 0 = lowest, the AR-1 other slots in order)
#define O_X 0
#define O_S (16*NX)
#define O_2 (O_S+128*!MR)
#define O_3 (O_2+L2)
#define O_4 (O_3+L3)
#define O_L (O_4+L4)
#define O_P (O_L+TQ*LL)
#define WIRE (O_P+TQ*DEP*32*(AR-1))
enum{T_LEAF=0x41,T_NODE,T_ROOT,T_M2,T_M3,T_M4};
#ifndef NCALL
#define NCALL (TQ*(NBK(LL)+DEP)+NBK(L1)+NBK(L2)+NBK(L3)+NBK(L4))
#endif
#define NHC (MR?(2*(K1+520)+32*TQ+26)/25:MQ?(2*(K1+420)+24)/25:0)  // hint blocks of 25 lanes (upper bound)
#define CH ((NCALL+NHC+63)/64)
#ifndef LCP
#define LCP (CH<=8?3:CH<=16?4:CH<=32?5:6)
#endif
// ---- statement (statement.c). variables of a glue row: 0..107 cells of port 1, 108..215 port 2, 216..216+NX-1 words of x, 216+NX the constant 1
#define NV (216+NX+1)
typedef struct{int n; struct{int v; F c;}t[72];}Lin;
typedef struct{u128 steps; int coin; Lin a,b,c;}Row;   // on every step in steps: a*b+c; rows with equal (steps,coin) are ADDED, consecutive; weight tau^coin, coin<128
extern int st_nrow,st_pi[2][128]; extern Row*st_row;     // st_pi = word index or -1
void st_init(void);
void st_gen(u64 seed,int cheat,F*x,u16 (*cell)[KC]);     // fills cells 0..99 of words <WM, cells 100..107 of out and aux words
int st_sat(const F*x,u16 (*cell)[KC]);                   // rows + Keccak rounds hold
// ---- oracle G = BLAKE3 (transcript.c)
void b3(void*out,size_t ol,const void*in,size_t n);
typedef struct{u8 st[32]; u8*pf; size_t n,len; u8*buf; size_t nb; int ver,bad; long calls; int mn;}Tr; // mn: least grind of the next challenge (SBP)
void tr_init(Tr*t,u8*pf,size_t len,int ver); void tr_pub(Tr*t,const void*p,size_t n); void tr_sendb(Tr*t,void*p,size_t n); void tr_raw(Tr*t,void*p,size_t n);
void tr_xof(Tr*t,int g,F*o,size_t n); static inline void tr_send(Tr*t,F*a,int n){tr_sendb(t,a,16*(size_t)n);} 
#ifdef SBP // the short block proof's rule: the first of four candidates outside GF(2^64)
static inline F tr_ch(Tr*t,int g){F o[4]; tr_xof(t,g,o,4); for(int i=0;i<4;i++)if(!fe(fsn(o[i],64),o[i]))return o[i]; t->bad=1; return o[0];}
#else
static inline F tr_ch(Tr*t,int g){F o; tr_xof(t,g,&o,1); return o;}
#endif
// ---- leaf (leaf.c)
typedef struct{F a[NL],tau,z; u32 pos[TQ];}Coins;        // pos[q] in [q*SZ,(q+1)*SZ)
void lf_init(void); int lf_coins(const u8*x,const u8*stub,Coins*c); // 0 if a ground test fails or z in GF(2^16)
void lf_prove(const F*x,u16 (*cell)[KC],const u8*coins32,u8*wire,int cheat); int lf_check(const u8*wire); // scalar reference verifier
extern F lf_cj[K1]; extern u8 lf_id[32]; // 1/Z_A-prime(omega_j); id32
// ---- node. n=2^LN clients; IN,OUT: V[((cl>>3)*CH*64+c)*25+lane], u64 slot cl&7. tile e=((cl>>3)<<LCP)+(c>>6), in-tile index (c&63)*8+(cl&7); tiles with c>>6>=CH are dummy (In=0)
typedef struct{F r[24],in[512];}Wt;                      // weight eq(r,e)*in[.], r[0]=top bit of e, NE=LN-3+LCP
void sb_init(int LN); void sb_fold(const V*IN,const V*OUT,const F*rcl,F*Sin,F*Sout); // S[c*1600+64*lane+z]=sum_cl eq(rcl,cl) bit, rcl[0]=top bit
void sb_prove(Tr*t,const V*IN,const F*rcl,F*Sin,F*Sout,F*Uin,F*Uout,F v,Wt*w1,Wt*w2); // claim <Uin,Sin>+<Uout,Sout>=v
int sb_verify(Tr*t,const F*rcl,F*Uin,F*Uout,F v,Wt*w1,F*s1,Wt*w2,F*s2);
void pc_init(int LN); void pc_commit(Tr*t,const V*IN);
void pc_vroot(Tr*t);
#ifndef HIDDEN
void pc_open(Tr*t,const V*IN,const Wt*w1,const Wt*w2); int pc_verify(Tr*t,const Wt*w1,const F*s1,const Wt*w2,const F*s2); // s_k[1600]=sum_inst w_k(inst) bit, already in the transcript
#endif
