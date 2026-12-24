// circuit.h: statement, witness, rows and tables; two inputs a group
#pragma once
#include <stdint.h>
#include <vector>
#include <stddef.h>
typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;
#include <config.h> // the first on the include path
#include "widths.h"
constexpr int XW_=NW_>42?21:16,XM_=(1<<XW_)-1,CL=NW_/8,EL=(NW_+7)/8,EN_=FA>1?EL:8,RP_=FA>1?2:1,DB_=RP_*FL_,RL=FA?27+EN_*TN_:8,XI_=FA==3?12:9,PN_=FA?TN_+2:1,PR_=FL_+4,RG_=FA?PR_-1:31; // lanes a child, an entry, a file's record (9 of state, N_f, entries); public words a file; glue place of input 0
constexpr u64 KND=FA==3&&NW_<43?NW_:FA,NBF=FA<2?512:NW_>42?341:8*NW_; // kind, node bits
#define GM_ 1
#define NUF (WR_||C6)
constexpr int SQ_[8]={1,4,16,64,0x1b,0x6c,0xab,0x9a}; // squares of the basis
// NLY, LYB and SGL size a signature that is checked inside the proof. With NS_ 1, as in every caller, there is none
constexpr int NLY=13,LYB=SG_>2?1350:(SG_==2?64:68)*SV_+80,SGL=NS_?0:SG_>2?(80+162*FK+LYB*NLY)/8:SG_?(16+16*SG_*SG_+(SV_+128)*FK+LYB*NLY)/16*2:2136,CTL=NS_?14:ZF?4:SGL,VKB=NS_?48:SG_>2?50:SG_?48:32,VKL=NS_?6:SG_>2?8:SG_?6:4,HB=NS_?0:SG_?SG_&1:12-3*RTE,H24=SG_?0:HB+1,NLA=SG_?1792:1152,XS_=FA||SG_; // lanes of signature, key; block of the cell; blocks with 24-round places
constexpr int LD=LK>1?-8:LK?4:VKL-4,BETA=LIST?QPB:HB+1+NI_*KS/64,NGR=128*BETA,NU2=LIST?NGR+1:640,CEL=15+30*NI_+76*RING,ND_=40,NPW=(8+2*WR_)*NI_+4+2*NUF+4*RING+CTL/2+C6*(CEL+9)/2; // blocks, groups, port words of 16 B
static_assert(FA==1&&RT==1&&!ZF&&C6>=KR&&SGL%2==0,"sig");
#define PAD(t,w) ((u64)(w)|(u64)(t)<<51|0x9FULL<<56) // t is a five-bit tag. The commitment and the transcript use 28 to 31, and 31 escapes to a subtag in w
struct Read{u32 lv,gap,dir,pad; u64 key[16],sib[FA?FL_:28][FA>1?16:8];};
struct Inp{u32 re,j,b,pad; u64 v,dir,bl[4],nk[4],rcm[4],s[4],a0[4],wr[4],sib[ND_][8]; Read r[KS];};
struct Wit{u64 vk[VKL],uw[8],sig[SGL],k[4],nu[4],th[4],w,cap,lmax,ka[NI_][8],vo[NI_],ke[4],sm[1],po[16],ps[4][8],pe,pt,tp[6],dp[8*RING]; Inp in[NI_];}; // index 0 = change; vo[0] = w - fee
struct Ports{u64 y0[NI_][8],y1[NI_][8],B[8],Bp[8*RING],nu[4*NUF],wr[NI_*WR_][4],tg[8*C6],ce[C6*CEL],z[C6],ct[CTL];}; // z = 0
struct Stm{u32 n,K,e,p,l,pad; u64 fee,vpos,vneg,pid[4],m[4],a[4],idw[8],al[4*RING],ap[4*RING],id[4],nx[4],nr[4],nf[2][NI_][4],cm[NI_][8],rt[8],zid[4],sl[8],R[KS][RL];}; // pid: the identifier of the chain; nf[d][i]; cm zero-filled; R = R* from e on
constexpr size_t HDS=offsetof(Stm,R); // keys and tape read the head: nr names the tables
static inline u64 rnum(const Stm*s,int d){u32 n=s->pad&4095,g=s->pad>>12; return RING?n|(d?(g?g:n+1>>1)-1:g)<<12:NI_;} // number of B, of B'
// rows: RW[group][lane][strip], group = (4h+s)*32+i, lanes 0-24, 25 = auxiliary (bits below TH_ never read, TH_ the word, 62 = s2, 63 = s1); bit address in a row = 64*lane+z
extern u64 (*RW)[26][64];
#define GR(h,i,s) ((4*(h)+(s))*32+(i))
enum{cC,cF,cL,cX,cR,cW,NCLS}; // at most 8
enum{yLF=0,yX=4,yIa=8,yIb,yIc,yI24,yMX,yM2,yQ,yOa,yOb,yOc,yOd,yOe,yOf,yOg,yAN,yMN,ySL,yON,yOS,yG0=GM_?26:64,NSY=GM_?28:SV_>16?27:XS_?26:23};
struct Term{u8 cl,i,s,y,to,pl,sh; u16 fam;};          // symbol y of row (i,s) times 2^sh into plane pl of place to (any place; i or i+1 is the fast path); LF_g, X_g fixed: inner 3s'+g / 9.s', halves 10+g / 9.3
enum{pCOPY,pBC,pPRE,pMUL=4}; // pMUL+k, k < 16, cross patterns only: lane src/64 times mu[k] in GF(2^64) into dst = 0 or 64, len 64
                                  // dst+j ^= src+j | src | xor of src..src+j-1
struct Piece{u16 src,dst,len,mode;}; typedef std::vector<Piece> Pat;
struct Loc{u8 cl,i,s,to,pl; u16 pat,fam;};              // dst = 64*u+z < 512; to = any place
struct LocC{u8 cl,to,pl; u16 fam; u64 w[8];};           // constant side
struct LocP{u8 h,a,i,s,to,pl; u16 bit; u32 f; u16 fam;};          // row bit times (R_f + R*), 8 lanes
struct End{u32 e; u8 h,a,i,s; u16 pat; u8 byp;};        // dst < 128; byp = 1: times p
struct Om{u32 e; u8 h,i,s,q;};                       // row bit 1600 + TH_ of strip a < 16 into bit 16*q+a of equation e
enum{rCONST,rPUB,rPORT}; struct Rhs{u32 e; u16 kind,idx; u64 w[2];};
struct Circ{u8 cls[BETA][64]; std::vector<Pat> lp,xp; std::vector<Term> T; std::vector<Loc> L; std::vector<LocC> C; std::vector<LocP> P; std::vector<End> E; std::vector<Rhs> R; std::vector<u16> efam; std::vector<const char*> fam; u32 ne; int npub; u64 Rs[RL]; std::vector<Om> O; u64 mu[24],MT[64][64];};
extern Circ CI; extern u64 TAB[2][256][8]; // piece mode 3: a row of bits times the public words of table dst
// NS_: pMUL+k = lane times the word tables MT[k]; an element a + bZ of L fills four tables (a, b X^61; b, a + b): low from low, low from high; high from low, high from high
static inline void mtab(int k,const u64*e){auto x=[](u64 a){return a<<1^(a>>63)*27;}; u64 c[4]={e[0],e[1],e[1],e[0]^e[1]}; for(int i=0;i<61;i++)c[1]=x(c[1]); for(int i=0;i<4;i++)for(int j=0;j<64;j++)CI.MT[k+i][j]=c[i],c[i]=x(c[i]);}
 extern int DELF;                        // DELF: family left out (tests), -1 none
void circ_init(const u64*mu); // mu = G(hm; pid), 24 lanes; builds CI, tests it
void pubs(const Stm*,u64(*w)[2]);                       // the npub public words
void fill(const Stm*,const Wit*,Ports*);                // writes RW and the ports, for any witness, true or false
int chk(const Stm*,const Ports*,std::vector<int>*bad);  // all equations on the bits of RW; number of false ones, their families
int chkq(const Stm*,const Ports*);                      // after fill: the tests only
static inline u64 dg3(u64 x){u64 r=0; for(int i=0;i<12;i+=2,x/=3)r|=x%3<<i; return r;} static inline u64 xd_(u64 x){return FA==3?dg3(x):x;}
static inline void pword(const Stm*s,u32 k,u64*o){const u64*r=s->R[k/PN_]; u32 w=k%PN_; for(int j=0;j<8;j++)o[j]=!w?r[j]^CI.Rs[j]:w<2?(j?0:r[8]^CI.Rs[8]):w-2>=r[9]?(FA>1?j==7:CI.Rs[j]^CI.Rs[10+j]):j<EN_?r[10+EN_*(w-2)+j]^CI.Rs[10+j]:0;} // public word k of LocP
static inline int rcix(int h,int i,int s,int j){return (h<H24?12*(i&1):12)+3*s+j;}
