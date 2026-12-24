// circuit.h: interface of the toy build; n = 2
#pragma once
#include <stdint.h>
#include <stddef.h>
#include <vector>
typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;
#include "nodes.h"
#ifndef KS
#define KS 64
#endif
#if WD<26||WD>63||OM<32||OM>61||(SALT|KR)>1||LK>2
#error flags (config.sh)
#endif
#ifndef FA
#define FA 0
#define NW_ 32
#define TN_ 11
#endif
#ifndef FL_
#define FL_ 12
#endif
#if FA&&(FL_>(FA>1?12:28)||FA==2||SALT||TN_>447||NW_!=(FA!=3?32:NW_>42?43:NW_>40?42:40))
#error files
#endif
constexpr int XW_=NW_>42?21:16,XM_=(1<<XW_)-1,CL=NW_/8,EL=(NW_+7)/8,EN_=FA>1?EL:8,RP_=FA>1?2:1,DB_=RP_*FL_,RL=FA?10+EN_*TN_+8*(FA>1):8,XI_=FA==3?12:9,PN_=FA?TN_+2:1,PR_=FL_+4,RG_=FA?PR_-1:31; // lanes a child, an entry, a file's record (9 of state, N_f, entries); public words a file; glue place of input 0
#ifndef SG_
#define SG_ 0
#define FK 22
#endif
#ifndef RTE
#define RTE 0
#elif RTE&&(RTE>1||SG_||!FA)
#error route
#endif
#define GM_ (SG_==2||RTE)
#ifndef ZF
#define ZF 0
#endif
#ifndef SV_
#define SV_ 16
#endif
constexpr int NLY=13,LYB=SG_>2?1350:(SG_==2?64:68)*SV_+80,SGL=SG_>2?(80+162*FK+LYB*NLY)/8:SG_?(16+16*SG_*SG_+(SV_+128)*FK+LYB*NLY)/16*2:2136,CTL=ZF?4:SGL,VKB=SG_>2?50:SG_?48:32,VKL=SG_>2?8:SG_?6:4,HB=SG_?SG_&1:12-3*RTE,H24=SG_?0:HB+1,NLA=SG_?1792:1152,XS_=FA||SG_; // lanes of signature, key; block of the cell; blocks with 24-round places
constexpr int LD=LK>1?-8:LK?4:VKL-4,BETA=HB+1+(FA>1?1:2)*KS/64,NGR=128*BETA,NPW=72-4*ZF+CTL/2+LD/2; // blocks, groups, port words of 16 B
static_assert(SGL%2==0,"sig");
#define PAD(t,w) ((u64)(w)|(u64)(t)<<51|0x9FULL<<56)
struct Read{u32 lv,gap,dir,pad; u64 key[16],sib[FA?FL_:28][FA>1?16:8];};
struct Inp{u32 re,j,b,pad; u64 v,dir,bl[4],nk[4],rcm[4],s[4],a0[4],wr[4],sib[39][8]; Read r[KS];};
struct Wit{u64 vk[VKL],uw[8],sig[SGL],k[4],nu[4],th[4],w,cap,lmax,ka[2][8],vo[2],ke[4]; Inp in[2];}; // index 0 = change; vo[0] = w - fee
struct Ports{u64 y0[2][8],y1[2][8],B[8],nu[4],wr[2*!ZF][4],ct[CTL],tg[8],ce[83+LD],z;}; // z = 0
struct Stm{u32 n,K,e,p,l,pad; u64 fee,vpos,vneg,pid[4],m[4],a[4],idw[4],id[4],nx[4],nr[4],nf[2][2][4],cm[2][8],rt[8],zid[4],sl[8],R[KS][RL];}; // nf[d][i]; cm zero-filled; R = R* from e on
constexpr size_t SH=sizeof(Stm)-8*KS*RL; // the statement's head
// rows: RW[group][lane][strip], group = (4h+s)*32+i, lanes 0-24, 25 = auxiliary (bits 0-15 never read, 16 the word, 62 = s2, 63 = s1); bit address in a row = 64*lane+z
extern u64 (*RW)[26][64];
#define GR(h,i,s) ((4*(h)+(s))*32+(i))
enum{cC,cF,cL,cX,cR,cW,NCLS}; // at most 8
enum{yLF=0,yX=4,yIa=8,yIb,yIc,yI24,yMX,yM2,yQ,yOa,yOb,yOc,yOd,yOe,yOf,yOg,yAN,yMN,ySL,yON,yOS,yG0=GM_?26:32,NSY=GM_?28:SV_>16?27:XS_?26:23};
struct Term{u8 cl,i,s,y,to,pl,sh; u16 fam;};          // symbol y of row (i,s) times 2^sh into plane pl of place to (any place; i or i+1 is the fast path); LF_g, X_g fixed: inner 3s'+g / 9.s', halves 10+g / 9.3
enum{pCOPY,pBC,pPRE}; // dst+j ^= src+j | src | xor of src..src+j-1
struct Piece{u16 src,dst,len,mode;}; typedef std::vector<Piece> Pat;
struct Loc{u8 cl,i,s,to,pl; u16 pat,fam;};              // dst = 64*u+z < 512; to = any place
struct LocC{u8 cl,to,pl; u16 fam; u64 w[8];};           // constant side
struct LocP{u8 h,a,i,s,to,pl; u16 bit; u32 f; u16 fam;};          // row bit times (R_f + R*), 8 lanes
struct End{u32 e; u8 h,a,i,s; u16 pat; u8 byp;};        // dst < 128; byp = 1: times p
struct Om{u32 e; u8 h,i,s,q;};                       // row bit 1616 of strip a < 16 into bit 16*q+a of equation e
enum{rCONST,rPUB,rPORT}; struct Rhs{u32 e; u16 kind,idx; u64 w[2];};
struct Circ{u8 cls[BETA][64]; std::vector<Pat> lp,xp; std::vector<Term> T; std::vector<Loc> L; std::vector<LocC> C; std::vector<LocP> P; std::vector<End> E; std::vector<Rhs> R; std::vector<u16> efam; std::vector<const char*> fam; u32 ne; int npub; u64 Rs[RL]; std::vector<Om> O;};
extern Circ CI;
void circ_init();                                       // builds CI, tests it
void pubs(const Stm*,u64(*w)[2]);                       // the npub public words
void fill(const Stm*,const Wit*,Ports*);                // writes RW and the ports, for any witness, true or false
int chk(const Stm*,const Ports*,std::vector<int>*bad);  // all equations on the bits of RW; number of false ones, their families
int chkq(const Stm*,const Ports*);                      // after fill: the tests only
static inline u64 dg3(u64 x){u64 r=0; for(int i=0;i<12;i+=2,x/=3)r|=x%3<<i; return r;} static inline u64 xd_(u64 x){return FA==3?dg3(x):x;}
static inline void pword(const Stm*s,u32 k,u64*o){const u64*r=s->R[k/PN_]; u32 w=k%PN_; for(int j=0;j<8;j++)o[j]=!w?r[j]^CI.Rs[j]:w<2?(j?0:r[8]^CI.Rs[8]):w-2>=r[9]?(FA>1?j==7:CI.Rs[j]^CI.Rs[10+j]):j<EN_?r[10+EN_*(w-2)+j]^CI.Rs[10+j]:0;} // public word k of LocP
// index of a Keccak round constant: 24 rounds (SHAKE256) in the blocks below H24, elsewhere the last 12 (TurboSHAKE256)
static inline int rcix(int h,int i,int s,int j){return (h<H24?12*(i&1):12)+3*s+j;}
