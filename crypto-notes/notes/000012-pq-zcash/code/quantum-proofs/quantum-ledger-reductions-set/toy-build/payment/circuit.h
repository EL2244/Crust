// circuit.h: interface of the toy build; n = 2
#pragma once
#include <stdint.h>
#include <vector>
typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;
#ifndef KS
#define KS 64
#endif
#if RT!=1&&RT!=2
#error RT: 1 key, 2 pins
#elif WD<49||WD>63||OM<57||OM>61||(LK|KR)>2-RT
#error flags (config.sh)
#endif
constexpr int LD=-8*LK,BETA=13+2*KS/64,NGR=128*BETA,NPW=1140+LD/2; // blocks, groups, port words of 16 B
#define PAD(t,w) ((u64)(w)|(u64)(t)<<51|0x9FULL<<56)
struct Read{u32 lv,gap,dir,pad; u64 key[16],sib[28][8];};
struct Inp{u32 re,j,b,pad; u64 v,dir,bl[4],nk[4],rcm[4],s[4],a0[4],wr[4],sib[39][8]; Read r[KS];};
#if RT==1
struct Wit{u64 vk[4],uw[8],sig[2136],k[4],nu[4],th[4],w,cap,lmax,ow[2][8],vo[2],ke[4]; Inp in[2];}; // index 0 = change; vo[0] = w - fee
struct Ports{u64 y0[2][8],y1[2][8],B[8],nu[4],wr[2][4],ct[2136],tg[8],ce[83+LD],z;}; // z = 0
#else
struct Wit{u64 vk[4],uw[8],sig[2136],k[4],nu[4],th[4],w,cap,lmax,ow[2][26],rv[2][4],vo[2]; Inp in[2];}; // ow only fills ports
struct Ports{u64 y0[2][8],y1[2][8],B[28]; struct{u64 ow[26],tv[9],vx;}out[2]; u64 nu[4],wr[2][4],ct[2136];};
#endif
struct Stm{u32 n,K,e,p,l,pad; u64 fee,vpos,vneg,pid[4],m[4],a[4],idw[4],id[4],nx[4],nr[4],nf[2][2][4],cm[2][8],rt[8],zid[4],R[KS][8];}; // nf[d][i]; cm zero-filled; R = R* from e on
// rows: RW[group][lane][strip], group = (4h+s)*32+i, lanes 0-24, 25 = auxiliary (bits 0-15 never read, 16 the word, 62 = s2, 63 = s1); bit address in a row = 64*lane+z
extern u64 (*RW)[26][64];
#define GR(h,i,s) ((4*(h)+(s))*32+(i))
enum{cC,cF,cL,cX,cR,cW,NCLS}; // at most 8
enum{yLF=0,yX=4,yIa=8,yIb,yIc,yI24,yMX,yM2,yQ,yOa,yOb,yOc,yOd,yOe,yOf,yOg,yAN,NSY}; // 23
struct Term{u8 cl,i,s,y,to,pl,sh; u16 fam;};          // symbol y of row (i,s) times 2^sh into plane pl of place to (any place; i or i+1 is the fast path); LF_g, X_g fixed: inner 3s'+g / 9.s', halves 10+g / 9.3
enum{pCOPY,pBC,pPRE,pMUL=4}; // 3: aligned copy, inside records/derive.c; pMUL+k, k < 16, cross patterns only: lane src/64 times mu[k] in GF(2^64) into dst = 0 or 64, len 64
                                  // dst+j ^= src+j | src | xor of src..src+j-1
struct Piece{u16 src,dst,len,mode;}; typedef std::vector<Piece> Pat;
struct Loc{u8 cl,i,s,to,pl; u16 pat,fam;};              // dst = 64*u+z < 512; to = any place
struct LocC{u8 cl,to,pl; u16 fam; u64 w[8];};           // constant side
struct LocP{u8 h,a,i,s,to,pl; u16 bit,f,fam;};          // row bit times (R_f + R*), 8 lanes
struct End{u32 e; u8 h,a,i,s; u16 pat; u8 byp;};        // dst < 128; byp = 1: times p
struct Om{u32 e; u8 h,i,s,q;};                       // row bit 1616 of strip a < 16 into bit 16*q+a of equation e
enum{rCONST,rPUB,rPORT}; struct Rhs{u32 e; u16 kind,idx; u64 w[2];};
struct Circ{u8 cls[BETA][64]; std::vector<Pat> lp,xp; std::vector<Term> T; std::vector<Loc> L; std::vector<LocC> C; std::vector<LocP> P; std::vector<End> E; std::vector<Rhs> R; std::vector<u16> efam; std::vector<const char*> fam; u32 ne; int npub; u64 Rs[8]; std::vector<Om> O; u64 mu[16];};
extern Circ CI; extern int DELF;                        // DELF: family left out (tests), -1 none
void circ_init(const u64*mu); // mu = G(mx; pid | 00), 16 lanes (RT 1: ignored, CI.mu = 0)
                                      // builds CI, tests it
void pubs(const Stm*,u64(*w)[2]);                       // the npub public words
void fill(const Stm*,const Wit*,Ports*);                // writes RW and the ports, for any witness, true or false
int chk(const Stm*,const Ports*,std::vector<int>*bad);  // all equations on the bits of RW; number of false ones, their families
int chkq(const Stm*,const Ports*);                      // after fill: the tests only
static inline int rcix(int h,int i,int s,int j){return (h<13?12*(i&1):12)+3*s+j;}
