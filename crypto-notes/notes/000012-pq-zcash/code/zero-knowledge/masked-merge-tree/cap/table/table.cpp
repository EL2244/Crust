// table.cpp: see table.h. One translation unit, because the group proof's kernels and the node's share names.
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <immintrin.h>
// The engine's assertions describe the group proof (20 masked entries, its ports and its grinding bits). Those that apply are repeated below.
#define static_assert(...)
#include "commit.h"
#undef static_assert
#include "../table.h"
static_assert(TH_*MU8>=TQ&&TH_==MASKED&&TQ==OPENED&&KK==4*ROW&&MD==RESIDUE&&ZL-KD*MU8==RESPONSE,"row, sample and masks");
static_assert(2*MD+TQ<=KK&&KK+MD+128*MU8<=N0+2&&8*NB<256&&N0B==1&&RP==2&&NDG<=128*BETA&&TQ<=ROW-128,"sizes");
Circ CI;
constexpr size_t HEAD=PZ0,CELLS=2*NDG,TAIL=8*XS+64*LV,COLUMN=HEAD+CELLS+TAIL;
static K kin(K a){K r=a; for(int k=1;k<64;k=2*k+1){K t=r; for(int i=0;i<k;i++)t=sm(t,t); t=sm(t,r); r=sm(sm(t,t),a);} return sm(r,r);}
static KV XH[28]; static K th,xi,SW[WIDE_MASKS]; static int xq[TQ]; static u8*OPN;

void table_init(TableSizes*s){commit_init(); *s={NDG,COLUMN,TQ*COLUMN+(NST-TQ)*64,CLC}; OPN=(u8*)big(TQ*CS+64*64+4096);}
static void data_map(){for(int s=0;s<128*BETA;s++)GMP[s]=std::min(s,NDG);}
static void weight_map(){for(int s=0;s<128*BETA;s++)GMP[s]=s>=2&&s<NDG?s-2:NGR;}

void table_entries(const void*lanes,void*entries){auto*l=(const KV*)lanes; K*e=(K*)entries,t[64];
 kv2aos(l+25,e); for(int i=0;i<24;i++)kv2aos(l+i,e+64+64*i); kv2aos(l+24,t); memcpy(e+1600,t,16*(64-KD)); memcpy(e+TH_+1,t+64-KD,16*KD);}
void table_lanes(const void*entries,void*lanes){auto*l=(KV*)lanes; const K*e=(const K*)entries; K t[64];
 memcpy(t,e,1024); memset(t+TH_+1,0,16*KD); aos2kv(t,l+25); for(int i=0;i<24;i++)aos2kv(e+64+64*i,l+i);
 memcpy(t,e+1600,16*(64-KD)); memcpy(t+64-KD,e+TH_+1,16*KD); aos2kv(t,l+24);}

void table_commit(void*groups,const void*masks,const uint64_t*tape,uint8_t*subroots){static int ready; if(!ready)ready=1,commit_prover(),E1=(V*)big((NB+2L)*N0*128);
 TH auto*t=(const Xof*)tape; auto W=(const KV(*)[NL])masks; PL=(V*)groups; data_map();
 gout<0>(reg(t,1),SLT,0,4<<19);                                  // a 32-byte salt for each column
 constexpr int FZ=NWI*NL*128+1023&-1024; static V b[FZ/64]; gout<0>(reg(t,5),b,0,FZ);
 gout<0>(reg(t,6),XP[SF],0,NL*1024); gout<0>(reg(t,9),XP[SM],0,8*NL*1024); V one=_mm512_set1_epi8(1);
 for(int e=0;e<NL;e++){int l=(e+25)%NL;                           // phase 0 of the wide rows' polynomials is random
  for(int m=0;m<NWI;m++)XP[SW0+m][e][0]=b[2*(m*NL+e)],XP[SW0+m][e][1]=b[2*(m*NL+e)+1];
  for(int p=0;p<16*WIDE_MASKS;p++)XP[SW0+p/(WP/8)][e][2+p%(WP/8)]=W[p>>4][l].p[p&15];
  XP[SW0][e][2]=_mm512_andnot_si512(one,XP[SW0][e][2]);           // N_0 has a polynomial of its own
  XP[SF][e][WP/8]=_mm512_ternarylogic_epi64(one,W[0][l].p[0],XP[SF][e][WP/8],0xca);}
 coefs(); commit(); memcpy(subroots,TR+(NLF>>LV),64*NST);}
int table_plain(int late,const uint64_t*coin){TH return plain(late,(const Xof*)coin);}
int table_residue(const uint64_t*coin,uint8_t*y){n1((const Xof*)coin); return ycomb(y);}

static int late_coins(const Xof*c,const TablePoint*p){K w[4]; CF_=0; gblk(c,1,w); xi=w[0]; th=coinr(c,-1,1); if(!p)return !CF_;
 awords(c); xall(th,28,XH); if(!theta(XH))return 0; const K*r=(const K*)p->r; SW[0]=*(const K*)p->mask; SW[1]=xi;
 for(int i=0;i<3;i++)for(int e=1;e<6;e++)SW[1+5*i+e]=sm(e>1?SW[5*i+e]:xi,r[i]); weight_map(); return !CF_;}
int table_coins(const uint64_t*c){return late_coins((const Xof*)c,0);}
static void wide_cell(const TablePoint*p,V*d){TH memset(RWS,0,sizeof RWS); for(int h=0;h<2;h++){KV y[2]; ksc(ZK+h,*(const K*)p->wide,y); k0(y+1); mrow(y,RWS+32*h);} mflush(d,1);}
int table_response(const uint64_t*coin,const TablePoint*p,uint8_t*z){if(!late_coins((const Xof*)coin,p))return 1; KV la; aos2kv((const K*)p->la,&la);
 mult0(SW,XH,MC); mults(&la,(const K*)p->lb,(const K*)p->lc); wide_cell(p,PW); V*d=MC+2048L*N0B; for(int i=0;i<1024;i++)d[i]=vx(d[i],PW[i]);
 static u8 o[2*ZL]; int bad=zcomb(o); memcpy(z,o,2*RESPONSE); return bad;}
static void wire(u8*w,int in){for(int q=0;q<TQ;q++){u8*c=OPN+CS*q; size_t at[3]={0,C0,cof(NB)},n[3]={HEAD,CELLS,TAIL}; for(int i=0;i<3;i++,w+=n[i-1])if(in)memcpy(c+at[i],w,n[i]); else memcpy(w,c+at[i],n[i]);}
 if(in)memcpy(OPN+CS*TQ,w,64*(NST-TQ)); else memcpy(w,OPN+CS*TQ,64*(NST-TQ));}
void table_open(const uint64_t*coin,uint8_t*opening){posn((const Xof*)coin,xq); opens(xq,OPN-oC); wire(opening,0);}

static u32 evaluate(const V*c,int n,int x){V*t=PW; for(int k=7;k>=0;k--){int h=1<<k,e=n-h; if(e<=0)continue; BM b=bm(WB[x>>(6+k)]);
  for(int i=0;i<2*e;i+=2){V l=c[i],g=c[i+1]; bma(c[i+2*h],c[i+2*h+1],b,l,g); t[i]=l;t[i+1]=g;} if(c!=t)for(int i=2*e;i<2*h;i++)t[i]=c[i]; c=t; n=h;}
 u16 u[64]; p2u(t,u,64); for(int k=5;k>=0;k--)for(int i=0;i<(1<<k);i++)u[i]^=b16(u[i+(1<<k)],WB[x>>k]); return u[0];}
static void climb(V*top){const int*x=xq; for(int q0=0;q0<TQ;q0+=8){V s[25],a[8],b[8],lf[8],e[16]; const u8*p=OPN+CS*q0; auto cl=[&](int i){return std::min(i,TQ-1-q0);}; u64 sa[4][8];
  for(int i=0;i<8;i++){const u8*c=p+CS*cl(i); HIX[i]=lpos(x[q0+cl(i)]); for(int j=0;j<4;j++)memcpy(sa[j]+i,j<2?c+8*j:c+cof(NB)+8*(j-2),8);}
  for(int k=0;k<NB;k++){for(int i=0;i<8;i++)a[i]=ldc(p+CS*cl(i),k,0),b[i]=ldc(p+CS*cl(i),k,1); hct(a,b,s,k,lf,*sa,8);}
  p+=cof(NB)+8*XS; for(int d=0;d<LV;d++){for(int i=0;i<8;i++){int t=lpos(x[q0+cl(i)])>>d&1; e[2*i+t]=lf[i]; e[2*i+1-t]=VL(p+CS*cl(i)+64*d);} hnode(e,d+1,lf);}
  for(int i=0;i<8;i++)top[x[q0+cl(i)]/SWD]=lf[cl(i)];} rest(x,OPN-oC,top,1);}
static void point_weights(const TablePoint*p,const u8*y){TH KV la; aos2kv((const K*)p->la,&la); rwhole(&la,(const K*)p->lb,(const K*)p->lc,SW,XH,xq); static V ac[2*TP]; wide_cell(p,PW); ev1k<0>(PW,ac,xq);
 for(int q=0;q<TQ;q++)for(int h=0;h<2;h++)RQ[q][N0B][h]=vx(RQ[q][N0B][h],ac[2*q+h]); nwhole(xq,y);}
int table_weights(const uint64_t*sample,const uint64_t*late,const uint64_t*points,const TablePoint*p,TableWeights*o){memset(o,0,sizeof*o); if(!late_coins((const Xof*)late,p))return 1; n1((const Xof*)sample); posn((const Xof*)points,xq); point_weights(p,0);
 memcpy(o->theta,&th,16); memcpy(o->xi,&xi,16); for(int q=0;q<TQ;q++){o->point[q]=xq[q]; auto r=[&](int i){u8*a=(u8*)RQ[q][i/64]+i%64; return u16(*a|a[64]<<8);}; u16 m=r(SM); auto low=[&](K w,int j){return b16(m,_mm_cvtsi128_si32(sm(w,kap(2*j))));};
  for(int j=0;j<8;j++)o->residue[q][j]=low(BQ[q],j); for(int i=0;i<64+NDG;i++)o->column[q][i]=r(i)^low(kget(WQ[q]+i/512,i/8%64),i%8);} return NR0;}
void table_positions(int*data,int*weight){data_map(); memcpy(data,GMP,4*NDG); weight_map(); memcpy(weight,GMP,4*NDG);}
int table_check(const uint64_t*sample,const uint64_t*late,const uint64_t*points,const TablePoint*p,const uint8_t*y,const void*v,const void*v0,int n0,const uint8_t*z,const uint8_t*opening,uint8_t*subroots){TH
 if(!late_coins((const Xof*)late,p))return 1; n1((const Xof*)sample); posn((const Xof*)points,xq); memset(OPN,0,TQ*CS); wire((u8*)opening,1);
 static V top[64],zp[ZL/32]; climb(top); memcpy(subroots,top,64*NST); int bad=0;
 static u16 zs[ZL]; memcpy(zs,z,2*RESPONSE); static K e[28*64]; KV a,t; k0(&a);   // rd(z)(theta) = (v + xi v0)(theta)
 for(int l=0;l<28;l++){u64 k=0; for(int i=0;i<64;i++)k|=(u64)(zs[MU8*(64*l+i)+MU8-1]&1)<<i; mx(&a,k,XH+l);}
 memset(e,0,sizeof e); memcpy(e,v,16*ROW); for(int i=0;i<n0;i++)e[i]=kx(e[i],sm(xi,_mm_loadu_si128((const K*)v0+i))); for(int l=0;l<26;l++)aos2kv(e+64*l,&t),kma(&t,XH+l,&a); bad|=!kz(hs(&a))<<1;
 point_weights(p,y); bad|=NR0; u2p(zs,zp,ZL,ZL/64);
 for(int q=0;q<TQ;q++){V s[16]={}; const u8*c=OPN+CS*q; for(int k=0;k<NB;k++){V u=ldc(c,k,0),w=ldc(c,k,1); vmul(_mm512_permutex2var_epi8(u,DE0,w),_mm512_permutex2var_epi8(u,DE1,w),RQ[q][k][0],RQ[q][k][1],s[0],s[1]);}
  u8*m=(u8*)RQ[q][kM]+uM; u16 got=_mm_cvtsi128_si32(l4(h16(s)))^b16(*m|m[64]<<8,_mm_cvtsi128_si32(omq(c,q))); bad|=(got!=evaluate(zp,ZL/64,xq[q]))<<2;}
 return bad;}
