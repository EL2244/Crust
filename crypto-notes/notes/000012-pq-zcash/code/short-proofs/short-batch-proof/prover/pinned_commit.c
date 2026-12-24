// The outer commitment, with its pin (Section D, steps 1 and 5 to 7). Rows hold GF(2^16) symbols, one per call; the tree uses keyed BLAKE3 as G.
#include "params.h"
#include "blake3.h"
#undef MR
#include <math.h>
#ifndef LAM
#define LAM 113
#endif
#ifndef PGQ
#define PGQ 22
#endif
#ifndef PNB
#ifdef HID
#define PNB 64
#else
#define PNB (LAM<115?28:32)
#endif
#endif
#ifndef PG1 // ground bits at the pin coin
#define PG1 0
#endif
#define GB(g) ((g)?(g)|64:0) // bit 6 keeps a small grind
#ifndef PS
#define PS 2
#endif
#ifndef PNS
#define PNS 0
#endif
#ifdef HID // tree under h, long messages and openings hidden in the next level
#define DOFF 8
#include "outer.h"
void ob3_hash(const u64*,int,int,u64*,int),ob3_pub(int,const u64*),ob3_link(int,int,int),ob3_term(int,int,const F*,int),ob3_byte(int,const F*,int),ob3_close(F); int ob3_msg(const u64*,int,int,u64*),ob3_hide(Tr*,const void*,int),ob3_last(int),ob3_node(const u64*,const u64*,int,int,u64*);
#define COST (25.*(t*(LB_/136+1)+8*t/17+2*PS*(k_+r)/136+(2*k_+(14<<m))/136+(2*k_>>m)/17+4)+16*(t*(16-z)-y)+60*m)
#else
#define COST (1.*t*LB_+PNB*(t*(16-z)-y)+2*PS*(k_+r)+2*k_+(14<<m)+16*(k_>>m)+32*(m+32-__builtin_clz(LB_/2-1)))
#endif
#define UN _Pragma("GCC unroll 16")
#define AF(x,m) _mm512_gf2p8affine_epi64_epi8(x,m,0)
#define GMU _mm512_gf2p8mul_epi8
#define BQ _mm512_set1_epi64
#define BF _mm512_broadcast_i32x4
#define ZV _mm512_setzero_si512()
#define CL _mm512_clmulepi64_epi128
#define NI static __attribute__((noinline))
enum{NP=65536,MW=16,MR=64*MW};
static int LJ,LK,NSL,kk,LF,LE,NT_,k_,NB_,NLN,W_,ml,R_,LR,rho,LZ,lmu,tq,sa,sx,As,gz,gg,LB_; static short lb[1664],ll[1664]; static u32 msk[64],KL[8],KN[8];
static u16 OM[NP]; static u64(*TM)[4]; static F BK[2][256],TB_[16],TD[16]; static u8 CC; static V*CO,*EV,*BU,*ZP,PM; static u8*ND; static u16 G_[PS][8192],Z_[8192]; static u8 RT[64]; static int gid;
double pp_tm[12],pp_bits[4]; int pp_cheat,pp_tcut; void(*pp_hook)(int,void*,void*),(*pp_zh)();
AI F bk(u16 a){return fx(BK[0][a&255],BK[1][a>>8]);}
AI u16 bm(u16 a,u16 b){u8 p=GM[a&255][b&255],q=GM[a>>8][b>>8],m=GM[(a^a>>8)&255][(b^b>>8)&255]; return (p^GM[CC][q])|(m^p)<<8;}
static void eqt(const F*r,int n,F*o){o[0]=F1; for(int t=0;t<n;t++)for(long i=(1L<<t)-1;i>=0;i--){F x=fm(o[i],r[t]); o[2*i]=fx(o[i],x); o[2*i+1]=x;}}
static void eql(const F*r,int n,F*o){o[0]=F1; for(int t=0;t<n;t++)for(long i=0;i<1L<<t;i++){F x=fm(o[i],r[t]); o[i]=fx(o[i],x); o[i+(1L<<t)]=x;}}
static double lC(double n,double k){return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2);}
static double qb(int A,int t){int a=31-__builtin_clz(t),y=2*(t-(1<<a)),x=t-y; double e=1.*A/t; return -(x*log2(e/(NP>>a))+y*log2(e/(NP>>(a+1))));}
// slot s<16W of the leaf: register 2w+h, qword i. lane list index, -1 = absent
AI int slot(int w,int h,int i,int s){int n=w<W_-1?8:ml; if(i>=n)return -1; int j=(16*w+h*n+i)*NSL+s; return j<NT_?j:-1;}
double pp_cost; // bytes of the commitment and its opening
void pp_init(int lj,int lk,const u32*mask){f_init(); LJ=lj;LK=lk;NB_=1<<(lj-lk); NT_=0; for(int b=0;b<NB_;b++){msk[b]=mask[b]; for(int l=0;l<25;l++)if(mask[b]>>l&1)lb[NT_]=b,ll[NT_++]=l;}
 b3(KL,32,"short pp leaf",13); b3(KN,32,"short pp node",13);
 double best=1e18; for(int ns=PNS?PNS:1;ns<=(PNS?PNS:16)&&(k_=ns<<lk)<=4096;ns++)if((LB_=((NT_+ns-1)/ns+1)/2*16)<=128*MW)for(int m=3;m<=6&&(8<<m)<=k_&&m+1<=lk;m++)for(int p=k_/8;p<=k_*3/4;p+=2){int r=p-1,A=k_+2*r+1,lo=A,hi=NP; double need=lC(NP,A)-16.*PS*p+LAM-PG1; if(lC(hi-p,k_+r)<need)continue; while(lo<hi){int x=(lo+hi)/2; if(lC(x-p,k_+r)>=need)hi=x; else lo=x+1;}
  int a=(lo>k_+r+(7<<m)?lo:k_+r+(7<<m))-1,t=8; while(t<200&&qb(a,t)+PGQ<LAM)t++; int z=31-__builtin_clz(t),y=2*(t-(1<<z)); double B=COST;
  if(B<best){best=B;NSL=ns;rho=p;lmu=m;tq=t;As=a;pp_bits[0]=LAM+lC(lo-p,k_+r)-need;pp_bits[3]=qb(a,t)+PGQ;}}
 pp_cost=best; kk=NSL<<lk; for(LF=4;1<<LF<kk;LF++); k_=1<<LF; LE=LF+(kk+rho>k_||kk+(7<<lmu)>k_); NLN=(NT_+NSL-1)/NSL; W_=(NLN+15)/16; ml=(NLN-16*(W_-1)+1)/2; R_=64*(W_-1)+8*ml; LB_=2*R_; for(LR=1;1<<LR<R_;LR++);
 if(pp_tcut)tq=pp_tcut,pp_bits[3]=qb(As,tq); sa=31-__builtin_clz(tq); sx=tq-2*(tq-(1<<sa)); for(LZ=3;1<<LZ<rho;LZ++); double e=128-log2(rho+(kk>>lmu)+1.); gz=e<LAM?ceil(LAM-e):0; pp_bits[2]=e+gz; gg=LAM>124?4:0; pp_bits[1]=128-log2(15)+gg;
 F col[128],inv[128]; static LM co; for(int i=0;i<128;i++){F x=IO[1<<(i&7)]; if(i&8)x=fm(x,CB[8]); if(i<16)TB_[i]=x; col[i]=fm(x,uf((u128)1<<(i>>4)));} if(!lm_inv(col,inv))abort(); lm_make(&co,inv); CC=W8[128];
 for(int h=0;h<2;h++)for(int a=0;a<256;a++)BK[h][a]=h?fm(IO[a],CB[8]):IO[a]; for(int x=0;x<NP;x++)OM[x]=x&(x-1)?OM[x&(x-1)]^OM[x&-x]:fu(lm_ap(&co,WF[x]));
 {u16 tr=0; for(int b=0;b<16;b++){u16 x=1<<b,s=0; for(int j=0;j<16;j++)s^=x,x=bm(x,x); tr|=s<<b;} for(int a=1;a<NP;a++){u16 v=0; for(int b=0;b<16;b++)v|=__builtin_parity(bm(a,1<<b)&tr)<<b; if(!(v&(v-1)))TD[__builtin_ctz(v)]=bk(a);}}
 if(!TM){TM=big(32*NP/2); CO=big(128L*MW*4096);EV=big(256L*MW*4096);BU=big(128L*MW*4096);ZP=big(128L*PS*MW*4096);ND=big(128L*NP+4096);} for(int x=0;x<NP;x+=2){u8 a=OM[x],b=OM[x]>>8; TM[x/2][0]=MM[a];TM[x/2][1]=MM[GM[CC][b]];TM[x/2][2]=MM[b];TM[x/2][3]=MM[a^b];}
 for(int i=0;i<64;i++)((u8*)&PM)[i]=i%8*8+i/8;}
// ---- core: slabs V[point][2] of 64 rows
#define BT(i,j,t) {a[i]=vx3(a[i],AF(a[j],BQ((t)[0])),AF(b[j],BQ((t)[1])));b[i]=vx3(b[i],AF(a[j],BQ((t)[2])),AF(b[j],BQ((t)[3])));a[j]=vx(a[j],a[i]);b[j]=vx(b[j],b[i]);}
#define BS(i,j,t) {a[i]=vx(a[i],AF(a[j],BQ((t)[0])));b[i]=vx(b[i],AF(b[j],BQ((t)[0])));a[j]=vx(a[j],a[i]);b[j]=vx(b[j],b[i]);}
#define R8(B) UN for(int i=0;i<4;i++)B(i,i+4,TM[n]) UN for(int h=0;h<2;h++)UN for(int i=0;i<2;i++)B(4*h+i,4*h+i+2,TM[2*n+h]) UN for(int h=0;h<4;h++)B(2*h,2*h+1,TM[4*n+h])
// values at base..base+2^m-1 of the coefficients s (may equal p)
static void sfft(V*p,const V*s,int m,u32 base){if(!m){p[0]=s[0];p[1]=s[1];return;} u32 n=base>>m;
 if(m%3==0){long c=2L<<(m-3); if(n<32)for(long j=0;j<c;j+=2){V a[8],b[8]; UN for(int i=0;i<8;i++)a[i]=s[j+i*c],b[i]=s[j+i*c+1]; R8(BS) UN for(int i=0;i<8;i++)p[j+i*c]=a[i],p[j+i*c+1]=b[i];}
  else for(long j=0;j<c;j+=2){V a[8],b[8]; UN for(int i=0;i<8;i++)a[i]=s[j+i*c],b[i]=s[j+i*c+1]; R8(BT) UN for(int i=0;i<8;i++)p[j+i*c]=a[i],p[j+i*c+1]=b[i];}
  if(m>3)for(int i=0;i<8;i++)sfft(p+i*c,p+i*c,m-3,base+(i<<(m-3)));}
 else if(m%3==2){long c=2L<<(m-2); for(long j=0;j<c;j+=2){V a[4],b[4]; UN for(int i=0;i<4;i++)a[i]=s[j+i*c],b[i]=s[j+i*c+1]; if(n<64){BS(0,2,TM[n])BS(1,3,TM[n])BS(0,1,TM[2*n])BS(2,3,TM[2*n+1])}else{BT(0,2,TM[n])BT(1,3,TM[n])BT(0,1,TM[2*n])BT(2,3,TM[2*n+1])} UN for(int i=0;i<4;i++)p[j+i*c]=a[i],p[j+i*c+1]=b[i];}
  if(m>2)for(int i=0;i<4;i++)sfft(p+i*c,p+i*c,m-2,base+(i<<(m-2)));}
 else{long c=2L<<(m-1); for(long j=0;j<c;j+=2){V a[2]={s[j],s[j+c]},b[2]={s[j+1],s[j+c+1]}; BT(0,1,TM[n]) p[j]=a[0];p[j+1]=b[0];p[j+c]=a[1];p[j+c+1]=b[1];} if(m>1)for(int i=0;i<2;i++)sfft(p+i*c,p+i*c,m-1,base+(i<<(m-1)));}}
// o = value at omega_x of n coefficients
static void sev(const V*s,int n,u32 x,V*o){V*t=BU; for(;n>1;n=(n+1)/2,x>>=1,s=t){u8 a=OM[x],b=OM[x]>>8; V m0=BQ(MM[a]),m1=BQ(MM[GM[CC][b]]),m2=BQ(MM[b]),m3=BQ(MM[a^b]); for(int i=0;i<n/2;i++){V p=s[4*i+2],q=s[4*i+3],u=vx3(s[4*i],AF(p,m0),AF(q,m1)),v=vx3(s[4*i+1],AF(p,m2),AF(q,m3)); t[2*i]=u;t[2*i+1]=v;} if(n&1)t[n-1]=s[2*n-2],t[n]=s[2*n-1];} o[0]=s[0];o[1]=s[1];}
static u16 bev(const u16*s,int n,u32 x){static u16 t[4096]; for(;n>1;n=(n+1)/2,x>>=1,s=t){u16 m=OM[x]; const u8*p=GM[m&255],*q=GM[GM[CC][m>>8]],*r=GM[m>>8],*u=GM[(m^m>>8)&255]; for(int i=0;i<n/2;i++){u16 a=s[2*i+1]; t[i]=s[2*i]^(p[a&255]^q[a>>8])^(r[a&255]^u[a>>8])<<8;} if(n&1)t[n/2]=s[n-1];} return s[0];}
#define PR(c,x,y) {(c)[0]=vx((c)[0],GMU((x)[0],(y)[0]));(c)[1]=vx((c)[1],GMU((x)[1],(y)[1]));(c)[2]=vx((c)[2],GMU(vx((x)[0],(x)[1]),vx((y)[0],(y)[1])));}
AI u16 hs(const V*c){F l=vh(vx(c[0],AF(c[1],BQ(MM[CC])))),h=vh(vx(c[0],c[2])); u64 a=l[0]^l[1],b=h[0]^h[1]; a^=a>>32;b^=b>>32;a^=a>>16;b^=b>>16; return ((a^a>>8)&255)|((b^b<<8)&0xff00);}
static void bifft(u16*a,int m){for(int k=0;k<m;k++)for(int s=0;s<(1<<m);s+=2<<k){u16 m_=OM[s>>k]; const u8*p=GM[m_&255],*q=GM[GM[CC][m_>>8]],*r=GM[m_>>8],*u=GM[(m_^m_>>8)&255]; for(int i=s;i<s+(1<<k);i++){u16 x=a[i+(1<<k)]^=a[i]; a[i]^=(p[x&255]^q[x>>8])^(r[x&255]^u[x>>8])<<8;}}}
// o = coefficients of sum_rows m(s_sh(X)) f(X); m: W slabs of nm<=2^lm coefficients
static void comb(const V*m,int nm,int lm,int sh,u16*o){static V ac[3*8192],t[2*4096],c[2*4096]; memset(ac,0,192<<LE); for(int w=0;w<W_;w++){memcpy(c,m+2L*w*nm,128*nm); memset(c+2*nm,0,128*((1<<lm)-nm)); const V*e=EV+4L*w*k_;
  for(int b=0;b<1<<(LE-sh);b+=1<<lm){sfft(t,c,lm,b); for(int x=b<<sh;x<(b+(1<<lm))<<sh;x++)PR(ac+3*x,t+2*((x>>sh)-b),e+2*x)}} for(int x=0;x<1<<LE;x++)o[x]=hs(ac+3*x); bifft(o,LE);}
AI void pack(V*p){if(ml<8){V a=p[0],b=p[1]; _mm512_storeu_si512((u8*)p+8*ml,b); if(8*ml+64<128)memset((u8*)p+16*ml,0,128-16*ml);}}
static void leafh(const u8*p,u8*o){u32 cv[2][16],m[16]; int nc=LB_>1024,nb=(LB_+63)/64; for(int i=0;i<nb;i++){u32*c=cv[i>>4]; if(!(i&15))memcpy(c,KL,32); int n=i==nb-1?LB_-64*i:64; memset(m,0,64); memcpy(m,p+64*i,n); b3c(c,m,i>>4,n,B3K|(i&15?0:B3S)|(i==nb-1||i==15?B3E:0)|(i==nb-1&&!nc?B3R:0),c);}
 if(nc){memcpy(m,cv[0],32);memcpy(m+8,cv[1],32); b3c(KL,m,0,64,B3K|B3P|B3R,cv[0]);} memcpy(o,cv[0],PNB);}
static void nodeh(const u8*p,u8*o){u32 m[16]={0},c[16]; memcpy(m,p,2*PNB); b3c(KN,m,0,2*PNB,B3K|B3S|B3E|B3R,c); memcpy(o,c,PNB);}
#ifdef SBP // binary up to the root
static void toph(u8*p,u8*o){static u8 h[512*PNB]; u8*b=h+(PNB<<sa); memcpy(b,p,PNB*sx); for(int i=sx;i<1<<sa;i++)nodeh(p+PNB*(2*i-sx),b+PNB*i); for(int i=(1<<sa)-1;i;i--)nodeh(h+2*PNB*i,h+PNB*i); memcpy(o,h+PNB,PNB);}
#else
static void toph(u8*p,u8*o){extern void b3t(void*,size_t,const void*,size_t); p[PNB*tq]=0xA4; b3t(o,32,p,PNB*tq+1);}
#endif
AI u8*nd(int lev,long i){return ND+PNB*(2*NP-(2*NP>>lev)+i);}
AI int sdep(int q){return 16-sa-(q>=sx);} AI u32 sbeg(int q){return q<sx?q<<(16-sa):(q+sx)<<(15-sa);}
void pp_params(u32*o){int h[14]={0x7070,PG1,LJ,LK,NSL,PS,rho,lmu,tq,PGQ,PNB,gz,gg,LAM}; memcpy(o,h,sizeof h);}
static void hdr(Tr*t){u32 h[14]; pp_params(h); tr_pub(t,h,sizeof h); tr_pub(t,msk,4*NB_);}
AI void t8(V*a){V b[8],c[8]; UN for(int i=0;i<8;i+=2){b[i]=_mm512_unpacklo_epi64(a[i],a[i+1]);b[i+1]=_mm512_unpackhi_epi64(a[i],a[i+1]);}
 UN for(int h=0;h<8;h+=4)UN for(int i=0;i<2;i++){c[h+i]=_mm512_shuffle_i64x2(b[h+i],b[h+i+2],0x88);c[h+i+2]=_mm512_shuffle_i64x2(b[h+i],b[h+i+2],0xdd);}
 UN for(int i=0;i<4;i++){a[i]=_mm512_shuffle_i64x2(c[i],c[i+4],0x88);a[i+4]=_mm512_shuffle_i64x2(c[i],c[i+4],0xdd);}}
static void gsend(Tr*t){
#ifdef HID
 static u16 b[PS*8192]; for(int a=0;a<PS;a++)memcpy(b+a*(kk+rho-1),G_[a],2*(kk+rho-1)); gid=ob3_hide(t,b,(PS*(kk+rho-1)+3)/4);
#else
 for(int a=0;a<PS;a++)tr_sendb(t,G_[a],2*(kk+rho-1));
#endif
}
#ifdef HID
#define RB (8*DG)
NI void sp8(const V*m,int nl,int D,V*o){V s[25]; UN for(int l=0;l<25;l++)s[l]=ZV; int i=0; for(;i+17<=nl;i+=17){_Pragma("GCC unroll 17") for(int l=0;l<17;l++)s[l]=vx(s[l],m[i+l]); kp8(s,HR);} for(int l=0;i+l<nl;l++)s[l]=vx(s[l],m[i+l]); s[nl-i]=vx(s[nl-i],BQ(PADW(D))); s[16]=vx(s[16],BQ(1ULL<<63)); kp8(s,HR); UN for(int l=0;l<8;l++)o[l]=s[l];}
static u8 TP[64*256];
static void tree(){V m[16*MW+16]; for(u32 c=0;c<NP;c+=k_){for(int w=0;w<W_;w++){V*b=BU+2L*w*k_; sfft(b,CO+2L*w*k_,LF,c); if(c<1<<LE)memcpy(EV+2L*(2*w*k_+c),b,128*k_);}
  for(int x=0;x<k_;x+=8){for(int i=0;i<2*W_;i++){V*o=m+(i<2*W_-1?8*i:8*i-8+ml),*b=BU+2L*(i/2*k_+x)+i%2; UN for(int e=0;e<8;e++)o[e]=b[2*e]; t8(o);} sp8(m,LB_/8,D_L0,m); t8(m); memcpy(nd(0,c+x),m,512);}}
 for(int l=0;l<16-sa;l++)for(long i=0;i<NP>>(l+1);i+=8){V*h=(V*)nd(l,2*i); UN for(int j=0;j<8;j++)m[j]=h[2*j],m[8+j]=h[2*j+1]; t8(m);t8(m+8); sp8(m,16,D_ND,m); t8(m); memcpy(nd(l+1,i),m,512);}
 for(int q=0;q<tq;q++)memcpy(TP+64*q,nd(sdep(q),sbeg(q)>>sdep(q)),64); ob3_hash((u64*)TP,8*tq,D_TOP,(u64*)RT,-1);}
#else
#define RB PNB
static void tree(){static V cv[2][256*8]; V kl[8],kn[8],m[16],o[16],u[16]; for(int i=0;i<8;i++)kl[i]=_mm512_set1_epi32(KL[i]),kn[i]=_mm512_set1_epi32(KN[i]); int nb=(LB_+63)/64,nc=LB_>1024;
 for(u32 c=0;c<NP;c+=k_){for(int w=0;w<W_;w++){sfft(BU,CO+2L*w*k_,LF,c); if(pp_hook)pp_hook(w,BU,&c); if(c<1<<LE)memcpy(EV+2L*(2*w*k_+c),BU,128*k_); if(w==W_-1)for(int x=0;x<k_;x++)pack(BU+2*x);
   for(int x=0;x<k_;x+=16)for(int i=2*w;i<2*w+2&&i<nb;i++){V*h=cv[i>>4]+x/2; b3t16((u8*)(BU+2*x+(i&1)),128,m); b3c16(i&15?h:kl,m,_mm512_set1_epi32(i>>4),i==nb-1?LB_-64*i:64,B3K|(i&15?0:B3S)|(i==nb-1||i==15?B3E:0)|(i==nb-1&&!nc?B3R:0),h,0);}}
  for(int x=0;x<k_;x+=16){memcpy(o,cv[0]+x/2,512); if(nc){memcpy(o+8,cv[1]+x/2,512); b3c16(kl,o,ZV,64,B3K|B3P|B3R,o,0);} b3t16((u8*)o,64,u); for(int l=0;l<16;l++)memcpy(nd(0,c+x+l),u+l,PNB);}}
 for(int l=0;l<16-sa;l++)for(long i=0;i<NP>>(l+1);i+=16){b3t16(nd(l,2*i),2*PNB,m); for(int j=PNB/2;j<16;j++)m[j]=ZV; b3c16(kn,m,ZV,2*PNB,B3K|B3S|B3E|B3R,o,0); b3t16((u8*)o,64,u); for(int j=0;j<16&&i+j<NP>>(l+1);j++)memcpy(nd(l+1,i+j),u+j,PNB);}
 u8 tp[32*256]; for(int q=0;q<tq;q++)memcpy(tp+PNB*q,nd(sdep(q),sbeg(q)>>sdep(q)),PNB); toph(tp,RT);}
#endif
// commit the slabs CO[w][k][2]
static void commit_core(Tr*t){double t0=now(); tree(); hdr(t); tr_sendb(t,RT,RB); double t1=now(); pp_tm[1]=t1-t0;
 tr_xof(t,GB(PG1),(F*)ZP,8L*PS*W_*rho); if(pp_zh)pp_zh(); for(int a=0;a<PS;a++){comb(ZP+2L*a*W_*rho,rho,LZ,0,G_[a]); if(pp_hook)pp_hook(100+a,G_[a],0);} gsend(t); pp_tm[2]=now()-t1;}
int pp_vcommit(Tr*t){hdr(t); tr_sendb(t,RT,RB); tr_xof(t,GB(PG1),(F*)ZP,8L*PS*W_*rho); if(pp_zh)pp_zh(); gsend(t); return !t->bad;}
#define LN_(j,x) OI[((((long)lb[j]<<LK)+(x))>>3)*25+ll[j]]
void pp_commit(Tr*t,const V*OI){double t0=now(); for(int w=0;w<W_;w++)for(int h=0;h<2;h++)for(int x=0;x<k_;x+=8){V a[8]; for(int i=0;i<8;i++){int j=x<kk?slot(w,h,i,x>>LK):-1; a[i]=j<0?ZV:LN_(j,x&((1<<LK)-1));} t8(a); for(int i=0;i<8;i++)CO[2L*(w*k_+x+i)+h]=a[i];} pp_tm[0]=now()-t0; commit_core(t);}
#define MAC(c,x,y) {V x_=x,y_=y; (c)[0]=vx((c)[0],CL(x_,y_,0)); (c)[1]=vx((c)[1],CL(x_,y_,0x11)); (c)[2]=vx3((c)[2],CL(x_,y_,1),CL(x_,y_,0x10));}
AI V rd3(const V*c){return vred(vx(c[0],_mm512_bslli_epi128(c[2],8)),vx(c[1],_mm512_bsrli_epi128(c[2],8)));}
static F RS[32]; static int gr(){return LAM>127;}
static F rnd(Tr*t,F*c,F*v){tr_send(t,c,2); F r=tr_ch(t,GB(gr())); *v=fx(c[0],fm(r,fx(fx(*v,c[1]),fm(r,c[1])))); return r;}
// one round on n entries (pairs adjacent), n multiple of 8 or small
static F sc(Tr*t,F*A,F*D,long n,F*v,int id){F c[2]={F0,F0}; for(long i=0;i<n;i+=2)c[0]=fx(c[0],fm(A[i],D[i])),c[1]=fx(c[1],fm(fx(A[i],A[i+1]),fx(D[i],D[i+1]))); if(pp_cheat==id)c[1]=fx(c[1],F1); F r=rnd(t,c,v); for(long i=0;i<n;i+=2)A[i/2]=fx(A[i],fm(r,fx(A[i],A[i+1]))),D[i/2]=fx(D[i],fm(r,fx(D[i],D[i+1]))); return r;}
// o[row][slot][j] = sum_beta (weight of bit beta)^(2^j) TD[beta]
static void ta(const F*r,const F*U,F*o){static F e[64][16],c[2][200][16],x[1600]; eqt(r,LJ-LK,x); for(int b=0;b<NB_;b++)for(int j=0;j<16;j++)e[b][j]=x[b],x[b]=fs(x[b]); for(int i=0;i<1600;i++)x[i%8*200+i/8]=U[i];
 for(int p=0;p<200;p+=4){V a[8]; UN for(int b=0;b<8;b++)a[b]=VL(x+200*b+p); for(int j=0;j<16;j++){V c0[3]={ZV,ZV,ZV},c1[3]={ZV,ZV,ZV}; UN for(int b=0;b<8;b++){MAC(c0,a[b],BF(TD[b])) MAC(c1,a[b],BF(TD[8+b])) a[b]=vs(a[b]);} V s=rd3(c0),u=rd3(c1); UN for(int i=0;i<4;i++)c[0][p+i][j]=((F*)&s)[i],c[1][p+i][j]=((F*)&u)[i];}}
 for(int p=0;p<R_;p++)for(int s=0;s<NSL;s++){int a=slot(p>>6,0,p>>3&7,s),b=slot(p>>6,1,p>>3&7,s); UN for(int j=0;j<16;j+=4){V y[3]={ZV,ZV,ZV}; if(a>=0)MAC(y,VL(e[lb[a]]+j),VL(c[0][8*ll[a]+p%8]+j)) if(b>=0)MAC(y,VL(e[lb[b]]+j),VL(c[1][8*ll[b]+p%8]+j)) VS(o+32*(NSL*p+s)+j,rd3(y));}}}
// o[row][j] = sum_beta x[beta][row]^(2^j) T[beta], stride 32
static void cj(F(*x)[MR],const F*T,F*o){for(int p=0;p<R_;p+=4){V a[16]; UN for(int b=0;b<16;b++)a[b]=VL(x[b]+p); for(int j=0;j<16;j++){V c[3]={ZV,ZV,ZV}; UN for(int b=0;b<16;b++){MAC(c,a[b],BF(T[b])) a[b]=vs(a[b]);} V s=rd3(c); UN for(int i=0;i<4;i++)o[32*NSL*(p+i)+j]=((F*)&s)[i];}}}
static void sfold(const V*OI,const F*r,F(*o)[MR],int s){static F e[4096]; static u64 M[8192]; if(!s)eqt(r+LJ-LK,LK,e); if(!s)for(int g=0;g<1<<(LK-3);g++){V a=_mm512_permutexvar_epi8(PM,_mm512_permutex2var_epi64(VL(e+8*g),_mm512_setr_epi64(0,2,4,6,8,10,12,14),VL(e+8*g+4))),b=_mm512_permutexvar_epi8(PM,_mm512_permutex2var_epi64(VL(e+8*g),_mm512_setr_epi64(1,3,5,7,9,11,13,15),VL(e+8*g+4))); VS(M+16*g,AF(BQ(0x0102040810204080ULL),a)); VS(M+16*g+8,AF(BQ(0x0102040810204080ULL),b));}
 for(int w=0;w<W_;w++)for(int h=0;h<2;h++)for(int i=0;i<8;i++){int j=slot(w,h,i,s); if(j<0){for(int b=0;b<8;b++)memset(&o[8*h+b][64*w+8*i],0,128); continue;} V a[16]; UN for(int q=0;q<16;q++)a[q]=ZV; const V*p=&LN_(j,0);
  for(int g=0;g<1<<(LK-3);g+=2){V x=AF(BQ(0x8040201008040201ULL),_mm512_permutexvar_epi8(PM,p[25*g])),y=AF(BQ(0x8040201008040201ULL),_mm512_permutexvar_epi8(PM,p[25*g+25])); UN for(int q=0;q<16;q++)a[q]=vx3(a[q],AF(x,BQ(M[16*g+q])),AF(y,BQ(M[16*g+16+q])));}
  for(int z=0;z<64;z++){u8*d=(u8*)&o[8*h+z%8][64*w+8*i+z/8]; UN for(int q=0;q<16;q++)d[q]=((u8*)(a+q))[z];}}}
AI V h8(const V*a){V b[4],c[2]; UN for(int i=0;i<4;i++)b[i]=vx(_mm512_unpacklo_epi64(a[2*i],a[2*i+1]),_mm512_unpackhi_epi64(a[2*i],a[2*i+1])); UN for(int i=0;i<2;i++)c[i]=vx(_mm512_shuffle_i64x2(b[2*i],b[2*i+1],0x88),_mm512_shuffle_i64x2(b[2*i],b[2*i+1],0xdd)); return _mm512_permutexvar_epi8(PM,vx(_mm512_shuffle_i64x2(c[0],c[1],0x88),_mm512_shuffle_i64x2(c[0],c[1],0xdd)));}
// D[x]=sum_rows u[row] sym(x,row)
static void dfold(const V*OI,const F*u,F*D){static V M[16*MW*16]; for(int w=0;w<W_;w++)for(int h=0;h<2;h++)for(int i=0;i<8;i++){int j=slot(w,h,i,0); if(j<0)continue; j/=NSL; F e[64]; for(int z=0;z<64;z++)e[z]=fm(u[64*w+8*i+z/8],TB_[8*h+z%8]); for(int o=0;o<16;o++){u8 c[64]; for(int z=0;z<64;z++)c[z^7]=((u8*)(e+z))[o]; M[16*j+o]=AF(BQ(0x0102040810204080ULL),VL(c));}}
 for(int x=0;x<kk;x+=8){V a[16]; UN for(int q=0;q<16;q++)a[q]=ZV; for(int j=0,i=x>>LK;i<NT_;j++,i+=NSL){V p=_mm512_permutexvar_epi8(PM,LN_(i,x&((1<<LK)-1))); UN for(int q=0;q<16;q++)a[q]=vx(a[q],AF(p,M[16*j+q]));}
  V l=h8(a),h=h8(a+8); VS(D+x,_mm512_permutex2var_epi64(l,_mm512_setr_epi64(0,8,1,9,2,10,3,11),h)); VS(D+x+4,_mm512_permutex2var_epi64(l,_mm512_setr_epi64(4,12,5,13,6,14,7,15),h));}}
static V MU[MW*16]; static LM ZI; static F XZ[1024];
// multipliers [u]_zeta as slabs of 8 coefficients; XZ[j]=X_j(zeta)
static int mult(F ze,const F*u){XZ[0]=F1; for(int b=0;b<10;b++){F s=sk(b,ze); for(int i=0;i<1<<b;i++)XZ[(1<<b)+i]=fm(XZ[i],s);} F col[128],inv[128]; for(int i=0;i<128;i++)col[i]=fm(TB_[i&15],XZ[i>>4]); if(!lm_inv(col,inv))return 0; lm_make(&ZI,inv); memset(MU,0,sizeof MU);
 for(int p=0;p<R_;p++){F x=lm_ap(&ZI,u[p]); for(int e=0;e<16;e++)((u8*)(MU+16*(p>>6)+e))[p&63]=((u8*)&x)[e];} return 1;}
static u32 QP[256]; static F QB[256]; static void query(Tr*t){F*o=QB+tq; tr_xof(t,pp_tcut?0:GB(PGQ),QB,tq+(tq+7)/8); for(int q=0;q<tq;q++)QP[q]=sbeg(q)+(((u16*)o)[q]&((1<<sdep(q))-1));}
// z is sent without its 8 symbols z[mu e], e<8: V solves them from y(zeta)
static void zsend(Tr*t){int mu=1<<lmu; for(int e=0;e<8;e++)tr_sendb(t,Z_+e*mu+1,2*mu-2); tr_sendb(t,Z_+8*mu,2*(kk-mu));}
#ifdef HID
static void sym(int id,const F*w,int n){static F b[1<<15]; for(int i=0;i<n;i++)b[2*i]=w[i],b[2*i+1]=fm(w[i],CB[8]); ob3_byte(id,b,2*n);}
// both sides: y, z, columns and paths go to the next level; three linear claims
static int hgadget(Tr*t,const F*A,F*y,const F*u,F v){int m=kk>>lmu,mu=1<<lmu,P=!t->ver,nz=kk+7*mu,ng=kk+rho-1; static F w[16384],T[8192],x_[8192],ep[128]; int yi=ob3_hide(t,y,2*m); ob3_term(yi,0,A,m); ob3_close(v);
 F ze=tr_ch(t,GB(gz)); if(!mult(ze,u))return 0; if(P)comb(MU,8,3,lmu,Z_); eql(RS,lmu,ep); int zi=ob3_hide(t,Z_,nz/4); for(int j=0;j<nz;j++)w[j]=fm(ep[j&(mu-1)],XZ[j>>lmu]); ob3_term(yi,0,XZ,m),sym(zi,w,nz); ob3_close(F0);
 double t1=now(); query(t); pp_tm[6]=now()-t1; int top=ob3_msg(P?(u64*)TP:0,8*tq,D_TOP,0); ob3_pub(top,(u64*)RT); memset(T,0,16<<LE);
 for(int q=0;q<tq;q++){V c[2*MW+2],z[PS+1][2]; u64 d[8]; u32 x=QP[q]; if(P){for(int i=0;i<W_;i++){sev(CO+2L*i*k_,kk,x,c+2*i);} pack(c+2*W_-2);} int id=ob3_msg(P?(u64*)c:0,LB_/8,D_L0,d),e=ob3_last(id);
  for(int l=0;l<sdep(q);l++){int b=x>>l&1; u64*s=(u64*)nd(l,x>>l^1); e=ob3_node(!P?0:b?s:d,b?d:s,e,b,d);} ob3_link(e,top,8*q);
  F bq[PS+1][2][256]; for(int a=0;a<=PS;a++)for(int h=0;h<2;h++){bq[a][h][0]=F0; for(int b=0;b<8;b++){F f=fm(fm(QB[q],uf(1<<a)),TB_[8*h+b]); for(int i=0;i<1<<b;i++)bq[a][h][(1<<b)+i]=fx(bq[a][h][i],f);}}
  for(int i=0;i<W_;i++){for(int a=0;a<PS;a++)sev(ZP+2L*(a*W_+i)*rho,rho,x,z[a]); sev(MU+16*i,8,x>>lmu,z[PS]); int n=i<W_-1?64:8*ml; for(int j=0;j<n;j++){F f=F0; for(int a=0;a<=PS;a++)f=fx(f,fx(bq[a][0][((u8*)z[a])[j]],bq[a][1][((u8*)z[a])[64+j]])); w[128*i+j]=f; w[128*i+n+j]=fm(f,CB[8]);}} ob3_byte(id,w,LB_);
  x_[0]=QB[q]; for(int b=0;b<LE;b++){F s=WF[x>>b]; if(b<2)for(int i=0;i<1<<b;i++)x_[(1<<b)+i]=fm(x_[i],s); else for(int i=0;i<1<<b;i+=4)VS(x_+(1<<b)+i,vm(VL(x_+i),BF(s)));} for(int i=0;i<1<<LE;i+=4)VS(T+i,vx(VL(T+i),VL(x_+i)));}
 for(int a=0;a<PS;a++)for(int j=0;j<ng;j++)w[a*ng+j]=fm(T[j],uf(1<<a)); sym(gid,w,PS*ng); for(int j=0;j<nz;j++)w[j]=fm(T[j],uf(1<<PS)); sym(zi,w,nz); ob3_close(F0); return !t->bad;}
#endif
// claim <A,D>=v, D=sum u[row] f_row
static void gadget(Tr*t,F*A,F*D,const F*u,F v){double t0=now(); for(int i=0;i<lmu;i++)RS[i]=sc(t,A,D,kk>>i,&v,40+i);
#ifdef HID
 if(!hgadget(t,A,D,u,v))abort(); pp_tm[5]=now()-t0; return;
#endif
 if(pp_hook)pp_hook(200,D,A),pp_hook(201,&v,0); tr_send(t,D+1,(kk>>lmu)-1); F ze=tr_ch(t,GB(gz)); if(!mult(ze,u))abort(); comb(MU,8,3,lmu,Z_); if(pp_hook)pp_hook(202,Z_,D); zsend(t); double t1=now(); pp_tm[5]=t1-t0; query(t); pp_tm[6]=now()-t1; t1=now();
 for(int q=0;q<tq;q++){V c[2*MW+2]; for(int w=0;w<W_;w++){sev(CO+2L*w*k_,kk,QP[q],c+2*w); if(pp_hook)pp_hook(300+w,c+2*w,QP+q);} pack(c+2*W_-2); tr_raw(t,c,LB_); for(int l=0;l<sdep(q);l++)tr_raw(t,nd(l,QP[q]>>l^1),PNB);} pp_tm[7]=now()-t1;}
static F UW[16][MR],TA[512*MR+512],TBB[512*MR+512],ER[MR];
void pp_open(Tr*t,const V*OI,const F*r1,const F*U1,const F*r2,const F*U2,F v){double t0=now(); static F A[4096],D[4096],e[4096]; F q[16],g[32]; tr_pub(t,&v,16); int S=32*NSL;
 for(int c=0;c<2;c++)for(int s=0;s<NSL;s++){if(!s)ta(c?r2:r1,c?U2:U1,TA+16*c); sfold(OI,c?r2:r1,UW,s); cj(UW,TB_,TBB+16*c+32*s);}
 {V c[4][3]; memset(c,0,sizeof c); for(int p=0;p<S*R_;p+=16)UN for(int i=0;i<4;i++)MAC(c[i],VL(TA+p+4*i),VL(TBB+p+4*i)) for(int i=0;i<4;i++)VS(q+4*i,rd3(c[i]));} if(pp_cheat==1)q[3]=fx(q[3],F1);
 tr_send(t,q,15); q[15]=fsn(v,15); for(int j=0;j<15;j++)q[15]=fx(q[15],fsn(q[j],15-j)); F ga=tr_ch(t,GB(gg)),x=F1; v=F0; for(int j=0;j<16;j++){g[j]=g[16+j]=x; v=fx(v,fm(x,q[j])); x=fm(x,ga);} for(int p=0;p<S*R_;p+=4)VS(TA+p,vm(VL(TA+p),VL(g+p%32)));
 F rr[16]; for(int i=0,n=R_;i<LR;i++,n=(n+1)/2){V c0[3]={ZV,ZV,ZV},c2[3]={ZV,ZV,ZV}; for(int p=0;p<S*n;p+=2*S)for(int j=p;j<p+S;j+=4){V a=VL(TA+j),b=VL(TBB+j); MAC(c0,a,b) MAC(c2,vx(a,VL(TA+j+S)),vx(b,VL(TBB+j+S)))} F c[2]={vh(rd3(c0)),vh(rd3(c2))}; if(pp_cheat==20+i)c[0]=fx(c[0],F1); V r=BF(rr[i]=rnd(t,c,&v));
  for(int p=0;p<S*n;p+=2*S)for(int j=0;j<S;j+=4){V a=VL(TA+p+j),b=VL(TBB+p+j); VS(TA+p/2+j,vx(a,vm(r,vx(a,VL(TA+p+j+S))))); VS(TBB+p/2+j,vx(b,vm(r,vx(b,VL(TBB+p+j+S)))));} memset(TA+S*((n+1)/2),0,16*S);memset(TBB+S*((n+1)/2),0,16*S);}
 double t1=now(); pp_tm[3]=t1-t0; eql(rr,LR,ER); dfold(OI,ER,D); memset(A,0,16*k_); for(int c=0;c<2;c++){eqt((c?r2:r1)+LJ-LK,LK,e); for(int p=0;p<kk;p+=4){V y=VL(e+(p&((1<<LK)-1))),s[3]={ZV,ZV,ZV}; UN for(int j=0;j<16;j++){MAC(s,y,BF(TA[16*c+j+32*(p>>LK)])) y=vs(y);} VS(A+p,vx(VL(A+p),rd3(s)));}} pp_tm[4]=now()-t1; gadget(t,A,D,ER,v);}
// V's side of the gadget after the p rounds: A = weights on y
static int vgadget(Tr*t,const F*A,const F*u,F v){
#ifdef HID
 return hgadget(t,A,0,u,v);
#endif
 int m=kk>>lmu,mu=1<<lmu; static F y[1024],ep[128]; tr_send(t,y+1,m-1); if(fz(A[0]))return 0; y[0]=F0; y[0]=fm(fx(v,fdot(A,y,m+3&~3)),finv(A[0])); F ze=tr_ch(t,GB(gz)); if(!mult(ze,u))return 0; zsend(t); eql(RS,lmu,ep); if(fz(ep[0]))return 0;
 F s=fdot(y,XZ,m+3&~3); for(int j=0;j<m+7;j++){F a[128]; for(int p=0;p<mu;p++)a[p]=bk(Z_[j*mu+p]); if(j<8)a[0]=F0; s=fx(s,fm(XZ[j],fdot(a,ep,mu)));} s=lm_ap(&ZI,fm(s,finv(ep[0]))); for(int e=0;e<8;e++)Z_[e*mu]=((u16*)&s)[e];
 query(t); u8 tp[32*256],h[64],rt[32]; int ok=1; for(int q=0;q<tq;q++){V c[2*MW+2],z[2]; u32 x=QP[q]; memset(c+2*W_-2,0,192); tr_raw(t,c,LB_); u8*d=tp+PNB*q; leafh((u8*)c,d); for(int l=0;l<sdep(q);l++){int b=x>>l&1; memcpy(h+PNB*b,d,PNB); tr_raw(t,h+PNB*!b,PNB); nodeh(h,d);}
  {V*p=c+2*W_-2,b=_mm512_maskz_loadu_epi64((1<<ml)-1,(u8*)p+8*ml); p[0]=_mm512_maskz_mov_epi64((1<<ml)-1,p[0]); p[1]=b;}
  for(int a=0;a<=PS;a++){V s3[3]={ZV,ZV,ZV}; for(int w=0;w<W_;w++){if(a<PS)sev(ZP+2L*(a*W_+w)*rho,rho,x,z); else sev(MU+16*w,8,x>>lmu,z); PR(s3,z,c+2*w)} if(pp_cheat!=90+a)ok&=hs(s3)==(a<PS?bev(G_[a],kk+rho-1,x):bev(Z_,kk+7*mu,x));}}
 toph(tp,rt); return ok&&!memcmp(rt,RT,PNB)&&!t->bad;}
int pp_verify(Tr*t,const F*r1,const F*U1,const F*r2,const F*U2,F v){F q[16],g[16],c[2],rr[16],al[32]; static F A[1024],e[1024]; tr_pub(t,&v,16); tr_send(t,q,15); q[15]=fsn(v,15); for(int j=0;j<15;j++)q[15]=fx(q[15],fsn(q[j],15-j)); F ga=tr_ch(t,GB(gg)),x=F1; v=F0; for(int j=0;j<16;j++){g[j]=x; v=fx(v,fm(x,q[j])); x=fm(x,ga);}
 for(int i=0;i<LR;i++)rr[i]=rnd(t,c,&v); eql(rr,LR,ER); for(int i=0;i<lmu;i++)RS[i]=rnd(t,c,&v); int m=1<<(LK-lmu); memset(A,0,16*m*NSL);
 for(int k=0;k<2;k++)for(int n=0;n<NSL;n++){const F*r=k?r2:r1; if(!n)ta(r,k?U2:U1,TA); V c4[4][3]; memset(c4,0,sizeof c4); for(int p=0;p<R_;p++)UN for(int i=0;i<4;i++)MAC(c4[i],BF(ER[p]),VL(TA+32*(NSL*p+n)+4*i)) for(int i=0;i<4;i++)VS(al+4*i,rd3(c4[i]));
  for(int j=0;j<16;j++)al[j]=fm(al[j],g[j]); for(int i=0;i<lmu;i++){x=r[LJ-1-i]; for(int j=0;j<16;j++){al[j]=fm(al[j],fx(fx(F1,x),RS[i])); x=fs(x);}}
  eqt(r+LJ-LK,LK-lmu,e); for(int p=0;p<m;p+=4){V y=VL(e+p),s[3]={ZV,ZV,ZV}; UN for(int j=0;j<16;j++){MAC(s,y,BF(al[j])) y=vs(y);} VS(A+n*m+p,vx(VL(A+n*m+p),rd3(s)));}}
 return vgadget(t,A,ER,v);}
void pp_info(){printf("pp LJ %d k %d lanes %d rows %d leaf %d s %d rho %d a %d mu %d t %d g %d nb %d bits pin %.1f gam %.1f zeta %.1f query %.2f\n",LJ,kk,NLN,R_,LB_,PS,rho,As,1<<lmu,tq,pp_tcut?0:PGQ,PNB,pp_bits[0],pp_bits[1],pp_bits[2],pp_bits[3]);}
