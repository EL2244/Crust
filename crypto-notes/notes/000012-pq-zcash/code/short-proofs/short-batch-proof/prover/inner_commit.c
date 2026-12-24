// PCS for the In table. level 0: RS over GF(2^32) symbols, leaf = 4 calls (800 B), rate 1/2; upper levels over K
#include "params.h"
#include "outer.h"
#ifndef LAM
#define LAM 113
#endif
#ifndef FB1
#define FB1 5
#endif
#ifndef LR1
#define LR1 3
#endif
#ifndef SA0
#define SA0 5
#endif
#ifndef SA1
#define SA1 4
#endif
#ifdef PIN1 // level 1 pinned over K: -DPIN1 -DFB1=7 -DTP1=21 -DXR1=3 (n1=TP1<<(lk+XR1))
#ifndef TP1
#define TP1 21
#endif
#ifndef XR1
#define XR1 3
#endif
#else
#define TP1 0
#define XR1 0
#endif
#ifdef SBP // short block proof (../../short-block-proof/prover): lane 16 changes places with the capacity, so that the rate is 34 whole symbols; level 0 is stratified; a third claim and spot checks come from the keel
#define ODD 16
#define LP(L) ((L)<16?(L):(L)==16?24:(L)-1)
int pc_g0,pc_b; static F K3[64],S3[64],v3,R3[32]; static void keel_spots(Tr*,const F*); static int keel_words(void);
#else
#define ODD 24
#define LP(L) (L)
#endif
static int rho1,gid,KD; static F*ZK,*ZE,GK[8192],QC[512];
#ifndef TQ0
#define TQ0 224
#endif
int pc_par[16]; static int cp[8],dp[8]; static u64 RT[8][8];
#ifndef PCH
#define PCH CH
#ifndef CHL
#define CHL ((NCALL+63)/64)
#endif
#define PLC LCP
#endif
#ifndef CHL
#define CHL PCH
#endif
#ifndef FB0
#define FB0 2   // leaf = 2^FB0 calls
#endif
#ifndef NCO0
#define NCO0 (2*PCH)
#endif
#define NA0 (1<<FB0)
#define SL (3*NA0)
#define RPT (64/NA0)
#define LF0 (64*SL+32)
#define UN _Pragma("GCC unroll 16")
#define AF(x,m) _mm512_gf2p8affine_epi64_epi8(x,m,0)
#define BQ _mm512_set1_epi64
#define BF _mm512_broadcast_i32x4
#define ZV _mm512_setzero_si512()
static int LN,LB,P2,NLV,fb[8],lr[8],tq[8],gq[8],gf[8],lk[8],nco[8]; // level l: leaf 2^fb, nco cosets of 2^lk points
static V*E0,*TB,PM,TV[7][4]; static u8*NH[8]; static F*EL[8],*DT,*AT,*D2,*A2,*SB,TF[128]; static u64 TW[3][256][4],M1[256],MC[256][4]; double pc_tm[12];
AI F om(u32 x){return fx(WF[x&65535],fx(x>>16&1?CB[16]:F0,x>>17?({F r=F0;for(int i=17;x>>i;i++)if(x>>i&1)r=fx(r,CB[i]);r;}):F0));}
AI void tw(u32 x,V*t){UN for(int j=0;j<4;j++)t[j]=BQ(TW[0][x&255][j]^TW[1][x>>8&255][j]^TW[2][x>>16][j]);}
#define B1(u,v,t) u=vx(u,AF(v,t));v=vx(v,u);
#define B2(u,v,t) (u)[0]=vx3((u)[0],AF((v)[0],(t)[0]),AF((v)[1],(t)[1]));(u)[1]=vx3((u)[1],AF((v)[0],(t)[2]),AF((v)[1],(t)[3]));(v)[0]=vx((v)[0],(u)[0]);(v)[1]=vx((v)[1],(u)[1]);
// u+=t v; v+=u in GF(2^32): t=t0+t1 theta, t0 matrices t[4], t1=omega(h)
AI void b4(V*u,V*v,const V*t,u32 h){V a[4],b[4]; UN for(int i=0;i<4;i++)a[i]=u[i],b[i]=v[i];
 if(h){V m=BQ(M1[h]); a[0]=vx3(a[0],AF(b[2],BQ(MC[h][0])),AF(b[3],BQ(MC[h][1]))); a[1]=vx3(a[1],AF(b[2],BQ(MC[h][2])),AF(b[3],BQ(MC[h][3]))); a[2]=vx(a[2],AF(vx(b[0],b[2]),m)); a[3]=vx(a[3],AF(vx(b[1],b[3]),m));}
 B2(a,b,t) B2(a+2,b+2,t) UN for(int i=0;i<4;i++)u[i]=a[i],v[i]=b[i];}
// one layer on 2c rows of 8 V (w used), twiddle index x
static void r2(V*p,long c,u32 x,int w){V t[4]; tw(x,t); long s=8*c; if(x<256){for(long j=0;j<s;j+=8)for(int k=0;k<w;k++){V a=p[j+k],b=p[j+k+s]; B1(a,b,t[0]) p[j+k]=a;p[j+k+s]=b;}} else for(long j=0;j<s;j+=8)for(int k=0;k<w;k+=4)b4(p+j+k,p+j+k+s,t,x>>16);}
// two layers on 4c rows; x = twiddle index of the upper layer
static void r4(V*p,long c,u32 x,int w){long s=8*c; if(2*x+2>65535){r2(p,2*c,x,w);r2(p,c,2*x,w);r2(p+2*s,c,2*x+2,w);return;} V t[3][4]; tw(x,t[0]);tw(2*x,t[1]);tw(2*x+2,t[2]);
 if(2*x+2<256)for(long j=0;j<s;j+=8)for(int k=0;k<w;k++){V*q=p+j+k,a=q[0],b=q[s],e=q[2*s],d=q[3*s]; B1(a,e,t[0][0])B1(b,d,t[0][0])B1(a,b,t[1][0])B1(e,d,t[2][0]) q[0]=a;q[s]=b;q[2*s]=e;q[3*s]=d;}
 else for(long j=0;j<s;j+=8)for(int k=0;k<w;k+=2){V*q=p+j+k,a[2]={q[0],q[1]},b[2]={q[s],q[s+1]},e[2]={q[2*s],q[2*s+1]},d[2]={q[3*s],q[3*s+1]}; B2(a,e,t[0])B2(b,d,t[0])B2(a,b,t[1])B2(e,d,t[2]) UN for(int i=0;i<2;i++)q[i]=a[i],q[s+i]=b[i],q[2*s+i]=e[i],q[3*s+i]=d[i];}}
// 2^k rows, first row index a (in units where row bit 0 is layer 0), down to blocks of 2^lo rows
static void rec(V*p,int k,u32 a,int w,int lo){if(k<=lo)return; if((k-lo)&1){r2(p,1L<<(k-1),a>>(k-1),w); for(int i=0;i<2;i++)rec(p+((8L*i)<<(k-1)),k-1,a+(i<<(k-1)),w,lo);} else{r4(p,1L<<(k-2),a>>(k-1),w); for(int i=0;i<4;i++)rec(p+((8L*i)<<(k-2)),k-2,a+(i<<(k-2)),w,lo);}}
AI void t8(V*a){V b[8],c[8]; UN for(int i=0;i<8;i+=2){b[i]=_mm512_unpacklo_epi64(a[i],a[i+1]);b[i+1]=_mm512_unpackhi_epi64(a[i],a[i+1]);}
 UN for(int h=0;h<8;h+=4)UN for(int i=0;i<2;i++){c[h+i]=_mm512_shuffle_i64x2(b[h+i],b[h+i+2],0x88);c[h+i+2]=_mm512_shuffle_i64x2(b[h+i],b[h+i+2],0xdd);}
 UN for(int i=0;i<4;i++){a[i]=_mm512_shuffle_i64x2(c[i],c[i+4],0x88);a[i+4]=_mm512_shuffle_i64x2(c[i],c[i+4],0xdd);}}
#define EP(row,s) (E0+((((row)>>P2)*(SL+1)+(s))<<P2)*8+((row)&((1<<P2)-1))*8)
static V L24[4],PK; static F inv[128];
static __attribute__((noinline)) void sp8(const V*m,int nl,int D,V*o){V s[25]; UN for(int l=0;l<25;l++)s[l]=ZV; int i=0; for(;i+17<=nl;i+=17){_Pragma("GCC unroll 17") for(int l=0;l<17;l++)s[l]=vx(s[l],m[i+l]); kp8(s,HR);} for(int l=0;i+l<nl;l++)s[l]=vx(s[l],m[i+l]); s[nl-i]=vx(s[nl-i],BQ(PADW(D))); s[16]=vx(s[16],BQ(1ULL<<63)); kp8(s,HR); UN for(int l=0;l<8;l++)o[l]=s[l];}
static void grp(long R,V*d){V m[100]; for(int sl=0;sl<8;sl++){for(int s=0;s<=SL;s++){V*p=EP(R,s)+8*sl; for(int v=0;v<(s<SL?8:4);v++)m[8*s+v]=p[v];} sp8(m,LF0/8,D_L0,d+8*sl);} for(int j=0;j<7;j++)sp8(d+16*j,16,D_ND,d+64+8*j);}
static void up(V*h,long n,int lev){for(;lev>0;lev--,h+=n,n/=2)for(long i=0;i<n;i+=16){V m[16]; UN for(int j=0;j<8;j++)m[j]=h[i+2*j],m[8+j]=h[i+2*j+1]; t8(m);t8(m+8); sp8(m,16,D_ND,m); t8(m); UN for(int j=0;j<8;j++)h[n+i/2+j]=m[j];}}
static V*levp(int l,int v){V*p=(V*)NH[l]; long n=(long)nco[l]<<lk[l]; if(!l)n/=8,v-=3; for(;v>0;v--,n/=2)p+=n; return p;}
static void root(Tr*t,int l){if(!t->ver)ob_hash((u64*)levp(l,dp[l]),8*cp[l],D_TOP,RT[l],-1); tr_sendb(t,RT[l],8*DG);
#ifdef SBP
 t->mn=pc_b;
#endif
}
#define CP (1<<PLC)
#define NI static __attribute__((noinline))
#define U64 _Pragma("GCC unroll 64")
AI void topr(const V*q,long qs,V*o,long st){U64 for(int cb=0;cb<NCO0;cb+=CP){V a[CP]; U64 for(int i=0;i<CP;i++)a[i]=i<PCH?q[i*qs]:ZV;
  U64 for(int k=PLC-1;k>=0;k--)U64 for(int s=0;s<CP;s+=2<<k)if(cb+s<NCO0)U64 for(int i=s;i<s+(1<<k);i++){int j=i+(1<<k); if(k==PLC-1&&j>=PCH)a[j]=a[i]; else{if(cb+s)a[i]=vx(a[i],AF(a[j],BQ(M1[(cb+s)>>k]))); a[j]=vx(a[j],a[i]);}}
  U64 for(int i=0;i<CP;i++)if(cb+i<NCO0)o[(cb+i)*st]=a[i];}}
static u64 TL[256][4];
#define C2(i,j,t) {a[i]=vx3(a[i],AF(a[j],BQ((t)[0])),AF(b[j],BQ((t)[1])));b[i]=vx3(b[i],AF(a[j],BQ((t)[2])),AF(b[j],BQ((t)[3])));a[j]=vx(a[j],a[i]);b[j]=vx(b[j],b[i]);}
#define R8(n) UN for(int i=0;i<4;i++)C2(i,i+4,TL[n]) UN for(int h=0;h<2;h++)UN for(int i=0;i<2;i++)C2(4*h+i,4*h+i+2,TL[2*(n)+h]) UN for(int h=0;h<4;h++)C2(2*h,2*h+1,TL[4*(n)+h])
static void tl(u32 R,int k){for(int j=0;j<k;j++)for(int b=0;b<1<<j;b++){u32 x=(R>>(k-1-j))+2*b; *(__m256i_u*)TL[(1<<j)+b]=*(__m256i_u*)TW[0][x&255]^*(__m256i_u*)TW[1][x>>8&255];}}
NI void last3(V*q,u32 x,const int w){V m[3][4],bt[4]; tw(2*x,bt); UN for(int j=0;j<4;j++)m[0][j]=vx(bt[j],TV[0][j]); UN for(int i=0;i<4;i++)UN for(int v=0;v<w;v+=4)b4(q+8*i+v,q+8*i+32+v,m[0],x>>15);
 V b1[4],b2[4]; tw(4*x,b1); tw(8*x,b2); UN for(int k=0;k<2;k++){UN for(int j=0;j<4;j++)m[0][j]=vx(b1[j],TV[1+k][j]),m[1][j]=vx(b2[j],TV[3+2*k][j]),m[2][j]=vx(b2[j],TV[4+2*k][j]);
  UN for(int v=0;v<w;v+=4){V a[16]; UN for(int i=0;i<16;i++)a[i]=q[32*k+i/4*8+v+i%4]; b4(a,a+8,m[0],x>>14);b4(a+4,a+12,m[0],x>>14);b4(a,a+4,m[1],x>>13);b4(a+8,a+12,m[2],x>>13); UN for(int i=0;i<16;i++)q[32*k+i/4*8+v+i%4]=a[i];}}}
NI void mid8(V*p,int n,int w){for(int l=0;l<8;l++)for(int v=0;v<w;v+=2){V a[8],b[8],*y=p+8*l+v; UN for(int i=0;i<8;i++)a[i]=y[64*i],b[i]=y[64*i+1]; R8(n) UN for(int i=0;i<8;i++)y[64*i]=a[i],y[64*i+1]=b[i];}}
NI void top8(V*p,int w){for(int l=0;l<32;l++)for(int v=0;v<w;v+=2){V a[8],b[8],*y=p+8*l+v; UN for(int i=0;i<8;i++)a[i]=y[256*i],b[i]=y[256*i+1],_mm_prefetch((char*)(y+256*i+8),_MM_HINT_T0),_mm_prefetch((char*)(y+256*i+9),_MM_HINT_T0); R8(1) UN for(int i=0;i<8;i++)y[256*i]=a[i],y[256*i+1]=b[i];}}
NI void mid4(V*p,int n,int w){for(int l=0;l<8;l++)for(int v=0;v<w;v+=2){V a[4],b[4],*y=p+8*l+v; UN for(int i=0;i<4;i++)a[i]=y[64*i],b[i]=y[64*i+1]; C2(0,2,TL[n])C2(1,3,TL[n])C2(0,1,TL[2*n])C2(2,3,TL[2*n+1]) UN for(int i=0;i<4;i++)y[64*i]=a[i],y[64*i+1]=b[i];}}
NI void low8(V*q,int n,int w,int fast){for(int v=0;v<w;v+=2){V a[8],b[8]; UN for(int i=0;i<8;i++)a[i]=q[8*i+v],b[i]=q[8*i+v+1]; if(fast){R8(n)} t8(a);t8(b); UN for(int i=0;i<8;i++)q[8*i+v]=a[i],q[8*i+v+1]=b[i];}}
NI void blk(long bk,int s,const int w){long nb=1L<<P2; V*p0=EP(bk<<P2,s); int fast=(bk<<P2)<65536; int p8=P2==8&&!(bk>>11); if(p8)top8(p0,w); else rec(p0,P2,bk<<P2,w,6);
 for(long r=0;r<nb;r+=16){V*p=p0+8*r; u32 R=(bk<<P2)+r;
  if(p8){if(!(r&31))mid4(p,8+r/32,w);} else if(!(r&63)&&R>>19)rec(p,6,R,w,3); else if(!(r&63)){int n=(nb+r)>>6; mid8(p,n,w);}
  for(int g=0;g<2;g++){V*q=p+64*g; int n=((nb+r)>>3)+g; if(!fast)rec(q,3,R+8*g,w,0); low8(q,n,w,fast); last3(q,R+8*g,w);}
  const char*pf=(char*)(p+8*nb); for(int i=0;i<128;i++)_mm_prefetch(pf+64*i,_MM_HINT_T1);}}
#ifndef PFD
#define PFD 16
#endif
void pc_commit(Tr*t,const V*IN){double t0=now(); int T1=LB-P2,f8; long st=(8L<<T1)+8,nb=1L<<P2,os=(8L*SL+8)<<P2;
 for(long lo=0;lo<nb;lo++)for(int s=0;s<=SL;s++){int w=s<SL?8:4;
  for(long h=0;h<1L<<T1;h++){long r=(h<<P2)+lo; const V*q=IN+(r/RPT*PCH*RPT+r%RPT)*25*NA0; V*o=TB+8*h;
   if(s<SL){const V*pq=r%RPT==RPT-1&&s>SL-3?q+PCH*1600-1600+25*NA0+8*(s-SL+2):q+s*8+PFD+(s>SL-3?NA0:0); q+=s/3*25+s%3*8+(ODD<24&&s%3==2); for(int i=0;i<8;i++){UN for(int c=0;c<PCH;c++)_mm_prefetch((char*)(pq+1600*c+i),_MM_HINT_T1); topr(q+i,1600,o+i,st);}}
   else{V y[PCH][4]; for(int c=0;c<PCH;c++){V a[4]; UN for(int i=0;i<NA0;i++)a[i]=_mm512_shuffle_epi8(q[1600*c+25*i+ODD],L24[0]); // word k = bytes (k,4+k)
    UN for(int k=0;k<4;k++){V x=ZV; UN for(int i=0;i<NA0;i++)x=_mm512_mask_mov_epi16(x,0x11111111u<<i,_mm512_rolv_epi64(a[i],BQ((16*(i-k))&63))); y[c][k]=x;}} for(int i=0;i<4;i++)topr(y[0]+i,4,o+i,st);}}
  for(int c=0;c<nco[0];c++){V*p=TB+c*st,*o=EP(((long)c<<LB)+lo,s); f8=T1>=3&&(c+1<<T1)<=256; rec(p,T1,c<<T1,w,T1>=3?3:0);
   if(f8)for(long h=0;h<1L<<T1;h+=8){int x=(c<<T1)+h; for(int v=0;v<w;v++){V a[8]; UN for(int i=0;i<8;i++)a[i]=p[8*(h+i)+v]; UN for(int k=2;k>=0;k--)UN for(int i=0;i<8;i++)if(!(i>>k&1)){B1(a[i],a[i+(1<<k)],BQ(M1[(x>>k)+(i>>k)]))} UN for(int i=0;i<8;i++)_mm512_stream_si512(o+(h+i)*os+v,a[i]);}}
   else if(T1>=3)for(long h=0;h<1L<<T1;h+=8){tl((c<<T1)+h,3); for(int v=0;v<w;v+=2){V a[8],b[8]; UN for(int i=0;i<8;i++)a[i]=p[8*(h+i)+v],b[i]=p[8*(h+i)+v+1]; R8(1) UN for(int i=0;i<8;i++)_mm512_stream_si512(o+(h+i)*os+v,a[i]),_mm512_stream_si512(o+(h+i)*os+v+1,b[i]);}}
   else for(long h=0;h<1L<<T1;h++)for(int i=0;i<w;i++)_mm512_stream_si512(o+h*os+i,p[8*h+i]);}}
 _mm_sfence(); double t1=now(); pc_tm[0]=t1-t0;
 for(long b=0;b<(long)nco[0]<<T1;b++){tl(b<<P2,P2); for(int s=0;s<SL;s++)blk(b,s,8); blk(b,SL,4); for(long R=b<<P2;R<(b+1)<<P2;R+=8){V d[120]; grp(R,d); t8(d+112); UN for(int j=0;j<8;j++)((V*)NH[0])[R+j]=d[112+j];}}
 up((V*)NH[0],(long)nco[0]<<LB,dp[0]-3); root(t,0); pc_tm[1]=now()-t1;}
static void leaf0(long pos,u64*o){long row=pos>>3; for(int s=0;s<=SL;s++)for(int v=0;v<(s<SL?8:4);v++)o[8*s+v]=((u64*)(EP(row&~7L,s)+8*(pos&7)+v))[row&7];}
#include <math.h>
static F TD[32],XF[128][32];
void pc_init(int ln){f_init(); LN=ln; LB=LN+3-FB0; P2=LB<8?LB:8; int k=LB+3; fb[0]=FB0; lr[0]=1; lk[0]=k; NLV=2; fb[1]=FB1; lr[1]=LR1; lk[1]=k-FB1;
 for(int l=0;l<NLV;l++){nco[l]=l?PCH<<lr[l]:NCO0; long n=(long)nco[l]<<lk[l]; gf[l]=ceil(log2(n+6.))-128+LAM; gf[l]=gf[l]>0?gf[l]|64:0; cp[l]=tq[l]=PCH<<(l?SA1:SA0); if(!l)tq[0]=TQ0; dp[l]=lr[l]+lk[l]-(l?SA1:SA0);
#ifdef SBP
  if(!l){cp[0]=TQ0; dp[0]=__builtin_ctzl(n/TQ0); if((long)TQ0<<dp[0]!=n)abort();}
#endif
  double b=-tq[l]*log2((1+1.*PCH/nco[l])/2+1./n); gq[l]=ceil(LAM-.05-b); KD=PLC+lr[l]+lk[l]; if(l&&TP1){int k=PCH<<lk[1],a=1<<30; nco[1]=TP1<<XR1; n=(long)nco[1]<<lk[1]; cp[1]=tq[1]=TP1; dp[1]=lk[1]+XR1; gf[1]=0; for(KD=1;1<<KD<n;KD++);
#define LC(n,k) ((lgamma((n)+1.)-lgamma((k)+1.)-lgamma((n)-(k)+1.))/log(2))
   for(int p=4;p<k/7;p++){int x=k+2*p-1; double nd=LC(n,x)-128.*p+LAM; while(x<a&&x<n&&LC(x-p,k+p-1)<nd)x+=1+(nd>3000)*64; if(x<a)a=x,rho1=p;} b=TP1*log2(1.*n/(a-1)); gq[1]=ceil(LAM-.05-b); printf("pin: k %d rho %d A* %d bits %.1f\n",k,rho1,a,128.*rho1-LC(n,k+2*rho1-1)+LC(a-rho1,k+rho1-1)); ZK=big(16L*rho1<<FB1); ZE=big(32L<<(PLC+lk[1]+FB1));}
#ifdef SBP // these errors count twice, and the keel's first level is drawn with level 0
 gq[l]=ceil(LAM+1-b); if(!l&&gq[0]<pc_g0)gq[0]=pc_g0; if(l&&TP1&&LAM>125)gf[1]=(LAM-125)|64;
#endif
 if(gq[l]<0)gq[l]=0;
  printf("level %d n %ld t %d depth %d bits %.2f+%d fold g %d\n",l,n,tq[l],dp[l],b,gq[l],gf[l]&63); if(gq[l])gq[l]|=64; NH[l]=big(128*(l?n:n/8)+4096); if(l)EL[l]=big((16L<<(KD+fb[l]))+4096);}
 {int p[16]={LAM,FB0,FB1,LR1,SA0,SA1,TQ0,TP1,XR1,rho1,gf[0],gf[1],gq[0],gq[1],PCH,CHL}; memcpy(pc_par,p,64);}
 long ni=(long)PCH<<(LN+6),nr=(long)nco[0]<<LB; E0=big(nr*(SL+1)*512+(1<<20)); TB=big(((512L<<(LB-P2))+512)<<(PLC+2)); DT=big(16*ni);AT=big(16*ni);D2=big(8*ni);A2=big(8*ni); SB=big(16L<<(PLC+LB+3));
 static LM co; for(int i=0;i<128;i++){F x=CB[i&7]; if(i&8)x=fm(x,CB[8]); if(i&16)x=fm(x,CB[16]); TF[i]=fm(x,uf((u128)1<<(i>>5)));} if(!lm_inv(TF,inv))abort(); lm_make(&co,inv);
 {F g[128],gi[128]; for(int a=0;a<128;a++){u128 m=0; if(a<32)for(int b=0;b<32;b++){F x=fm(TF[a],TF[b]),s=x; for(int i=1;i<32;i++)x=fs(x),s=fx(s,x); m|=fu(s)<<b;} else m=(u128)1<<a; g[a]=uf(m); F x=uf((u128)1<<a); for(int j=0;j<32;j++)XF[a][j]=x,x=fs(x);} if(!lm_inv(g,gi))abort(); for(int a=0;a<32;a++){TD[a]=F0; for(int b=0;b<32;b++)if(fu(gi[a])>>b&1)TD[a]=fx(TD[a],TF[b]);}}
 for(int h=0;h<3;h++)for(int a=0;a<256;a++)for(int j=0;j<4;j++){u8 c[8],d[8]; for(int b=0;b<8;b++){c[b]=fu(lm_ap(&co,fm(om(a<<8*h),TF[8*(j&1)+b])))>>8*(j/2); d[b]=fu(lm_ap(&co,fm(fm(WF[a],CB[15]),TF[8*(j&1)+b])))>>8*(j/2);} TW[h][a][j]=mat_cols(c); MC[a][j]=mat_cols(d); M1[a]=TW[0][a][0];}
 for(int L=0;L<3;L++)for(int q=0;q<1<<L;q++)for(int j=0;j<4;j++)for(int r=0;r<8;r++)((u64*)&TV[(1<<L)-1+q][j])[r]=TW[0][(r<<(L+1))+2*q][j];
 for(int i=0;i<64;i++)((u8*)&PM)[i]=i%8*8+i/8,((u8*)&PK)[i]=i%16*4+i/16,((u8*)L24)[i]=(i&8)+(i&7)/2+4*(i&1);}
static void eqt(const F*r,int n,F*o){o[0]=F1; for(int t=0;t<n;t++)for(long i=(1L<<t)-1;i>=0;i--){F x=fm(o[i],r[t]); o[2*i]=fx(o[i],x); o[2*i+1]=x;}}
static void eql(const F*r,int n,F*o){o[0]=F1; for(int t=0;t<n;t++)for(long i=0;i<1L<<t;i++){F x=fm(o[i],r[t]); o[i]=fx(o[i],x); o[i+(1L<<t)]=x;}} // first variable = low bit
// F2-linear map 64 nl bits -> K on 8 slots
static void mkm(V*M,const F*w,int nl){for(int L=0;L<nl;L++)for(int o=0;o<16;o++){u8 c[64]; for(int j=0;j<64;j++)c[j^7]=((u8*)(w+64*L+j))[o]; M[16*L+o]=AF(BQ(0x0102040810204080ULL),VL(c));}}
// product with a fixed element: r0=r, r1=r X^64
AI V vf(V a,V r0,V r1){V l=vx(_mm512_clmulepi64_epi128(a,r0,0),_mm512_clmulepi64_epi128(a,r1,1)),h=vx(_mm512_clmulepi64_epi128(a,r0,0x10),_mm512_clmulepi64_epi128(a,r1,0x11)); return vx3(l,_mm512_bslli_epi128(h,8),_mm512_clmulepi64_epi128(h,BQ(0x87),1));}
AI V x64(V r){return vx(_mm512_bslli_epi128(r,8),_mm512_clmulepi64_epi128(r,BQ(0x87),1));}
AI V h8(const V*a){V b[4],c[2]; UN for(int i=0;i<4;i++)b[i]=vx(_mm512_unpacklo_epi64(a[2*i],a[2*i+1]),_mm512_unpackhi_epi64(a[2*i],a[2*i+1])); UN for(int i=0;i<2;i++)c[i]=vx(_mm512_shuffle_i64x2(b[2*i],b[2*i+1],0x88),_mm512_shuffle_i64x2(b[2*i],b[2*i+1],0xdd)); return _mm512_permutexvar_epi8(PM,vx(_mm512_shuffle_i64x2(c[0],c[1],0x88),_mm512_shuffle_i64x2(c[0],c[1],0xdd)));}
AI void lin(const V*x,const int nl,const V*M,V*o){V a[16]; int L=nl&1?1:2; {V p=_mm512_permutexvar_epi8(PM,x[0]); if(nl&1){UN for(int i=0;i<16;i++)a[i]=AF(p,M[i]);} else{V q=_mm512_permutexvar_epi8(PM,x[1]); UN for(int i=0;i<16;i++)a[i]=vx(AF(p,M[i]),AF(q,M[16+i]));}}
 for(;L<nl;L+=2){V p=_mm512_permutexvar_epi8(PM,x[L]),q=_mm512_permutexvar_epi8(PM,x[L+1]); UN for(int i=0;i<16;i++)a[i]=vx3(a[i],AF(p,M[16*L+i]),AF(q,M[16*L+16+i]));}
 V l=h8(a),h=h8(a+8); o[0]=_mm512_permutex2var_epi64(l,_mm512_setr_epi64(0,8,1,9,2,10,3,11),h); o[1]=_mm512_permutex2var_epi64(l,_mm512_setr_epi64(4,12,5,13,6,14,7,15),h);}
#define CL _mm512_clmulepi64_epi128
#define MAC(c,x,y) {V x_=x,y_=y; (c)[0]=vx((c)[0],CL(x_,y_,0)); (c)[1]=vx((c)[1],CL(x_,y_,0x11)); (c)[2]=vx3((c)[2],CL(x_,y_,1),CL(x_,y_,0x10));}
AI V rd3(const V*c){return vred(vx(c[0],_mm512_bslli_epi128(c[2],8)),vx(c[1],_mm512_bsrli_epi128(c[2],8)));}
void pc_mkm(V*M,const F*w,int n){mkm(M,w,n);} void pc_lin17(const V*x,const V*M,V*o){lin(x,17,M,o);}
static F W0[1600],US[64],CJ[2][32],RS[40]; static int NR_;
int pc_lie,pc_off; F pc_err; // tests: the error of the running claim moves into the vector of level pc_lie; pc_off removes the evaluation claims of level pc_off-1
static F rnd(Tr*t,F*c,int g,F*v){tr_send(t,c,2); F r=RS[NR_++]=tr_ch(t,g); pc_err=fm(pc_err,r); if(v)*v=fx(c[0],fm(r,fx(fx(*v,c[1]),fm(r,c[1])))); return r;}
AI int sgb(int i){int L=LP(i/64),j=i/8%8,b=i%8; return L<24?32*(L/4*8+j)+8*(L%4)+b:32*(48+j/4)+8*(j%4)+b;}
static void conj(const F*U,F mu,const F*T,F*a){static F x[1600]; for(int i=0;i<1600;i++)x[sgb(i)]=fm(mu,U[i]); for(int j=0;j<32;j++){for(int s=0;s<50;s++)a[64*s+j]=fdot(x+32*s,T,32); for(int i=0;i<1600;i+=4)VS(x+i,vs(VL(x+i)));}}
// switch by conjugates: 31+12 elements
static F sw(Tr*t,F*U1,F*U2,F*S1,F*S2,F v1,F v2){static F a[4096],b[4096]; F mu=tr_ch(t,0),q[32],la[32],c[2],v=fx(v1,fm(mu,v2)); memset(a,0,sizeof a);memset(b,0,sizeof b); conj(U1,F1,TD,a);conj(U2,mu,TD,a+32);
 if(S1){conj(S1,F1,TF,b);conj(S2,F1,TF,b+32); memset(q,0,512); for(int i=0;i<3200;i++)q[i&31]=fx(q[i&31],fm(a[i],b[i]));} tr_send(t,q,31); for(int j=0;j<31;j++)v=fs(fx(v,q[j])); q[31]=v; 
#ifdef SBP
 static F a3[64],b3_[64]; F l3[33]; tr_xof(t,1,l3,33); memcpy(la,l3,512); for(int i=0;i<64;i++)a3[i]=fm(K3[i],l3[32]),b3_[i]=S3[i]; v=fx(fdot(la,q,32),fm(l3[32],v3));
#else
 tr_xof(t,0,la,32); v=fdot(la,q,32);
#endif
 pc_err=fm(la[31],fsn(pc_err,31));
 for(int i=0;i<3200;i++)a[i]=fm(a[i],la[i&31]);
 NR_=0; for(int n=32;n;n/=2){for(int i=0;i<n;i++)for(int k=0;k<64;k++)a[128*i+64+k]=fx(a[128*i+64+k],a[128*i+k]),b[128*i+64+k]=fx(b[128*i+64+k],b[128*i+k]); c[0]=c[1]=F0; if(S1)for(int i=0;i<2*n;i++)c[i&1]=fx(c[i&1],fdot(a+64*i,b+64*i,64));
#ifdef SBP
  for(int i=0;i<n;i++){a3[2*i+1]=fx(a3[2*i+1],a3[2*i]); b3_[2*i+1]=fx(b3_[2*i+1],b3_[2*i]); if(S1)c[0]=fx(c[0],fm(a3[2*i],b3_[2*i])),c[1]=fx(c[1],fm(a3[2*i+1],b3_[2*i+1]));}
#endif
  F r=rnd(t,c,gf[0],&v);
#ifdef SBP
  for(int i=0;i<n;i++)a3[i]=fx(a3[2*i],fm(r,a3[2*i+1])),b3_[i]=fx(b3_[2*i],fm(r,b3_[2*i+1]));
  R3[31]=a3[0];
#endif

  for(int i=0;i<n;i++)for(int k=0;k<64;k++){a[64*i+k]=fx(a[128*i+k],fm(r,a[128*i+64+k])); if(S1)b[64*i+k]=fx(b[128*i+k],fm(r,b[128*i+64+k]));}}
 eql(RS,6,US); memcpy(CJ,a,1024); NR_=0; return v;}
static u32 QP[8][512]; static F QB[8][512]; static int QN[8],LI[8][512];
static int cmpu(const void*a,const void*b){return *(u32*)a<*(u32*)b?-1:*(u32*)a>*(u32*)b;}
static void query(Tr*t,int l){F o[800]; int n=QN[l]=tq[l],x=TP1;
#ifdef SBP
 if(!l)x=keel_words();
#else
 if(!l)x=0;
#endif
 tr_xof(t,gq[l],o,n+n/2+1+x); memcpy(QC,o+n+n/2+1,16*TP1); for(int i=0;i<n;i++)QP[l][i]=l||cp[0]==n?i<<dp[l]|(((u32*)(o+n))[i]&((1<<dp[l])-1)):((u64*)(o+n))[i]%((u64)cp[0]<<dp[0]); if(!l)qsort(QP[0],n,4,cmpu); memcpy(QB[l],o,16*n); if(pc_off==l+1)memset(QB[l],0,16*n);
 int P=!t->ver,top=ob_msg(P?(u64*)levp(l,dp[l]):0,8*cp[l],D_TOP,0); ob_pub(top,RT[l]);
 for(int i=0;i<n;i++){u64 b[104],d[8],s[8]; V g[120]; long p=QP[l][i]; if(P&&!l)leaf0(p,b),grp(p>>3&~7L,g); int id=LI[l][i]=ob_msg(!P?0:l?(u64*)(EL[l]+(p<<fb[l])):b,l?2<<fb[l]:LF0/8,l?D_L1:D_L0,d),c=ob_last(id);
  for(int v=0;v<dp[l];v++){long x=p>>v; if(P){if(!l&&v<3)for(int k=0;k<8;k++)s[k]=((u64*)(g+8*((v?v==1?8:12:0)+((x^1)&((8>>v)-1)))+k))[p>>3&7]; else memcpy(s,levp(l,v)+(x^1),64);} c=ob_node(!P?0:x&1?s:d,x&1?d:s,c,x&1,d);} ob_link(c,top,8*(p>>dp[l]));}
#ifdef SBP
 if(!l)keel_spots(t,o+n+n/2+1);
#endif
}
static void pinw(int,F*);
static void claim(int fin,const F*Af,int mf,F v){F e[256],wl[200],s=F1,w[256]; static F Y[6400]; eql(RS,FB0,e); for(int i=0;i<48*NA0;i++)wl[i]=fm(e[i/48],US[i%48]); for(int i=0;i<8;i++)wl[48*NA0+i]=i<2*NA0?fm(e[i/2],US[48+i%2]):F0;
 for(int j=0;j<LF0/4;j++)for(int b=0;b<32;b++)Y[64*(j/8*4+b/8)+8*(j%8)+b%8]=fm(wl[j],TF[b]); ob_prof(Y); for(int i=FB0;i<NR_;i++)s=fm(s,RS[i]); for(int i=0;i<QN[0];i++)ob_leaf(LI[0][i],fm(s,QB[0][i]));
 eql(RS+FB0,FB1,e); for(int i=0;i<QN[1];i++){for(int j=0;j<1<<FB1;j++)w[j]=fm(e[j],QB[1][i]); if(TP1)pinw(i,w); ob_term(LI[1][i],0,w,1<<FB1);} ob_term(fin,0,Af,mf); ob_close(v);}
// o[I]=sum_q b_q X_I(omega_(q>>sh)), I<2^k, queries inside the block at base
static void tq_(F*o,int k,u32 base,const u32*q,const F*b,int n,int sh){if(n==1||!k){o[0]=b[0]; for(int i=1;i<n;i++)o[0]=fx(o[0],b[i]); for(int j=0;j<k;j++){F s=om(q[0]>>sh>>j); long h=1L<<j; if(h<4)for(int i=0;i<h;i++)o[h+i]=fm(o[i],s); else{V S=BF(s),S1=x64(S); for(long i=0;i<h;i+=4)VS(o+h+i,vf(VL(o+i),S,S1));}} return;}
 long h=1L<<(k-1); int m=0; while(m<n&&(q[m]>>sh)<base+h)m++; if(m)tq_(o,k-1,base,q,b,m,sh); else memset(o,0,16*h); if(m<n)tq_(o+h,k-1,base+h,q+m,b+m,n-m,sh); else memset(o+h,0,16*h);
 F s=om(base>>(k-1)); if(h<4)for(int i=0;i<h;i++){o[i]=fx(o[i],o[h+i]); o[h+i]=fx(o[h+i],fm(s,o[i]));} else{V S=BF(s),S1=x64(S); if(base)for(long i=0;i<h;i+=4){V x=vx(VL(o+i),VL(o+h+i)); VS(o+i,x); VS(o+h+i,vx(VL(o+h+i),vf(x,S,S1)));} else for(long i=0;i<h;i+=4)VS(o+i,vx(VL(o+i),VL(o+h+i)));}}
static void addq(F*A,int l,int k,const F*b,int sh){int kb=PLC+k,n=QN[l]; const u32*q=QP[l]; for(int i=0;i<n;){int j=i; u32 bl=q[i]>>sh>>kb; while(j<n&&(q[j]>>sh>>kb)==bl)j++; tq_(SB,kb,bl<<kb,q+i,b+i,j-i,sh); for(long x=0;x<(long)PCH<<k;x++)A[x]=fx(A[x],SB[x]); i=j;}}
static void kf(V*p,int wv,int k,u32 base,long nz,long no){if(!k||no<=0)return; long h=1L<<(k-1),s=h*wv,a=nz>h?(nz-h)*wv:0,z=nz<h?nz:h; V t=BF(om(base>>(k-1))),t1=x64(t);
 if(no>h){if(base)for(long i=0;i<a;i++){V x=vx(p[i],vf(p[i+s],t,t1)); p[i]=x; p[i+s]=vx(p[i+s],x);} else for(long i=0;i<a;i++)p[i+s]=vx(p[i+s],p[i]); if(z*wv>a)memcpy(p+s+a,p+a,64*(z*wv-a));} else for(long i=0;i<a;i++)p[i]=vx(p[i],vf(p[i+s],t,t1));
 kf(p,wv,k-1,base,z,no<h?no:h); kf(p+s,wv,k-1,base+h,z,no-h);}
#define LO_ _mm512_setr_epi64(0,2,4,6,8,10,12,14)
#define HI_ _mm512_setr_epi64(1,3,5,7,9,11,13,15)
#define KGP (PLC+lk[1]+((PCH<<lk[1])+rho1-1>1<<(PLC+lk[1]))) // room for the pin's polynomial
static void pin1(Tr*t){if(!TP1)return; int kg=KGP; tr_xof(t,0,ZK,rho1<<FB1); if(!t->ver){memcpy(ZE,ZK,16L*rho1<<FB1); kf((V*)ZE,1<<(FB1-2),kg,0,rho1,1<<kg); for(long x=0;x<1<<kg;x++)GK[x]=fdot(ZE+(x<<FB1),EL[1]+(x<<FB1),1<<FB1); ifft(GK,kg,0);} gid=ob_hide(t,GK,2*((PCH<<lk[1])+rho1-1));}
static void pinw(int i,F*w){int kg=KGP; if(!i)memset(GK,0,16<<kg); tq_(SB,kg,0,QP[1]+i,QC+i,1,0); for(int j=0;j<1<<kg;j+=4)VS(GK+j,vx(VL(GK+j),VL(SB+j))); for(int j=0;j<1<<FB1;j+=4){V c[3]={ZV,ZV,ZV}; for(int p=0;p<rho1;p++)MAC(c,BF(SB[p]),VL(ZK+(p<<FB1)+j)) VS(w+j,vx(VL(w+j),rd3(c)));} if(i==TP1-1)ob_term(gid,0,GK,(PCH<<lk[1])+rho1-1);}
static void commitl(Tr*t,int l,const F*D){int wv=1<<(fb[l]-2); long m=(long)PCH<<lk[l],n=(long)nco[l]<<lk[l]; memcpy(EL[l],D,64*wv*m); kf((V*)EL[l],wv,KD,0,m,n);
 for(long i=0;i<n;i+=8){V w[512],*p=(V*)EL[l]+wv*i; for(int j=0;j<wv;j++){UN for(int k=0;k<8;k++)w[8*j+k]=p[wv*k+j]; t8(w+8*j);} sp8(w,8*wv,D_L1,w); t8(w); UN for(int k=0;k<8;k++)((V*)NH[l])[i+k]=w[k];}
 up((V*)NH[l],n,dp[l]); root(t,l); pin1(t);}
#define EV(p) _mm512_shuffle_i64x2(VL(p),VL((p)+4),0x88)
#define OD(p) _mm512_shuffle_i64x2(VL(p),VL((p)+4),0xdd)
void pc_open(Tr*t,const V*IN,const Wt*w1,const Wt*w2,F*U1,F*U2,F*S1,F*S2){double t0=now(),t1; sw(t,U1,U2,S1,S2,F0,F0); t1=now(); pc_tm[2]=t1-t0; static V M[400],MP[64]; for(int i=0;i<1600;i++)W0[i]=fm(US[sgb(i)/32],TF[sgb(i)%32]); mkm(M,W0,25); for(int i=0;i<256;i++)W0[i]=fdot(CJ[i/128],XF[i%128],32); mkm(MP,W0,4); int NE=LN-3+PLC; F*e1=malloc(32L<<NE),*e2=e1+(1L<<NE),c[2]; eqt(w1->r,NE,e1); eqt(w2->r,NE,e2);
 V c0[3]={ZV,ZV,ZV},c2[3]={ZV,ZV,ZV}; long nt=(long)PCH<<(LN-3);
#ifdef SBP // R3[i] is the coordinate of bit i of the index 4I+a
 F*e3=malloc(16L<<NE),i3[512],f3[512]; eql(R3+9,NE,e3); eql(R3,9,f3); for(int i=0;i<512;i++)i3[i]=fm(R3[31],f3[(i>>3&3)|(i&7)<<2|(i>>5)<<5]);
#endif
 for(long ti=0;ti<nt;ti++){long h=ti/PCH,ch=ti%PCH,e=(h<<PLC)+ch,o=((ch<<(LN-3))+h)*128; V x1=BF(e1[e]),x2=BF(ch<CHL?e2[e]:F0),y1=x64(x1),y2=x64(x2),*d=(V*)DT+o,*a=(V*)AT+o;
#ifdef SBP
  V x3=BF(e3[(ch<<(LN-3))+h]),y3=x64(x3);
#endif

  for(int g=0;g<64;g++){const V*q=IN+(ti*64+g)*25; UN for(int i=0;i<25;i++)_mm_prefetch((char*)(q+100+i),_MM_HINT_T0); lin(q,25,M,d+2*g);}
  for(int g=0;g<64;g++){V p=vf(VL(w1->in+8*g),x1,y1),q=vf(VL(w1->in+8*g+4),x1,y1),r=vf(VL(w2->in+8*g),x2,y2),s=vf(VL(w2->in+8*g+4),x2,y2),z[4]={_mm512_permutex2var_epi64(p,LO_,q),_mm512_permutex2var_epi64(p,HI_,q),_mm512_permutex2var_epi64(r,LO_,s),_mm512_permutex2var_epi64(r,HI_,s)}; lin(z,4,MP,a+2*g);
#ifdef SBP
   a[2*g]=vx(a[2*g],vf(VL(i3+8*g),x3,y3)); a[2*g+1]=vx(a[2*g+1],vf(VL(i3+8*g+4),x3,y3));
#endif
  }
  for(int g=0;g<128;g+=4)UN for(int i=0;i<2;i++){MAC(c0,a[g+i],d[g+i]) MAC(c2,vx(a[g+i],a[g+i+2]),vx(d[g+i],d[g+i+2]))}}
#ifdef SBP
 free(e3);
#endif
 free(e1); c[0]=vh(rd3(c0));c[1]=vh(rd3(c2)); pc_tm[3]=now()-t1; t1=now(); V r1,r=BF(rnd(t,c,gf[0],0)); r1=x64(r); for(int i=0;i<3;i++)c0[i]=c2[i]=ZV;
 if(FB0==2){for(long i=0;i<nt*16;i++){V*d=(V*)DT+8*i,*a=(V*)AT+8*i,x[4],y[4]; UN for(int j=0;j<4;j++){int k=j/2*4+j%2; x[j]=vx(d[k],vf(vx(d[k],d[k+2]),r,r1)); y[j]=vx(a[k],vf(vx(a[k],a[k+2]),r,r1));} UN for(int j=0;j<4;j++)((V*)DT)[4*i+j]=x[j],((V*)AT)[4*i+j]=y[j]; UN for(int j=0;j<2;j++){MAC(c0,x[j],y[j]) MAC(c2,vx(x[j],x[j+2]),vx(y[j],y[j+2]))}}
 c[0]=vh(rd3(c0));c[1]=vh(rd3(c2)); r=BF(rnd(t,c,gf[0],0)); r1=x64(r);}
 for(long i=0;i<nt*RPT;i++){V*d=(V*)DT+4*i,*a=(V*)AT+4*i; UN for(int j=0;j<2;j++){((V*)D2)[2*i+j]=vx(d[j],vf(vx(d[j],d[j+2]),r,r1)); ((V*)A2)[2*i+j]=vx(a[j],vf(vx(a[j],a[j+2]),r,r1));}}
 pc_tm[4]=now()-t1; pc_tm[5]=pc_tm[6]=pc_tm[7]=0; long m=nt*8*RPT;
 for(int l=0;l<NLV;l++){t1=now(); int fin; if(pc_lie==l+1)D2[0]=fx(D2[0],fm(pc_err,finv(A2[0]))); if(l+1<NLV)commitl(t,l+1,D2); else{fin=ob_hide(t,D2,2*m);} pc_tm[5]+=now()-t1; t1=now(); query(t,l); pc_tm[6]+=now()-t1; t1=now(); if(l+1==NLV){addq(A2,l,lk[l],QB[l],0); claim(fin,A2,m,F0); pc_tm[7]+=now()-t1; break;}
  addq(A2,l,lk[l],QB[l],0); for(int k=0;k<fb[l+1];k++,m/=2){for(int i=0;i<3;i++)c0[i]=c2[i]=ZV; for(long i=0;i<m;i+=8){V a=EV(A2+i),d=EV(D2+i); MAC(c0,a,d) MAC(c2,vx(a,OD(A2+i)),vx(d,OD(D2+i)))} c[0]=vh(rd3(c0));c[1]=vh(rd3(c2)); r=BF(rnd(t,c,gf[l+1],0)); r1=x64(r);
   for(long i=0;i<m;i+=8){V a=EV(A2+i),d=EV(D2+i),a1=OD(A2+i),d1=OD(D2+i); VS(A2+i/2,vx(a,vf(vx(a,a1),r,r1))); VS(D2+i/2,vx(d,vf(vx(d,d1),r,r1)));}} pc_tm[7]+=now()-t1;}}
void pc_vroot(Tr*t){root(t,0);}
int pc_verify(Tr*t,const Wt*w1,const Wt*w2,F*U1,F*U2,F v1,F v2){F v=sw(t,U1,U2,0,0,v1,v2),c[2],e[512]; static F Af[1<<14]; int kfin=lk[NLV-1],mf=PCH<<kfin,r0[8],fin;
 for(int l=0;l<NLV;l++){for(int k=0;k<fb[l];k++)rnd(t,c,gf[l],&v); r0[l]=NR_; if(l+1<NLV)root(t,l+1),pin1(t); else fin=ob_hide(t,0,2*mf); query(t,l);}
 memset(Af,0,sizeof Af); for(int l=0;l<NLV;l++){int sh=NR_-r0[l]; for(int i=0;i<QN[l];i++){F x=QB[l][i]; for(int j=0;j<sh;j++)x=fm(x,fx(F1,fm(RS[r0[l]+j],fx(F1,om(QP[l][i]>>j))))); e[i]=x;} addq(Af,l,kfin,e,sh);}
 int nf=NR_<9?NR_:9,nl=9-nf,kh=LN-3-(NR_-nf); F p[9]; for(int i=0;i<nf;i++)p[i]=RS[i<3?i+FB0:i<3+FB0?i-3:i]; eql(p,nf,e);
 for(int k=0;k<2;k++){const Wt*w=k?w2:w1; static LM ps; F col[128],eh[1024],ec[64],x[512],cc[16][32]; memcpy(x,w->in,8192); for(int j=0;j<32;j++){for(int a=0;a<1<<nl;a++)cc[a][j]=fm(CJ[k][j],fdot(x+(a<<nf),e,1<<nf)); for(int i=0;i<512;i+=4)VS(x+i,vs(VL(x+i)));}
  for(int i=9;i<NR_;i++){F y=w->r[LN-4-(i-9)]; for(int j=0;j<32;j++)cc[0][j]=fm(cc[0][j],fx(fx(F1,RS[i]),y)),y=fs(y);}
  eqt(w->r,kh,eh); eqt(w->r+LN-3,PLC,ec); for(int a=0;a<1<<nl;a++){for(int i=0;i<128;i++)col[i]=fdot(cc[a],XF[i],32); lm_make(&ps,col); for(int i=0;i<(k?CHL:PCH)<<kh;i++)Af[i<<nl|a]=fx(Af[i<<nl|a],lm_ap(&ps,fm(ec[i>>kh],eh[i&((1<<kh)-1)])));}}
#ifdef SBP
 {static F e3[1<<14]; F x=R3[31]; for(int i=0;i<NR_;i++)x=fm(x,fx(fx(F1,RS[i]),R3[i])); eql(R3+NR_,PLC+kfin,e3); for(int i=0;i<mf;i++)Af[i]=fx(Af[i],fm(x,e3[i]));}
#endif
 claim(fin,Af,mf,v); return !t->bad;}
int pc_tree(int l,int*depth,const u32**pos){*depth=dp[l]; *pos=QP[l]; return tq[l];}
