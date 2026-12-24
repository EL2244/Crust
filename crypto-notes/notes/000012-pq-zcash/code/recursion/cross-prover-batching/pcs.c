// PCS for the In table. level 0: RS over GF(2^32) symbols, leaf = 4 calls (800 B), rate 1/2; upper levels over K
#include "params.h"
#include "blake3.h"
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
static V*E0,*N0,*TB,PM,TV[7][4]; static u8*NH[8]; static F*EL[8],*DT,*AT,*D2,*A2,*SB,TF[128]; static u64 TW[3][256][4],M1[256],MC[256][4]; double pc_tm[12]; int pc_cheat;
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
static V L24[4],PK; static F inv[128]; static u32 KL[8],KN[8];
static void top(const u8*p,int n,u8*o){u8 b[32*512+1]; memcpy(b,p,32*n); b[32*n]=0xA3; extern void b3t(void*,size_t,const void*,size_t); b3t(o,32,b,32*n+1);}
static void up(u8*nh,long n,int lev){V k[8],w[16],o[16],t[16]; for(int i=0;i<8;i++)k[i]=_mm512_set1_epi32(KN[i]); for(;lev>0;lev--,nh+=32*n,n/=2){u8*d=nh+32*n; for(long i=0;i<n/2;i+=16){b3t16(nh+64*i,64,w); b3c16(k,w,ZV,64,B3K|B3S|B3E|B3R,o,0); b3t16((u8*)o,64,t); for(int l=0;l<16&&i+l<n/2;l++)memcpy(d+32*(i+l),t+l,32);}}}
static u8*toplev(int l){u8*p=NH[l]; int k=l?lk[l]:LB; long n=(long)nco[l]<<k; for(;k>0;k--,n/=2)p+=32*n; return p;}
static void node(int l,int lev,long i,u8*o){if(!l){if(lev<3){long row=i>>(3-lev); int j=(lev?lev==1?8:12:0)+(i&((8>>lev)-1)); for(int w=0;w<8;w++)((u32*)o)[w]=((u32*)(N0+((row>>4)*14+j)*8+w))[row&15]; return;} lev-=3;}
 u8*p=NH[l]; long n=(long)nco[l]<<(l?lk[l]:LB); for(;lev>0;lev--,n/=2)p+=32*n; memcpy(o,p+32*i,32);}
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
static V iv[8],il[8];
NI void mid8(V*p,int n,int w){for(int l=0;l<8;l++)for(int v=0;v<w;v+=2){V a[8],b[8],*y=p+8*l+v; UN for(int i=0;i<8;i++)a[i]=y[64*i],b[i]=y[64*i+1]; R8(n) UN for(int i=0;i<8;i++)y[64*i]=a[i],y[64*i+1]=b[i];}}
NI void top8(V*p,int w){for(int l=0;l<32;l++)for(int v=0;v<w;v+=2){V a[8],b[8],*y=p+8*l+v; UN for(int i=0;i<8;i++)a[i]=y[256*i],b[i]=y[256*i+1],_mm_prefetch((char*)(y+256*i+8),_MM_HINT_T0),_mm_prefetch((char*)(y+256*i+9),_MM_HINT_T0); R8(1) UN for(int i=0;i<8;i++)y[256*i]=a[i],y[256*i+1]=b[i];}}
NI void mid4(V*p,int n,int w){for(int l=0;l<8;l++)for(int v=0;v<w;v+=2){V a[4],b[4],*y=p+8*l+v; UN for(int i=0;i<4;i++)a[i]=y[64*i],b[i]=y[64*i+1]; C2(0,2,TL[n])C2(1,3,TL[n])C2(0,1,TL[2*n])C2(2,3,TL[2*n+1]) UN for(int i=0;i<4;i++)y[64*i]=a[i],y[64*i+1]=b[i];}}
NI void low4(V*q,u32 x,const int w){V m[3][4]; tw(x>>2,m[0]); UN for(int i=0;i<4;i++)UN for(int v=0;v<w;v+=4)b4(q+8*i+v,q+8*i+32+v,m[0],x>>18);
 UN for(int k=0;k<2;k++){tw(x/2+2*k,m[0]);tw(x+4*k,m[1]);tw(x+4*k+2,m[2]); UN for(int v=0;v<w;v+=4){V a[16]; UN for(int i=0;i<16;i++)a[i]=q[32*k+i/4*8+v+i%4]; b4(a,a+8,m[0],x>>17);b4(a+4,a+12,m[0],x>>17);b4(a,a+4,m[1],x>>16);b4(a+8,a+12,m[2],x>>16); UN for(int i=0;i<16;i++)q[32*k+i/4*8+v+i%4]=a[i];}}}
NI void low8(V*q,int n,int w,int fast){for(int v=0;v<w;v+=2){V a[8],b[8]; UN for(int i=0;i<8;i++)a[i]=q[8*i+v],b[i]=q[8*i+v+1]; if(fast){R8(n)} t8(a);t8(b); UN for(int i=0;i<8;i++)q[8*i+v]=a[i],q[8*i+v+1]=b[i];}}
NI void blk(long bk,int s,const int w){V I0=_mm512_slli_epi32(IOTA16,1),I1=_mm512_add_epi32(I0,_mm512_set1_epi32(1)); long nb=1L<<P2; V*p0=EP(bk<<P2,s); int fast=(bk<<P2)<65536; int p8=P2==8&&!(bk>>11); if(p8)top8(p0,w); else rec(p0,P2,bk<<P2,w,6);
 for(long r=0;r<nb;r+=16){V*p=p0+8*r,*cv=N0+(((bk<<P2)+r)>>4)*112; u32 R=(bk<<P2)+r;
  if(p8){if(!(r&31))mid4(p,8+r/32,w);} else if(!(r&63)&&R>>19)rec(p,6,R,w,3); else if(!(r&63)){int n=(nb+r)>>6; mid8(p,n,w);}
  for(int g=0;g<2;g++){V*q=p+64*g; int n=((nb+r)>>3)+g; if(!fast)low4(q,R+8*g,w); low8(q,n,w,fast); last3(q,R+8*g,w);}
  const char*pf=(char*)(p+8*nb);
  for(int sl=0;sl<8;sl++){V m[16]; UN for(int v=0;v<8;v++){V a=v<w?p[8*sl+v]:ZV,c=v<w?p[64+8*sl+v]:ZV; m[2*v]=_mm512_permutex2var_epi32(a,I0,c); m[2*v+1]=_mm512_permutex2var_epi32(a,I1,c); _mm_prefetch(pf+128*(8*sl+v),_MM_HINT_T1);_mm_prefetch(pf+128*(8*sl+v)+64,_MM_HINT_T1);}
   b3c16(s?cv+8*sl:il,m,ZV,8*w,B3K|(s==0?B3S:w==4?B3E|B3R:0),cv+8*sl,0);}
  if(w==4){V o[16],u[16]; for(int j=0;j<6;j++)b3c16(iv,cv+16*j,ZV,64,B3K|B3S|B3E|B3R,cv+64+8*j,0); b3c16(iv,cv+96,ZV,64,B3K|B3S|B3E|B3R,o,0); b3t16((u8*)o,64,u); for(int l=0;l<16;l++)memcpy(NH[0]+32*(R+l),u+l,32);}}}
#ifndef PFD
#define PFD 16
#endif
void pc_commit(Tr*t,const V*IN){double t0=now(); int T1=LB-P2,f8; long st=(8L<<T1)+8,nb=1L<<P2,os=(8L*SL+8)<<P2;
 for(long lo=0;lo<nb;lo++)for(int s=0;s<=SL;s++){int w=s<SL?8:4;
  for(long h=0;h<1L<<T1;h++){long r=(h<<P2)+lo; const V*q=IN+(r/RPT*PCH*RPT+r%RPT)*25*NA0; V*o=TB+8*h;
   if(s<SL){const V*pq=r%RPT==RPT-1&&s>SL-3?q+PCH*1600-1600+25*NA0+8*(s-SL+2):q+s*8+PFD+(s>SL-3?NA0:0); q+=s/3*25+s%3*8; for(int i=0;i<8;i++){UN for(int c=0;c<PCH;c++)_mm_prefetch((char*)(pq+1600*c+i),_MM_HINT_T1); topr(q+i,1600,o+i,st);}}
   else{V y[PCH][4]; for(int c=0;c<PCH;c++){V a[4]; UN for(int i=0;i<NA0;i++)a[i]=_mm512_shuffle_epi8(q[1600*c+25*i+24],L24[0]); // word k = bytes (k,4+k)
    UN for(int k=0;k<4;k++){V x=ZV; UN for(int i=0;i<NA0;i++)x=_mm512_mask_mov_epi16(x,0x11111111u<<i,_mm512_rolv_epi64(a[i],BQ((16*(i-k))&63))); y[c][k]=x;}} for(int i=0;i<4;i++)topr(y[0]+i,4,o+i,st);}}
  for(int c=0;c<nco[0];c++){V*p=TB+c*st,*o=EP(((long)c<<LB)+lo,s); f8=T1>=3&&(c+1<<T1)<=256; rec(p,T1,c<<T1,w,T1>=3?3:0);
   if(f8)for(long h=0;h<1L<<T1;h+=8){int x=(c<<T1)+h; for(int v=0;v<w;v++){V a[8]; UN for(int i=0;i<8;i++)a[i]=p[8*(h+i)+v]; UN for(int k=2;k>=0;k--)UN for(int i=0;i<8;i++)if(!(i>>k&1)){B1(a[i],a[i+(1<<k)],BQ(M1[(x>>k)+(i>>k)]))} UN for(int i=0;i<8;i++)_mm512_stream_si512(o+(h+i)*os+v,a[i]);}}
   else if(T1>=3)for(long h=0;h<1L<<T1;h+=8){tl((c<<T1)+h,3); for(int v=0;v<w;v+=2){V a[8],b[8]; UN for(int i=0;i<8;i++)a[i]=p[8*(h+i)+v],b[i]=p[8*(h+i)+v+1]; R8(1) UN for(int i=0;i<8;i++)_mm512_stream_si512(o+(h+i)*os+v,a[i]),_mm512_stream_si512(o+(h+i)*os+v+1,b[i]);}}
   else for(long h=0;h<1L<<T1;h++)for(int i=0;i<w;i++)_mm512_stream_si512(o+h*os+i,p[8*h+i]);}}
 _mm_sfence(); double t1=now(); pc_tm[0]=t1-t0; if(pc_cheat==3)for(long b=0;b<nco[0]<<T1;b+=3)((u8*)EP(b<<P2,5))[77]^=1+rand()%255;
 for(int i=0;i<8;i++)iv[i]=_mm512_set1_epi32(KN[i]),il[i]=_mm512_set1_epi32(KL[i]);
 for(long b=0;b<(long)nco[0]<<T1;b++){tl(b<<P2,P2); for(int s=0;s<SL;s++)blk(b,s,8); blk(b,SL,4);}
 up(NH[0],(long)nco[0]<<LB,LB); u8 rt[32]; top(toplev(0),nco[0],rt); tr_sendb(t,rt,32); pc_tm[1]=now()-t1;}
static void leaf0(long pos,u64*o){long row=pos>>3; for(int s=0;s<=SL;s++)for(int v=0;v<(s<SL?8:4);v++)o[8*s+v]=((u64*)(EP(row&~7L,s)+8*(pos&7)+v))[row&7];}
#include <math.h>
#ifndef LR1
#define LR1 2
#endif
#ifndef LR2
#define LR2 3
#endif
#ifndef GQU
#define GQU 16
#endif
#ifndef FIN
#define FIN 2048
#endif
#ifndef FB1
#define FB1 4
#endif
#ifndef FB2
#define FB2 (5-FB0)
#endif
#ifndef GQ0
#define GQ0 18
#endif
void pc_init(int ln){f_init(); b3(KL,32,"batch pcs leaf",14); b3(KN,32,"batch pcs nodes",15); LN=ln; LB=LN+3-FB0; P2=LB<8?LB:8; int k=LB+3; fb[0]=FB0; lr[0]=1; lk[0]=k; NLV=1;
 while(k>LN-3||((PCH<<k)>FIN&&k>=5)){int l=NLV++; fb[l]=l==1?FB1:l==2?FB2:3; lr[l]=l==1?LR1:LR2; k-=fb[l]; lk[l]=k;}
 for(int l=0;l<NLV;l++){nco[l]=l?PCH<<lr[l]:NCO0; long n=(long)nco[l]<<lk[l]; gq[l]=l?GQU:GQ0; gf[l]=ceil(log2(n+4.)); double ls=0;
#ifndef GAPN // fold grinding capped at 13 bits; the query count takes a small slack
  if(gf[l]>13)gf[l]=13,ls=(fb[l]+!l)/8192.;
#endif
  tq[l]=ceil((128.01-gq[l])/-log2((1+1.*PCH/nco[l])/2+1./n+ls)); if(tq[l]>512||nco[l]>512||lk[l]<2)abort(); NH[l]=big(64*(l?n:n/8)+4096); if(l)EL[l]=big((16L<<(PLC+lr[l]+lk[l]+fb[l]))+4096);}
 long ni=(long)PCH<<(LN+6),nr=(long)nco[0]<<LB; E0=big(nr*(SL+1)*512+(1<<20)); N0=big(nr/16*112*64); TB=big(((512L<<(LB-P2))+512)*(NCO0+1)); DT=big(16*ni);AT=big(16*ni);D2=big(8*ni);A2=big(8*ni); SB=big(16L<<(PLC+LB+3));
 static LM co; for(int i=0;i<128;i++){F x=CB[i&7]; if(i&8)x=fm(x,CB[8]); if(i&16)x=fm(x,CB[16]); TF[i]=fm(x,uf((u128)1<<(i>>5)));} if(!lm_inv(TF,inv))abort(); lm_make(&co,inv);
 for(int h=0;h<3;h++)for(int a=0;a<256;a++)for(int j=0;j<4;j++){u8 c[8],d[8]; for(int b=0;b<8;b++){c[b]=fu(lm_ap(&co,fm(om(a<<8*h),TF[8*(j&1)+b])))>>8*(j/2); d[b]=fu(lm_ap(&co,fm(fm(WF[a],CB[15]),TF[8*(j&1)+b])))>>8*(j/2);} TW[h][a][j]=mat_cols(c); MC[a][j]=mat_cols(d); M1[a]=TW[0][a][0];}
 for(int L=0;L<3;L++)for(int q=0;q<1<<L;q++)for(int j=0;j<4;j++)for(int r=0;r<8;r++)((u64*)&TV[(1<<L)-1+q][j])[r]=TW[0][(r<<(L+1))+2*q][j];
 for(int i=0;i<64;i++)((u8*)&PM)[i]=i%8*8+i/8,((u8*)&PK)[i]=i%16*4+i/16,((u8*)L24)[i]=(i&8)+(i&7)/2+4*(i&1);}
// keyed BLAKE3 of one chunk
static void kh(const u32*key,const void*in,int n,u8*o){u32 cv[16],m[16],fl=B3S|B3K; const u8*p=in; memcpy(cv,key,32); for(;n>64;n-=64,p+=64,fl=B3K){memcpy(m,p,64); b3c(cv,m,0,64,fl,cv);} memset(m,0,64); memcpy(m,p,n); b3c(cv,m,0,n,fl|B3E|B3R,cv); memcpy(o,cv,32);}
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
static F W0[1600],ALP[179],RS[40]; static int NR_; static LM PH;
static void coins(Tr*t){tr_xof(t,gf[0],ALP,179); for(int i=0;i<1600;i++){int L=i/64,j=i/8%8,b=i%8; W0[i]=L<24?fm(ALP[129+L/4*8+j],TF[8*(L%4)+b]):fm(ALP[177+j/4],TF[8*(j%4)+b]);} lm_make(&PH,ALP+1); NR_=0;}
static F DL;
static F rnd(Tr*t,F*c,int g,F*v){if(pc_cheat==1||pc_cheat==2&&NR_==2)c[1]=fx(c[1],DL); tr_send(t,c,2); F r=RS[NR_++]=tr_ch(t,g); if(v)*v=fx(c[0],fm(r,fx(fx(*v,c[1]),fm(r,c[1])))); return r;}
static int cmpu(const void*a,const void*b){return *(u32*)a<*(u32*)b?-1:*(u32*)a>*(u32*)b;}
static u32 QP[8][512]; static F QB[8][512]; static int QN[8];
static void query(Tr*t,int l){F o[800]; int n=tq[l],k=0; tr_xof(t,gq[l],o,n+n/2+1); u32*q=QP[l]; for(int i=0;i<n;i++)q[i]=((u64*)(o+n))[i]%((u64)nco[l]<<lk[l]); qsort(q,n,4,cmpu); for(int i=0;i<n;i++)if(!k||q[k-1]!=q[i])q[k++]=q[i]; QN[l]=k; memcpy(QB[l],o,16*k);}
static int paths(Tr*t,int l,u8(*d)[32],const u8*root){u32 q[512]; int n=QN[l]; memcpy(q,QP[l],4*n); u8 m[64];
 for(int v=0;v<lk[l];v++){int k=0; for(int i=0;i<n;i++){int s=q[i]&1; if(t->ver)memcpy(m+32*s,d[i],32); if(!s&&i+1<n&&q[i+1]==q[i]+1){i++; if(t->ver)memcpy(m+32,d[i],32);} else{if(!t->ver)node(l,v,q[i]^1,m+32*!s); tr_raw(t,m+32*!s,32);} if(t->ver)kh(KN,m,64,d[k]); q[k++]=q[i]>>1;} n=k;}
 u8 tp[32*512+1]; for(int c=0,i=0;c<nco[l];c++){if(i<n&&q[i]==c){if(t->ver)memcpy(tp+32*c,d[i],32); i++;} else{if(!t->ver)node(l,lk[l],c,tp+32*c); tr_raw(t,tp+32*c,32);}} if(!t->ver)return 1; top(tp,nco[l],m); return !memcmp(m,root,32);}
// o[I]=sum_q b_q X_I(omega_(q>>sh)), I<2^k, queries inside the block at base
static void tq_(F*o,int k,u32 base,const u32*q,const F*b,int n,int sh){if(n==1||!k){o[0]=b[0]; for(int i=1;i<n;i++)o[0]=fx(o[0],b[i]); for(int j=0;j<k;j++){F s=om(q[0]>>sh>>j); long h=1L<<j; if(h<4)for(int i=0;i<h;i++)o[h+i]=fm(o[i],s); else{V S=BF(s),S1=x64(S); for(long i=0;i<h;i+=4)VS(o+h+i,vf(VL(o+i),S,S1));}} return;}
 long h=1L<<(k-1); int m=0; while(m<n&&(q[m]>>sh)<base+h)m++; if(m)tq_(o,k-1,base,q,b,m,sh); else memset(o,0,16*h); if(m<n)tq_(o+h,k-1,base+h,q+m,b+m,n-m,sh); else memset(o+h,0,16*h);
 F s=om(base>>(k-1)); if(h<4)for(int i=0;i<h;i++){o[i]=fx(o[i],o[h+i]); o[h+i]=fx(o[h+i],fm(s,o[i]));} else{V S=BF(s),S1=x64(S); if(base)for(long i=0;i<h;i+=4){V x=vx(VL(o+i),VL(o+h+i)); VS(o+i,x); VS(o+h+i,vx(VL(o+h+i),vf(x,S,S1)));} else for(long i=0;i<h;i+=4)VS(o+i,vx(VL(o+i),VL(o+h+i)));}}
static void addq(F*A,int l,int k,const F*b,int sh){int kb=PLC+k,n=QN[l]; const u32*q=QP[l]; for(int i=0;i<n;){int j=i; u32 bl=q[i]>>sh>>kb; while(j<n&&(q[j]>>sh>>kb)==bl)j++; tq_(SB,kb,bl<<kb,q+i,b+i,j-i,sh); for(long x=0;x<(long)PCH<<k;x++)A[x]=fx(A[x],SB[x]); i=j;}}
static void kf(V*p,int wv,int k,u32 base,long nz,long no){if(!k||no<=0)return; long h=1L<<(k-1),s=h*wv,a=nz>h?(nz-h)*wv:0,z=nz<h?nz:h; V t=BF(om(base>>(k-1))),t1=x64(t);
 if(no>h){if(base)for(long i=0;i<a;i++){V x=vx(p[i],vf(p[i+s],t,t1)); p[i]=x; p[i+s]=vx(p[i+s],x);} else for(long i=0;i<a;i++)p[i+s]=vx(p[i+s],p[i]); if(z*wv>a)memcpy(p+s+a,p+a,64*(z*wv-a));} else for(long i=0;i<a;i++)p[i]=vx(p[i],vf(p[i+s],t,t1));
 kf(p,wv,k-1,base,z,no<h?no:h); kf(p+s,wv,k-1,base+h,z,no-h);}
static void hl(int l,int wv,long i,long n){ V k[8],w[16],o[16],u[16]; for(int i=0;i<8;i++)k[i]=_mm512_set1_epi32(KL[i]);
 for(;i<n;i+=16){for(int j=0;j<wv;j++){b3t16((u8*)EL[l]+64*(wv*i+j),64*wv,w); b3c16(j?o:k,w,ZV,64,B3K|(j?0:B3S)|(j==wv-1?B3E|B3R:0),o,0);} b3t16((u8*)o,64,u); for(int j=0;j<16&&i+j<n;j++)memcpy(NH[l]+32*(i+j),u+j,32);}}
static int kl;
// 16-element leaves are stored as 4 byte planes in the basis TF: byte 64k+4e+j = coordinate byte 4j+k of element e
static void kg(V*p,int k,u32 base,long nz,long no){if(!k||no<=0)return; if(kl&&k<12){int l=kl; kl=0; kg(p,k,base,nz,no); hl(kl=l,4,base,base+(no<1<<k?no:1<<k)); return;} long h=1L<<(k-1),s=4*h,a=nz>h?(nz-h)*4:0,z=nz<h?nz:h; u32 x=base>>(k-1); V t[3][4]; tw(x,t[0]);
 if(k>1&&nz==2*h&&no>=nz){tw(2*x,t[1]);tw(2*x+2,t[2]); s/=2; for(long i=0;i<s;i+=4){V y[16]; UN for(int j=0;j<16;j++)y[j]=p[i+j/4*s+j%4]; b4(y,y+8,t[0],x>>16);b4(y+4,y+12,t[0],x>>16);b4(y,y+4,t[1],x>>15);b4(y+8,y+12,t[2],x>>15); UN for(int j=0;j<16;j++)p[i+j/4*s+j%4]=y[j];} if(k>2)for(int i=0;i<4;i++)kg(p+i*s,k-2,base+i*h/2,h/2,h/2); return;}
 for(long i=0;i<a;i+=4)b4(p+i,p+i+s,t[0],x>>16); if(no>h&&4*z>a)memcpy(p+s+a,p+a,64*(4*z-a)); kg(p,k-1,base,z,no<h?no:h); kg(p+s,k-1,base+h,z,no-h);}
#define LO_ _mm512_setr_epi64(0,2,4,6,8,10,12,14)
#define HI_ _mm512_setr_epi64(1,3,5,7,9,11,13,15)
static void commitl(Tr*t,int l,const F*D){int wv=1<<(fb[l]-2); long m=(long)PCH<<lk[l],n=m<<lr[l]; if(wv==4){static V M[32]; mkm(M,inv,2); for(long i=0;i<4*m;i+=4){V y[4],*d=(V*)D+i,*o=(V*)EL[l]+i; UN for(int j=0;j<4;j+=2){V z[2]={_mm512_permutex2var_epi64(d[j],LO_,d[j+1]),_mm512_permutex2var_epi64(d[j],HI_,d[j+1])}; lin(z,2,M,y+j);} UN for(int j=0;j<4;j++)y[j]=_mm512_permutexvar_epi8(PK,y[j]);
   V a=_mm512_shuffle_i64x2(y[0],y[1],0x88),b=_mm512_shuffle_i64x2(y[0],y[1],0xdd),c=_mm512_shuffle_i64x2(y[2],y[3],0x88),e=_mm512_shuffle_i64x2(y[2],y[3],0xdd); o[0]=_mm512_shuffle_i64x2(a,c,0x88);o[1]=_mm512_shuffle_i64x2(b,e,0x88);o[2]=_mm512_shuffle_i64x2(a,c,0xdd);o[3]=_mm512_shuffle_i64x2(b,e,0xdd);} kl=l; kg((V*)EL[l],PLC+lr[l]+lk[l],0,m,n);}
 else{memcpy(EL[l],D,64*wv*m); kf((V*)EL[l],wv,PLC+lr[l]+lk[l],0,m,n); hl(l,wv,0,n);}
 up(NH[l],n,lk[l]); u8 rt[32]; top(toplev(l),nco[l],rt); tr_sendb(t,rt,32);}
#define EV(p) _mm512_shuffle_i64x2(VL(p),VL((p)+4),0x88)
#define OD(p) _mm512_shuffle_i64x2(VL(p),VL((p)+4),0xdd)
void pc_open(Tr*t,const V*IN,const Wt*w1,const Wt*w2){double t0=now(),t1; coins(t); t1=now(); pc_tm[2]=t1-t0; static V M[400],MP[32]; mkm(M,W0,25); mkm(MP,ALP+1,2); int NE=LN-3+PLC; F*e1=malloc(32L<<NE),*e2=e1+(1L<<NE),c[2]; eqt(w1->r,NE,e1); eqt(w2->r,NE,e2);
 V c0[3]={ZV,ZV,ZV},c2[3]={ZV,ZV,ZV}; long nt=(long)PCH<<(LN-3);
 for(long ti=0;ti<nt;ti++){long h=ti/PCH,ch=ti%PCH,e=(h<<PLC)+ch,o=((ch<<(LN-3))+h)*128; V x1=BF(e1[e]),x2=BF(ch<CHL?fm(e2[e],ALP[0]):F0),*d=(V*)DT+o,*a=(V*)AT+o;
  for(int g=0;g<64;g++){const V*q=IN+(ti*64+g)*25; UN for(int i=0;i<25;i++)_mm_prefetch((char*)(q+100+i),_MM_HINT_T0); lin(q,25,M,d+2*g);}
  for(int g=0;g<64;g++){V y[2],z[2]; UN for(int i=0;i<2;i++){V s[3]={ZV,ZV,ZV}; MAC(s,x1,VL(w1->in+8*g+4*i)) MAC(s,x2,VL(w2->in+8*g+4*i)) y[i]=rd3(s);} z[0]=_mm512_permutex2var_epi64(y[0],_mm512_setr_epi64(0,2,4,6,8,10,12,14),y[1]); z[1]=_mm512_permutex2var_epi64(y[0],_mm512_setr_epi64(1,3,5,7,9,11,13,15),y[1]); lin(z,2,MP,a+2*g);}
  for(int g=0;g<128;g+=4)UN for(int i=0;i<2;i++){MAC(c0,a[g+i],d[g+i]) MAC(c2,vx(a[g+i],a[g+i+2]),vx(d[g+i],d[g+i+2]))}}
 free(e1); c[0]=vh(rd3(c0));c[1]=vh(rd3(c2)); pc_tm[3]=now()-t1; t1=now(); V r1,r=BF(rnd(t,c,gf[0],0)); r1=x64(r); for(int i=0;i<3;i++)c0[i]=c2[i]=ZV;
 if(FB0==2){for(long i=0;i<nt*16;i++){V*d=(V*)DT+8*i,*a=(V*)AT+8*i,x[4],y[4]; UN for(int j=0;j<4;j++){int k=j/2*4+j%2; x[j]=vx(d[k],vf(vx(d[k],d[k+2]),r,r1)); y[j]=vx(a[k],vf(vx(a[k],a[k+2]),r,r1));} UN for(int j=0;j<4;j++)((V*)DT)[4*i+j]=x[j],((V*)AT)[4*i+j]=y[j]; UN for(int j=0;j<2;j++){MAC(c0,x[j],y[j]) MAC(c2,vx(x[j],x[j+2]),vx(y[j],y[j+2]))}}
 c[0]=vh(rd3(c0));c[1]=vh(rd3(c2)); r=BF(rnd(t,c,gf[0],0)); r1=x64(r);}
 for(long i=0;i<nt*RPT;i++){V*d=(V*)DT+4*i,*a=(V*)AT+4*i; UN for(int j=0;j<2;j++){((V*)D2)[2*i+j]=vx(d[j],vf(vx(d[j],d[j+2]),r,r1)); ((V*)A2)[2*i+j]=vx(a[j],vf(vx(a[j],a[j+2]),r,r1));}}
 pc_tm[4]=now()-t1; pc_tm[5]=pc_tm[6]=pc_tm[7]=0; long m=nt*8*RPT;
 for(int l=0;l<NLV;l++){t1=now(); extern void pc_hook(int,F*,F*,long); if(pc_cheat>=4)pc_hook(l,D2,A2,m); if(l+1<NLV)commitl(t,l+1,D2); else tr_send(t,D2,m); pc_tm[5]+=now()-t1; t1=now(); query(t,l);
  for(int i=0;i<QN[l];i++)if(l)tr_raw(t,EL[l]+((long)QP[l][i]<<fb[l]),16<<fb[l]); else{u64 b[104]; leaf0(QP[0][i],b); tr_raw(t,b,LF0);} paths(t,l,0,0); pc_tm[6]+=now()-t1; t1=now(); if(l+1==NLV)break;
  addq(A2,l,lk[l],QB[l],0); for(int k=0;k<fb[l+1];k++,m/=2){for(int i=0;i<3;i++)c0[i]=c2[i]=ZV; for(long i=0;i<m;i+=8){V a=EV(A2+i),d=EV(D2+i); MAC(c0,a,d) MAC(c2,vx(a,OD(A2+i)),vx(d,OD(D2+i)))} c[0]=vh(rd3(c0));c[1]=vh(rd3(c2)); r=BF(rnd(t,c,gf[l+1],0)); r1=x64(r);
   for(long i=0;i<m;i+=8){V a=EV(A2+i),d=EV(D2+i),a1=OD(A2+i),d1=OD(D2+i); VS(A2+i/2,vx(a,vf(vx(a,a1),r,r1))); VS(D2+i/2,vx(d,vf(vx(d,d1),r,r1)));}} pc_tm[7]+=now()-t1;}}
#ifndef PC_HOOK
void pc_hook(int l,F*D,F*A,long m){}
#endif
static u8 RT[8][32]; void pc_vroot(Tr*t){tr_sendb(t,RT[0],32);}
AI F mx(F a){F c=_mm_srli_epi64(a,63); return fx(fx(_mm_slli_epi64(a,1),_mm_slli_si128(c,8)),_mm_clmulepi64_si128(c,_mm_set_epi64x(0,0x87),1));}
int pc_verify(Tr*t,const Wt*w1,const F*s1,const Wt*w2,const F*s2){coins(t); F v=F0,c[2],e[512],sy[4][256]; static F Df[4096],Af[4096],wl[200],y[200]; static u8 d[512][32]; for(int i=0;i<1600;i++)v=fx(v,fm(W0[i],lm_ap(&PH,fx(s1[i],fm(ALP[0],s2[i])))));
 for(int k=0;k<4;k++){sy[k][0]=F0; for(int x=1;x<256;x++)sy[k][x]=fx(sy[k][x&(x-1)],TF[8*k+__builtin_ctz(x)]);} int kfin=lk[NLV-1],mf=PCH<<kfin,r0[8];
 for(int l=0;l<NLV;l++){for(int k=0;k<fb[l];k++)rnd(t,c,gf[l],&v); r0[l]=NR_; if(l+1<NLV)tr_sendb(t,RT[l+1],32); else tr_send(t,Df,mf); query(t,l); eql(RS+NR_-fb[l],fb[l],e);
  if(fb[l]==4)for(int i=0;i<64;i++)wl[i]=fm(e[i/4],uf(1<<i%4));
  if(!l){for(int i=0;i<48*NA0;i++)wl[i]=fm(e[i/48],ALP[129+i%48]); for(int i=0;i<8;i++)wl[48*NA0+i]=i<2*NA0?fm(e[i/2],ALP[177+i%2]):F0;}
  for(int i=0;i<QN[l];i++){F b[52],x; int n=l?16<<fb[l]:LF0; tr_raw(t,b,n); kh(KL,b,n,d[i]); if(fb[l]==4){u8*q=(u8*)b; for(int j=0;j<64;j++,q++)y[j]=fx(fx(sy[0][q[0]],sy[1][q[64]]),fx(sy[2][q[128]],sy[3][q[192]])); x=fdot(y,wl,64);} else if(l)x=fdot(b,e,1<<fb[l]); else{u8*p=(u8*)b; for(int j=0;j<LF0/4;j++){u8*q=p+j/8*32+j%8; y[j]=fx(fx(sy[0][q[0]],sy[1][q[8]]),fx(sy[2][q[16]],sy[3][q[24]]));} x=fdot(y,wl,LF0/4);} v=fx(v,fm(QB[l][i],x));}
  if(!paths(t,l,d,RT[l])||t->bad)return 0;}
 memset(Af,0,sizeof Af); for(int l=0;l<NLV;l++){int sh=NR_-r0[l]; for(int i=0;i<QN[l];i++){F x=QB[l][i]; for(int j=0;j<sh;j++)x=fm(x,fx(F1,fm(RS[r0[l]+j],fx(F1,om(QP[l][i]>>j))))); e[i]=x;} addq(Af,l,kfin,e,sh);}
 F p[9]; for(int i=0;i<9;i++)p[i]=RS[i<3?i+FB0:i<3+FB0?i-3:i]; eql(p,9,e); static V MP[32]; mkm(MP,ALP+1,2);
 for(int k=0;k<2;k++){const Wt*w=k?w2:w1; static V z[128],o[128]; static LM ps; F col[128],eh[1024],ec[64]; for(int i=0;i<512;i++){F x=k?fm(ALP[0],w->in[i]):w->in[i]; ((u64*)(z+i/8*2))[i%8]=fu(x); ((u64*)(z+i/8*2+1))[i%8]=fu(x)>>64;}
  for(int i=0;i<128;i++){for(int g=0;g<128;g+=2){lin(z+g,2,MP,o+g); V a=z[g],b=z[g+1]; z[g]=vx(_mm512_slli_epi64(a,1),_mm512_and_si512(_mm512_srai_epi64(b,63),BQ(0x87))); z[g+1]=vx(_mm512_slli_epi64(b,1),_mm512_srli_epi64(a,63));} col[i]=fdot((F*)o,e,512);}
  lm_make(&ps,col); for(int j=9;j<NR_;j++){F x=w->r[LN-4-(j-9)]; for(int i=0;i<128;i++){F a=lm_ap(&ps,x); col[i]=fx(fm(fx(F1,RS[j]),col[i]),a); x=mx(x);} lm_make(&ps,col);}
  eqt(w->r,kfin,eh); eqt(w->r+LN-3,PLC,ec); for(int i=0;i<(k?CHL<<kfin:mf);i++)Af[i]=fx(Af[i],lm_ap(&ps,fm(ec[i>>kfin],eh[i&((1<<kfin)-1)])));}
 for(int i=0;i<mf;i++)v=fx(v,fm(Af[i],Df[i])); return fz(v)&&!t->bad;}
// the parameters of the commitment, for a transcript's first query
void pc_params(u32*o){*o++=NLV; for(int l=0;l<8;l++){int*p[7]={fb,lr,tq,gq,gf,lk,nco}; for(int k=0;k<7;k++)*o++=l<NLV?p[k][l]:0;}}
