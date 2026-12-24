// kernels.h: field, transform and permutation kernels
#include "field.h"
#define IOTA16 _mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)
#ifndef PN
#define PN 0
#endif
#include <algorithm>
constexpr int NL=26,M2=32,L2_=5;
#define PFT(p) _mm_prefetch((const char*)(p),_MM_HINT_T1)
static V YS[4][5],BI[4]; // fast scalar product in the tower
template<int n> AI V ymul(V x){V r=vx(gm(_mm512_shuffle_epi8(x,YS[n][4]),VB0),_mm512_shuffle_epi8(x,YS[n][0])); UN for(int i=1;i<=n;i++)r=vx(r,_mm512_shuffle_epi8(x,YS[n][i])); return r;}
AI K smf(K a,K b){V x=_mm512_broadcast_i32x4(a),y=_mm512_broadcast_i32x4(b); x=_mm512_mask_mov_epi64(x,0xcc,ymul<0>(x)); x=_mm512_mask_mov_epi64(x,0xf0,ymul<1>(x)); V u=vx(gm(x,_mm512_shuffle_epi8(y,BI[0])),ymul<2>(gm(x,_mm512_shuffle_epi8(y,BI[1])))),v=vx(gm(x,_mm512_shuffle_epi8(y,BI[2])),ymul<2>(gm(x,_mm512_shuffle_epi8(y,BI[3])))); return l4(vx(u,ymul<3>(v)));}
static void smf_init(){for(int n=0;n<4;n++){u8 t[5][16]; int c[16]={}; memset(t,0x80,80); for(int q=0;q<16;q++){alignas(16) u8 a[16]={},b[16]={},o[16]; a[1<<n]=1;b[q]=1; _mm_store_si128((K*)o,sm(*(K*)a,*(K*)b)); for(int p=0;p<16;p++)if(o[p]==1)t[c[p]++][p]=q; else if(o[p])t[4][p]=q;} for(int i=0;i<5;i++)YS[n][i]=_mm512_broadcast_i32x4(_mm_loadu_si128((K*)t[i])); u8 s[64]; for(int i=0;i<64;i++)s[i]=4*n+(i>>4); BI[n]=VL(s);}
 K a=_mm_set_epi64x(0x123456789abcdefULL,0xfedcba9876543211ULL),b=sm(a,a); b=sm(b,kx(a,b)); if(!kz(kx(sm(a,b),smf(a,b)))){puts("smf");exit(1);}}
#define sm smf
static BM TB[32768];
template<int NBL,int TP> AI void q8(V*r,int q){UN for(int kk=0;kk<3;kk++){int k=TP?kk:2-kk; UN for(int h=0;h<(4>>k);h++){const BM&m=TB[(q>>(k+1))+h]; UN for(int i=0;i<(1<<k);i++){V*x=r+2*((h<<(k+1))+i),*y=x+(2<<k);
  if(TP==2){x[0]=vx(x[0],y[0]),x[1]=vx(x[1],y[1]); if(k<NBL)bma(x[0],x[1],m,y[0],y[1]); else y[0]=vx(y[0],af(x[0],m.a)),y[1]=vx(y[1],af(x[1],m.a));}
  else{if(TP)y[0]=vx(y[0],x[0]),y[1]=vx(y[1],x[1]); if(k<NBL)bma(y[0],y[1],m,x[0],x[1]); else x[0]=vx(x[0],af(y[0],m.a)),x[1]=vx(x[1],af(y[1],m.a)); if(!TP)y[0]=vx(y[0],x[0]),y[1]=vx(y[1],x[1]);}}}}}
template<int NBL,int TP> NI void p8(const V*s,V*d,int k,int q){long st=2L<<k; for(long i=0;i<st;i+=2){V r[16]; UN for(int j=0;j<16;j++)r[j]=s[i+st*(j>>1)+(j&1)]; q8<NBL,TP>(r,q); UN for(int j=0;j<16;j++)d[i+st*(j>>1)+(j&1)]=r[j];}}
template<int TP> AI void p8x(const V*s,V*d,int k,int base){int q=base>>k; if(q<256)p8<0,TP>(s,d,k,q); else if(q<512)p8<1,TP>(s,d,k,q); else if(q<1024)p8<2,TP>(s,d,k,q); else p8<3,TP>(s,d,k,q);} // levels k+2..k on 8<<k elements
template<int NBL,int TP> NI void l8(const V*s,V*d,int q,int n){for(int i=0;i<n;i++,s+=16,d+=16,q+=8){V r[16]; UN for(int j=0;j<16;j++)r[j]=s[j]; q8<NBL,TP>(r,q); UN for(int j=0;j<16;j++)d[j]=r[j];}}
template<int TP> AI void l8x(const V*s,V*d,int q,int n){if(q<256)l8<0,TP>(s,d,q,n); else if(q<512)l8<1,TP>(s,d,q,n); else if(q<1024)l8<2,TP>(s,d,q,n); else l8<3,TP>(s,d,q,n);}
template<int TP> static void p1(const V*s,V*d,int k,int base){const BM&m=TB[base>>(k+1)]; long st=2L<<k; if(base>>k<256){for(long i=0;i<st;i++){V x=s[i],y=s[i+st]; if(TP==2){x=vx(x,y);y=vx(y,af(x,m.a));}else if(TP)IB(x,y,m.a) else BF(x,y,m.a) d[i]=x;d[i+st]=y;} return;} for(long i=0;i<st;i+=2){V x0=s[i],x1=s[i+1],y0=s[i+st],y1=s[i+st+1];
  if(TP==2){x0=vx(x0,y0);x1=vx(x1,y1);bma(x0,x1,m,y0,y1);} else{if(TP)y0=vx(y0,x0),y1=vx(y1,x1); bma(y0,y1,m,x0,x1); if(!TP)y0=vx(y0,x0),y1=vx(y1,x1);} d[i]=x0;d[i+1]=x1;d[i+st]=y0;d[i+st+1]=y1;}}
template<int TP> static void ft(const V*s,V*d,int m,int base){if(m==3){l8x<TP>(s,d,base,1);return;} if(m==6){if(!TP){p8x<0>(s,d,3,base); l8x<0>(d,d,base,8);}else{l8x<TP>(s,d,base,8); p8x<TP>(d,d,3,base);} return;}
 int e=m%3?1:3,k=m-e; if(!TP){if(e==1)p1<0>(s,d,k,base); else p8x<0>(s,d,k,base); s=d;} for(int i=0;i<(1<<e);i++)ft<TP>(s+((2L*i)<<k),d+((2L*i)<<k),k,base+(i<<k)); if(TP){if(e==1)p1<TP>(d,d,k,base); else p8x<TP>(d,d,k,base);}}
AI V rz(V a,int r){return r&63?_mm512_permutexvar_epi8(ROT[r&63],a):a;}
AI void lin(const V*A,long s,V*B,long t){V C[5]; UN for(int x=0;x<5;x++)C[x]=vx3(vx3(A[x*s],A[(x+5)*s],A[(x+10)*s]),A[(x+15)*s],A[(x+20)*s]);
 UN for(int x=0;x<5;x++){V D=rz(C[(x+1)%5],1); UN for(int y=0;y<5;y++)B[PIx(x,y)*t]=rz(vx3(A[(x+5*y)*s],D,C[(x+4)%5]),RHO[x+5*y]);}}
AI void linv(const V*B,long s,V*A){V P[5],C[5]; UN for(int x=0;x<5;x++)UN for(int y=0;y<5;y++)A[x+5*y]=rz(B[PIx(x,y)*s],64-RHO[x+5*y]);
 UN for(int x=0;x<5;x++)P[x]=vx3(vx3(A[x],A[x+5],A[x+10]),A[x+15],A[x+20]); UN for(int x=0;x<5;x++)C[x]=vx3(P[x],P[(x+2)%5],P[(x+3)%5]);
 UN for(int i=0;i<6;i++){V D[5]; UN for(int x=0;x<5;x++)D[x]=vx3(C[x],C[(x+5*16-(1<<i))%5],rz(C[(x+(1<<i))%5],1<<i)); UN for(int x=0;x<5;x++)C[x]=D[x];}
 UN for(int x=0;x<5;x++)C[x]=vx(C[x],P[x]); UN for(int l=0;l<25;l++)A[l]=vx(A[l],C[l%5]);}
#define N1(i) ((i)/5*5+((i)+1)%5)
#define N2(i) ((i)/5*5+((i)+2)%5)
static constexpr u64 G2[8]={0x0102040810204080ULL,0x8081028488102040ULL,0x40c08142c4881020ULL,0x2060c0a162c48810ULL,0x103060d0b162c488ULL,0x889830e858b162c4ULL,0xc44c98f42c58b162ULL,0x62a64cfa962c58b1ULL};
AI V pk4(const V*a,long s=1){return vx(vx3(a[0],af(a[s],G2[1]),af(a[2*s],G2[2])),af(a[3*s],G2[3]));}
AI V pk8(const V*a,V r,long s=1){r=vx3(r,a[0],af(a[s],G2[1])); r=vx3(r,af(a[2*s],G2[2]),af(a[3*s],G2[3])); r=vx3(r,af(a[4*s],G2[4]),af(a[5*s],G2[5])); return vx3(r,af(a[6*s],G2[6]),af(a[7*s],G2[7]));}
AI void chi(const V*B,V*A,int n=25){UN for(int i=0;i<25;i++)if(i<n)A[i]=vx3(B[i],B[N2(i)],gm(B[N1(i)],B[N2(i)]));}
AI V bz(V a,int z){return _mm512_permutexvar_epi8(_mm512_set1_epi8(z),a);}
AI void chv(const V*y,V*X){UN for(int r=0;r<25;r+=5){V c[5]; UN for(int i=0;i<5;i++)c[i]=vx3(y[r+i],y[N2(r+i)],gm(y[N1(r+i)],y[N2(r+i)])); UN for(int i=0;i<5;i++)X[r+i]=vx3(y[r+i],c[(i+2)%5],gm(y[N1(r+i)],c[(i+2)%5]));}}
template<int P> AI void ac8(const V*v,const u64*m,V*c){V t[8],e[27]; part<P>(v,t); ex8<0>(t,e); m+=27*P; UN for(int k=0;k<9;k++){c[2*k]=vx3(c[2*k],af(e[3*k],m[3*k]),af(e[3*k+1],m[3*k+1])); c[2*k+1]=vx3(c[2*k+1],af(e[3*k],m[3*k+1]),af(e[3*k+1],m[3*k+2]));}}
NI void lac(const V*RS v,const SE*RS s,V*RS c){ac8<0>(v,s->m,c); ac8<1>(v,s->m,c+18); ac8<2>(v,s->m,c+36);}
NI void lfin(const V*RS c,V*RS o){V z2[8],z1[8]; lz8(c+18,z2); lz8(c,o); UN for(int i=0;i<8;i++)o[i]=vx(o[i],z2[i]); lz8(c+36,z1); hi16(z1,o,z2,o+8);}
AI void g8k(V x,K s,V*o){alignas(16) u8 b[16]; _mm_store_si128((K*)b,s); UN for(int p=0;p<16;p++)o[p]=vx(o[p],af(x,MM[b[p]]));}
AI K kap(int p,int u=0){alignas(16) u8 b[16]={}; b[p]=1<<u; return _mm_load_si128((K*)b);}
struct Scr{V ta[26][64],kb[8][2][64][16],lz[8][64][54],ra[8][64][16],x[8][26],c2b[32*26*16+128],w[2048],b[128],st[1600],ac[3072],rws[2048],nw[PN?8:1][2048],cb[8*64*26]; KQ sh[70],ga[30],x2[8*26]; KV y[64]; SE se[64];};
#ifdef _OPENMP
static thread_local Scr*SC_;
#else
static Scr*SC_;
#endif
#define TH if(!SC_)SC_=(Scr*)big(sizeof(Scr));
#define PF _Pragma("omp parallel for schedule(dynamic)")
#define TA (SC_->ta)
struct T7{V m[7];}; AI void tw7(T7&t,int q){t.m[0]=_mm512_set1_epi64(MM[WB[q>>2]]); UN for(int h=0;h<2;h++)t.m[1+h]=_mm512_set1_epi64(MM[WB[(q>>1)+2*h]]); UN for(int h=0;h<4;h++)t.m[3+h]=_mm512_set1_epi64(MM[WB[q+2*h]]);}
#define BG(x,y,m) {x=vx(x,GA(y,m)); y=vx(y,x);}
AI void f8t(V*r,const T7&t){UN for(int i=0;i<4;i++)BG(r[i],r[i+4],t.m[0]) UN for(int h=0;h<2;h++)UN for(int i=0;i<2;i++)BG(r[4*h+i],r[4*h+i+2],t.m[1+h]) UN for(int h=0;h<4;h++)BG(r[2*h],r[2*h+1],t.m[3+h])}
static u64 A0[8][8];
template<int n> NI void pa1(const V*RS g,int cs,const V*nx){T7 t; tw7(t,8*cs); V m2=_mm512_set1_epi64(MM[WB[2]]),m4=_mm512_set1_epi64(MM[WB[4]]),m6=_mm512_set1_epi64(MM[WB[6]]); for(int l=0;l<n;l++,g+=8,nx+=8){V x[8]; UN for(int j=0;j<8;j++)x[j]=g[j]; for(int p=0;p<8;p++){PFT(nx+p); V r[8]; UN for(int j=0;j<8;j++)r[j]=af(x[j],A0[p][j]);
  r[1]=vx(r[1],r[0]); r[3]=vx(r[3],r[2]); r[5]=vx(r[5],r[4]); r[7]=vx(r[7],r[6]); r[2]=vx3(r[2],GA(r[3],m2),r[0]); r[3]=vx(r[3],r[1]); r[4]=vx(r[4],GA(r[5],m4)); r[6]=vx3(r[6],GA(r[7],m6),r[4]); r[7]=vx(r[7],r[5]);
  r[4]=vx3(r[4],GA(r[6],m2),r[0]); r[5]=vx3(r[5],GA(r[7],m2),r[1]); r[6]=vx(r[6],r[2]); r[7]=vx(r[7],r[3]); f8t(r,t); UN for(int j=0;j<8;j++)TA[l][p+8*j]=r[j];}}}
template<int n> NI void pb1(int x,V(*RS o)[NL]){T7 t; tw7(t,x); for(int l=0;l<n;l++){V r[8]; UN for(int j=0;j<8;j++)r[j]=TA[l][(x&63)+j]; f8t(r,t); UN for(int j=0;j<8;j++)o[j][l]=r[j];}}
#define GA_ (SC_->ga)
#define RI(i) (((i)+25)%30)
template<int F> NI void linK(const KQ*A,const V*k,int kn_){for(int p=0;p<16;p++){V a[25]; UN for(int i=0;i<25;i++)a[i]=A[F?i:RI(i)].p[p]; if(p<kn_)a[0]=vx(a[0],k[p]); lin(a,1,GA_->p+p,17);}}
NI void linKp(const V*k,int kn_,KV*o){for(int p=0;p<16;p++){V a[25],b[25]; UN for(int i=0;i<25;i++)a[i]=GA_[RI(i)].p[p]; if(p<kn_)a[0]=vx(a[0],k[p]); lin(a,1,b,1); UN for(int g=0;g<3;g++)o[g].p[p]=pk8(b+8*g,ZV); o[3].p[p]=b[24];}}
static void chiK(int n){for(int i=0;i<n;i++)kmuv(GA_[N1(i)].p,GA_[N2(i)].p,GA_[i].p,GA_[RI(i)].p);}
NI void pkK(const KQ*a,KV*o){for(int p=0;p<16;p++)o->p[p]=pk8(a->p+p,ZV,17);}
#define X2 (SC_->x2)
#define C2B (SC_->c2b)
template<int INV> AI void nt2(V*r,int base){UN for(int j=0;j<L2_;j++){int k=INV?j:L2_-1-j; UN for(int s=0;s<M2;s+=2<<k){u64 m=MM[WB[(base+s)>>k]]; UN for(int i=s;i<s+(1<<k);i++){if(INV){r[i+(1<<k)]=vx(r[i+(1<<k)],r[i]); if(s)r[i]=vx(r[i],af(r[i+(1<<k)],m));}else BF(r[i],r[i+(1<<k)],m)}}}}
constexpr int BP=M2<8?M2:8,NBK=M2/BP;
NI void inv2(const KV*w,int n){for(int i=0;i<16*n;i++){V*c=C2B+i*M2; const V*s=w->p+i; if constexpr(M2==18){V r[18],t[8]; UN for(int b=0;b<18;b++){r[b]=s[16*NL*b]; PFT(s+16*NL*b+4);} i8(r,0); i8(r+8,8); UN for(int j=0;j<8;j++)r[8+j]=vx(r[8+j],r[j]),t[j]=vx(r[j],af(r[8+j],MM[WB[2]])); UN for(int j=0;j<4;j++)t[j]=vx(t[j],af(t[j+4],MM[WB[4]])); UN for(int j=0;j<2;j++)t[j]=vx(t[j],af(t[j+2],MM[WB[8]])); r[17]=vx(r[17],r[16]); r[16]=vx3(r[16],t[0],af(r[17],MM[WB[16]])); r[17]=vx(r[17],t[1]); UN for(int b=0;b<18;b++)c[b]=r[b];} else if constexpr(M2<32){V r[M2]; UN for(int b=0;b<M2;b++)r[b]=s[16*NL*b]; nt2<1>(r,0); UN for(int b=0;b<M2;b++)c[b]=r[b];}
  else{UN for(int g=0;g<4;g++){V r[8]; UN for(int j=0;j<8;j++){r[j]=s[16*NL*(8*g+j)]; PFT(s+16*NL*(8*g+j)+4);} i8(r,8*g); UN for(int j=0;j<8;j++)c[8*g+j]=r[j];} u64 m=MM[WB[2]]; UN for(int j=0;j<8;j++){V a=c[j],b=vx(c[8+j],a),d=c[16+j],e=vx(c[24+j],d); d=vx(d,af(e,m)); c[8+j]=b; c[16+j]=vx(d,a); c[24+j]=vx(e,b);}}}}
NI void ext2(int n,int x){T7 t; tw7(t,x); u8 a=WB[x>>3],b=WB[x>>4]; V m1=_mm512_set1_epi64(MM[a]),m2=_mm512_set1_epi64(MM[b]),m3=_mm512_set1_epi64(MM[GM[a][b]]); const V*c=C2B;
 for(int l=0;l<n;l++)for(int p=0;p<16;p++,c+=M2){UN for(int j=0;j<M2;j++)_mm_prefetch((const char*)(c+2*M2+j),_MM_HINT_T0); V r[8]; if constexpr(M2<8){UN for(int j=0;j<M2;j++)r[j]=c[j]; nt2<0>(r,x);}else{UN for(int j=0;j<8;j++)r[j]=M2==8?c[j]:M2==16||M2==18&&j>1?vx(c[j],GA(c[j+8],m1)):M2==18?vx3(c[j],GA(c[j+8],m1),GA(c[j+16],m2)):vx(vx3(c[j],GA(c[j+8],m1),GA(c[j+16],m2)),GA(c[j+24],m3)); f8t(r,t);} UN for(int j=0;j<BP;j++)X2[j*NL+l].p[p]=r[j];}}
static void sks(K r,K*s,int n){s[0]=r; for(int i=1;i<n;i++)s[i]=kx(sm(s[i-1],s[i-1]),s[i-1]);}
static void lag(K r,int m,KV*o){K s[6]; sks(r,s,m); KV t,u; for(int i=0;i<m;i++){u8 lo[64]; for(int a=0;a<64;a++)lo[a]=WB[a>>i]^1; kb(s[i],&t); t.p[0]=vx(t.p[0],VL(lo)); if(i){u=*o; km(&u,&t,o);}else *o=t;}}
static void xten(const K*s,int m,KV*o){KV t,u; static const u64 mk[6]={0xaaaaaaaaaaaaaaaaULL,0xccccccccccccccccULL,0xf0f0f0f0f0f0f0f0ULL,0xff00ff00ff00ff00ULL,0xffff0000ffff0000ULL,0xffffffff00000000ULL};
 for(int i=0;i<m;i++){kb(s[i],&t); for(int p=0;p<16;p++)t.p[p]=_mm512_mask_mov_epi8(p?ZV:_mm512_set1_epi8(1),mk[i],t.p[p]); if(i){u=*o; km(&u,&t,o);}else *o=t;}}
static void xall(K r,int n,KV*o){K s[11]; sks(r,s,11); KV h; xten(s,6,o); xten(s+6,5,&h); for(int l=1;l<n;l++)kms(o,kget(&h,l),o+l);}
static K kdot(const KV*a,const KV*b,int n){KV t; dotv(a,b,n,&t); return hs(&t);}
static K pev(const K*c,int n,const KV*X){static K b[1280]; static KV v[20]; int m=(n+63)/64; memset(b,0,m*1024); memcpy(b,c,n*16); for(int i=0;i<m;i++)aos2kv(b+64*i,v+i); return kdot(v,X,m);}
static void kmul(const K*a,const K*b,K*o,int n){for(int i=0;i<n;i+=64){KV x,y,z; aos2kv(a+i,&x);aos2kv(b+i,&y);km(&x,&y,&z);kv2aos(&z,o+i);}}
AI K k8(K a,u8 t){return _mm_gf2p8mul_epi8(a,_mm_set1_epi8(t));}
AI void vmul(V al,V ah,V bl,V bh,V&l,V&h){V t=gm(ah,bh); l=vx3(l,gm(al,bl),t); h=vx(vx3(h,gm(al,bh),gm(ah,bl)),gm(t,VB0));}
template<int INV> static void low6(V*a,int nb,int base){for(int g=0;g<nb;g+=64){V t[128]; t64(a+2*g,2,t,2); t64(a+2*g+1,2,t+1,2); for(int j=0;j<6;j++){int k=INV?j:5-j; u8 lo[64],hi[64]; for(int i=0;i<64;i++){u16 w=WB[(base+64*(g+i))>>k]; lo[i]=w;hi[i]=w>>8;} V L=VL(lo),H=VL(hi);
   for(int s=0;s<64;s+=2<<k){V l=vx(L,_mm512_set1_epi8(WB[s>>k])); for(int i=s;i<s+(1<<k);i++){V*x=t+2*i,*y=x+(2<<k); if(INV)y[0]=vx(y[0],x[0]),y[1]=vx(y[1],x[1]); vmul(y[0],y[1],l,H,x[0],x[1]); if(!INV)y[0]=vx(y[0],x[0]),y[1]=vx(y[1],x[1]);}}} t64(t,2,a+2*g,2); t64(t+1,2,a+2*g+1,2);}}
static void p2u(const V*a,u16*o,int n){for(int i=0;i<n/32;i++)VS(o+32*i,vx(_mm512_cvtepu8_epi16(((const __m256i*)(a+(i&~1)))[i&1]),_mm512_slli_epi16(_mm512_cvtepu8_epi16(((const __m256i*)(a+(i|1)))[i&1]),8)));}
static void u2p(const u16*o,V*a,int n,int nb){memset(a,0,nb*128); for(int i=0;i<n;i++)((u8*)(a+2*(i>>6)))[i&63]=o[i],((u8*)(a+2*(i>>6)+1))[i&63]=o[i]>>8;}
NI void macc(const V*RS a,const V*RS b,V*RS c,int n,int first,const V*pe,int ps,const V*pc){if(first)for(int i=0;i<n;i++,a+=2,b+=2,c+=3){PFT(pe+(ps*i>>1)); if(ps==4)PFT(pe+2*i+1);PFT(pc+2*i);PFT(pc+2*i+1);c[0]=gm(a[0],b[0]);c[1]=gm(a[1],b[1]);c[2]=gm(vx(a[0],a[1]),vx(b[0],b[1]));} else for(int i=0;i<n;i++,a+=2,b+=2,c+=3){PFT(pe+(ps*i>>1)); if(ps==4)PFT(pe+2*i+1);PFT(pc+2*i);PFT(pc+2*i+1);c[0]=vx(c[0],gm(a[0],b[0]));c[1]=vx(c[1],gm(a[1],b[1]));c[2]=vx(c[2],gm(vx(a[0],a[1]),vx(b[0],b[1])));}}
NI void hsum(const V*c,int n,V*o){for(int i=0;i<n;i+=16,c+=48){V l[16],h[16]; UN for(int j=0;j<16;j++){l[j]=vx(c[3*j],c[3*j+1]); h[j]=vx3(c[3*j+2],l[j],gm(c[3*j+1],VB0));} ((K*)(o+2*(i>>6)))[i>>4&3]=l4(h16(l)); ((K*)(o+2*(i>>6)+1))[i>>4&3]=l4(h16(h));}}
static void upto6(const V*s,V*d,int m,int base){int e=m%3?1:3,k=m-e; if(e==1)p1<0>(s,d,k,base); else p8x<0>(s,d,k,base); if(k>6)for(int i=0;i<(1<<e);i++)upto6(d+((2L*i)<<k),d+((2L*i)<<k),k,base+(i<<k));}
typedef unsigned __int128 u128; static u64 TM[16][16]; static V DIX[4]; static __mmask64 DMK[4];
static void mats(const K*b,u64(*M)[16]){for(int i=0;i<2;i++){KV t; aos2kv(b+64*i,&t); for(int o=0;o<16;o++)VS(M[o]+8*i,_mm512_shuffle_epi8(t8(t.p[o]),_mm512_set4_epi32(0x08090a0b,0x0c0d0e0f,0x00010203,0x04050607)));}}
static int theta(const KV*X){static K x[192]; for(int i=0;i<2;i++)kv2aos(X+i,x+64*i); u128 a[128],b[128]; for(int i=0;i<128;i++){memcpy(a+i,x+i,16); b[i]=(u128)1<<i;}
 for(int i=0;i<128;i++){int p=i; while(p<128&&!(a[p]>>i&1))p++; if(p==128)return 0; std::swap(a[i],a[p]);std::swap(b[i],b[p]); u128 A=a[i],B=b[i],bt=(u128)1<<i; V va=_mm512_broadcast_i32x4(*(K*)&A),vb=_mm512_broadcast_i32x4(*(K*)&B),vt=_mm512_broadcast_i32x4(*(K*)&bt); for(int j=0;j<128;j+=4){V x=VL(a+j); unsigned m=_mm512_test_epi64_mask(x,vt); m|=i<64?m<<1:m>>1; VS(a+j,_mm512_mask_xor_epi64(x,m,x,va)); x=VL(b+j); VS(b+j,_mm512_mask_xor_epi64(x,m,x,vb));} a[i]=A;b[i]=B;}
 mats((K*)b,TM); return 1;}
NI void tha(const KV*RS y,KV*RS o,const u64(*TM)[16]=::TM){for(int q=0;q<16;q++){V r=vx(af(y->p[0],TM[q][0]),af(y->p[1],TM[q][1])); UN for(int i=2;i<16;i+=2)r=vx3(r,af(y->p[i],TM[q][i]),af(y->p[i+1],TM[q][i+1])); o->p[q]=r;}}
static u16 hb(V l,V h){V a[16]={l,h}; K s=l4(h16(a)); return _mm_cvtsi128_si32(s);}
AI K bdot(const KV*w,V b){KV t; k0(&t); kv8(w,b,&t); return hs(&t);}
AI V bits(u64 x){return _mm512_maskz_set1_epi8(x,1);}
AI void mx(KV*o,__mmask64 m,const KV*w){UN for(int p=0;p<16;p++)o->p[p]=vx(o->p[p],_mm512_maskz_mov_epi8(m,w->p[p]));}
static void lagn(K r,int m,int base,KV*o){K s[8]; sks(r,s,m); KV t,u; for(int i=0;i<m;i++){u8 lo[64]; for(int a=0;a<64;a++)lo[a]=WB[(base+a)>>i]^1; kb(s[i],&t); t.p[0]=vx(t.p[0],VL(lo)); if(i){u=*o; km(&u,&t,o);}else *o=t;}}
static void vnt(KV*a,int m,int base,int inv){for(int j=0;j<m;j++){int k=inv?j:m-1-j; for(int s=0;s<(1<<m);s+=2<<k){u64 t=MM[WB[(base+s)>>k]]; for(int i=s;i<s+(1<<k);i++)UN for(int p=0;p<16;p++){V&x=a[i].p[p],&y=a[i+(1<<k)].p[p]; if(inv)IB(x,y,t) else BF(x,y,t)}}}}
AI void kxb(K s,V l,V h,KV*o){alignas(16) u16 w[8]; _mm_store_si128((K*)w,s); UN for(int i=0;i<8;i++)bma(l,h,bm(w[i]),o->p[2*i],o->p[2*i+1]);}
NI K kbdot(const KV*RS c,const V*RS v,int n){V a[16]; UN for(int i=0;i<16;i++)a[i]=ZV; for(;n;n--,c++,v+=2){V l=v[0],h=v[1],m=vx(l,gm(h,VB0)); UN for(int p=0;p<16;p+=2){V x=c->p[p],y=c->p[p+1]; a[p]=vx3(a[p],gm(x,l),gm(y,h)); a[p+1]=vx3(a[p+1],gm(x,h),gm(y,m));}} return l4(h16(a));}
