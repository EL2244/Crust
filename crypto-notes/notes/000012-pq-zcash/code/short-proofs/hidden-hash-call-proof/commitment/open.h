// evaluation gadget and opening
static u128 pl_ip(const u128*a,const u128*b,int n){Z l=PZE,m=PZE,h=PZE;for(int i=0;i<n;i+=4){__mmask8 k=n-i>=4?255:(1<<2*(n-i))-1;Z x=_mm512_maskz_loadu_epi64(k,a+i),y=_mm512_maskz_loadu_epi64(k,b+i);l=X(l,CL(x,y,0));m=X3(m,CL(x,y,1),CL(x,y,16));h=X(h,CL(x,y,17));}return hx(red(l,m,h));}
static u16 pl_sy(u128 c,int a){return ((u8*)&c)[a]|((u8*)&c)[8+a]<<8;}
// D[b]=cell whose symbol a is the zeta^a coordinate of x^b; 0 if zeta does not generate
static int pl_zb(u128 ze,u16 D[8][8]){static u128 AL p[64];p[0]=1;for(int i=1;i<8;i++)p[i]=pl_mul(p[i-1],ze);pl_cv(p,64,BM);u128 AL M[8][2];for(int a=0;a<8;a++)M[a][0]=p[a],M[a][1]=(u128)1<<8*a;Z*R=(Z*)M;
 for(int c=0;c<8;c++){u16 v=pl_sy(M[c][0],c);if(!v)return 0;v=EX[65535-LG[v]];Z s=_mm512_mask_blend_epi64(0xaa,_mm512_set1_epi8(v),_mm512_set1_epi8(v>>8)),r=_mm512_broadcast_i64x4(*(__m256i*)M[c]);r=pl_cmb(GM(r,s),GM(r,SWP(s)));s=SWP(r);Z ix=_mm512_add_epi8(_mm512_set1_epi8(c),_mm512_setr_epi64(0,0x0808080808080808,0,0x0808080808080808,0x2020202020202020,0x2828282828282828,0x2020202020202020,0x2828282828282828));
  for(int i=0;i<4;i++){Z l=_mm512_permutexvar_epi8(ix,R[i]);R[i]=X(R[i],pl_cmb(GM(l,r),GM(l,s)));}*(__m256i*)M[c]=_mm512_castsi512_si256(r);}
 for(int b=0;b<8;b++)for(int a=0;a<8;a++)D[b][a]=pl_sy(M[b][1],a);return 1;}
static void pl_pre(const u128*om,const u128*bw,u128 val,uint32_t*st){static u128 AL t[5500];int m=PNR;memcpy(t,om,16*m);memcpy(t+m,bw,16L*pl_kd);t[m+pl_kd]=val;pl_ab(st,t,16L*(m+pl_kd+1),0x34);}
static void pl_uh(const u128*r,u128*uh){u128 u[16];for(int j=0;j<pl_mu;j++){u[j]=1;for(int i=0;i<pl_lm;i++)if(j>>i&1)u[j]=pl_mul(u[j],r[i]);}for(int j=0;j<pl_mu;j++){uh[j]=0;for(int l=0;l<pl_mu;l++)if(pl_GI[j][l])uh[j]^=u[l];}}
static u16*pl_cp(u16*g,const u16*v,const u8*f,int K){for(int x=0;x<K;x+=32){__m256i m=_mm256_loadu_si256((__m256i*)(f+x));unsigned k=_mm256_testn_epi8_mask(m,m);if(K-x<32)k&=(1u<<K-x)-1;int c=__builtin_popcount(k);_mm512_mask_storeu_epi16(g,(1ULL<<c)-1,_mm512_maskz_compress_epi16(k,_mm512_loadu_si512(v+x)));g+=c;}return g;}
// pl_bind: hash the claim's weights into the transcript. main.c turns this off, since there they are derived from the transcript.
// pl_hook2: where the cheating prover of test.c alters the gadget's messages.
static int pl_bind=1;static void pl_hook2(u128 ze,u128*h,u128*uh);
static void pl_open(const u128*om,const u128*y,const u128*bw,u128 val,uint32_t*st,u8**pp){pl_t0=__rdtsc();int k=pl_k,K2=pl_mu?pl_K2:k,W=pl_NZ,t=pl_t;u8*p=*pp,*g2p;if(pl_bind)pl_pre(om,bw,val,st);else h1(st,&val,16,0x34);uint32_t o[8];static Z C[8192],E[544],S[16*257];u128 AL r[4],uh[64]={0},ze;PLAP(6)
 if(pl_mu){u128*a=pl_a,*b=pl_b;memcpy(a,y,16*k);memset(b,0,16*pl_tl);memcpy(b+pl_tl,bw,16L*pl_kd);memset(a+k,0,256);memset(b+k,0,256);
  for(int i=0,n=k;i<pl_lm;i++,n/=2){Z l[2]={PZE,PZE},m[2]={PZE,PZE},h[2]={PZE,PZE};Z*A=(Z*)a,*B=(Z*)b;for(int j=0;j<(n+7)/8;j++){Z x0=_mm512_shuffle_i64x2(A[2*j],A[2*j+1],0x88),x1=_mm512_shuffle_i64x2(A[2*j],A[2*j+1],0xdd),y0=_mm512_shuffle_i64x2(B[2*j],B[2*j+1],0x88),y1=_mm512_shuffle_i64x2(B[2*j],B[2*j+1],0xdd);A[2*j]=x0;A[2*j+1]=x1;B[2*j]=y0;B[2*j+1]=y1;
    l[0]=X(l[0],CL(x0,y1,0));m[0]=X3(m[0],CL(x0,y1,1),CL(x0,y1,16));h[0]=X(h[0],CL(x0,y1,17));l[1]=X(l[1],CL(x1,y0,0));m[1]=X3(m[1],CL(x1,y0,1),CL(x1,y0,16));h[1]=X(h[1],CL(x1,y0,17));}
   u128 c[2]={hx(red(l[0],m[0],h[0])),hx(red(l[1],m[1],h[1]))};memcpy(p,c,32);h1(st,p,32,0x35);p+=32;uint32_t n1=pl_gr(st,0,1,0x3b,o);memcpy(p,&n1,2);p+=2;memcpy(st,o,32);r[i]=pl_ch(st);Z r0=bk(r[i]),r1=bk(pl_mul(r[i],(u128)1<<64));int j;for(j=0;j<(n+7)/8;j++){A[j]=mfix(A[2*j+1],r0,r1,A[2*j]);if(i+1<pl_lm)B[j]=mfix(B[2*j],r0,r1,B[2*j+1]);}A[j]=A[j+1]=B[j]=B[j+1]=PZE;}
  pl_uh(r,uh);if(pl_cheat==3)pl_hook2(0,a,r);memcpy(p,a,16*pl_H);pl_ab(st,p,16*pl_H,0x37);p+=16*pl_H;u16 D[8][8];uint32_t nz=-1;do{nz=pl_gr(st,nz+1,pl_gz,0x38,o);ze=pl_ch(o);}while(!pl_zb(ze,D));memcpy(p,&nz,4);p+=4;memcpy(st,o,32);PLAP(7)
  memcpy(a,y,16*k);memset(a+k,0,1024);pl_cv(a,k,BM);pl_cv(uh,64,BM);for(int j=0;j<k;j++)C[PJ(j)]=_mm512_zextsi128_si512(_mm_load_si128((__m128i*)(a+j)));for(int j=0;j<16;j++)((u128*)(C+PJ(j)))[1]=uh[j];
  for(int c=0;c<K2;c+=256){pl_top(C,S,E,c,k);for(int d=c;d<c+256&&d<K2;d+=16){Z*e=E+(d&511)/16*17;pl_p(e,1,1,0,0,e,1,d);for(int i=0;i<16;i+=4){Z x=_mm512_shuffle_i64x2(e[i],e[i+1],0x44),z=_mm512_shuffle_i64x2(e[i+2],e[i+3],0x44);*(Z*)(a+d+i)=_mm512_shuffle_i64x2(x,z,0x88);*(Z*)(b+d+i)=_mm512_shuffle_i64x2(x,z,0xdd);}}}
  pl_cv(a,K2,FM);pl_cv(b,K2,FM);for(int i=0;i<K2;i+=4){Z x=*(Z*)(a+i),z=*(Z*)(b+i);*(Z*)(a+i)=red(CL(x,z,0),X(CL(x,z,1),CL(x,z,16)),CL(x,z,17));}pl_cv(a,K2,BM);
  Z Dz[2];for(int c=0;c<8;c++)for(int e=0;e<8;e++)((u8*)Dz)[16*c+e]=D[c][e],((u8*)Dz)[16*c+8+e]=D[c][e]>>8;
  for(int c=0;c<K2;c+=pl_mu){Z yp=bk(pl_YP[c]),ys=SWP(yp);u16 AL w[8];pl_hs(pl_cmb(GM(Dz[0],yp),GM(Dz[0],ys)),w);pl_hs(pl_cmb(GM(Dz[1],yp),GM(Dz[1],ys)),w+4);yp=_mm512_shuffle_epi8(B128(w),_mm512_broadcast_i32x4(_mm_setr_epi8(0,2,4,6,8,10,12,14,1,3,5,7,9,11,13,15)));ys=SWP(yp);for(int i=c;i<c+pl_mu;i+=4){Z x=*(Z*)(a+i);pl_hs(pl_cmb(GM(x,yp),GM(x,ys)),pl_g2+i);}}
  if(pl_cheat==3)pl_hook2(ze,0,(u128*)D);pl_ab(st,pl_g2,2*K2,0x39);g2p=p;p+=2*(K2-t);}
 else{pl_ab(st,y,16*k,0x39);memcpy(p,y+t,16*(k-t));p+=16*(k-t);}memcpy(p,st,32);p+=32;PLAP(8)
 uint32_t nz=-1;int m;do{nz=pl_gr(st,nz+1,pl_g,0x3a,o);}while((m=pl_qs(o))>pl_T);pl_nodes=m;memcpy(p,&nz,4);p+=4;PLAP(9)pl_dirty=1;for(int i=0;i<t;i++)for(int q=0;q<W;q++)_mm_prefetch((char*)&PE(pl_q[i],q),_MM_HINT_T0);static u8 f[8300];pl_om(pl_K1,f);u16*g=(u16*)pl_gp;for(int a=0;a<pl_s;a++)g=pl_cp(g,pl_gv+a*8192,f,pl_K1);
 if(pl_mu){pl_om(K2,f);pl_cp((u16*)g2p,pl_g2,f,K2);}
 for(int i=0;i<t;i++){Z cz[PW];for(int q=0;q<W;q++)cz[q]=PE(pl_q[i],q);u8*c=(u8*)cz;int l=16*(pl_NC-1);memcpy(p,c,l);memcpy(p+l,c+l,PSS);memcpy(p+l+PSS,c+l+8,PSS);p+=l+2*PSS;}
 u8*e=p+32L*(pl_T<1<<20?pl_T:m);for(int i=0;i<=t;i++)for(int q=i<t?pl_q[i]:0,off=0,w=pl_n,j=0;i<t?off<pl_to:j<16*pl_tq;j++){int x=i<t?off+(q^16):pl_to+j;if(!pl_mk[x]){pl_mk[x]=2;_mm256_storeu_si256((__m256i*)p,_mm256_i32gather_epi32((int*)(pl_N+x/16*8)+x%16,_mm256_setr_epi32(0,16,32,48,64,80,96,112),4));p+=32;}off+=w;w/=2;q=(q>>5<<4)|q&15;}
 memset(p,0,e-p);*pp=e;memcpy(st,o,32);PLAP(10)}
#include "verify.h"
