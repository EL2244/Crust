// commit, pin, fold, grinding, query sets
#define GM _mm512_gf2p8mul_epi8
#define SWP(a) _mm512_shuffle_epi32(a,0x4e)
INL void pl_t8(const Z*a,Z*o){Z b[8],c[8];_Pragma("unroll")for(int i=0;i<4;i++)b[i]=_mm512_unpacklo_epi8(a[2*i],a[2*i+1]),b[4+i]=_mm512_unpackhi_epi8(a[2*i],a[2*i+1]);
 _Pragma("unroll")for(int j=0;j<2;j++)_Pragma("unroll")for(int i=0;i<2;i++)c[4*j+i]=_mm512_unpacklo_epi16(b[4*j+2*i],b[4*j+2*i+1]),c[4*j+2+i]=_mm512_unpackhi_epi16(b[4*j+2*i],b[4*j+2*i+1]);
 _Pragma("unroll")for(int j=0;j<4;j++)o[2*j]=_mm512_unpacklo_epi32(c[2*j],c[2*j+1]),o[2*j+1]=_mm512_unpackhi_epi32(c[2*j],c[2*j+1]);}
// P=(a0b0|a1b1),Q=(a0b1|a1b0) -> symbol products
INL Z pl_cmb(Z P,Z Q){Z s=SWP(P);return X3(P,_mm512_maskz_gf2p8affine_epi64_epi8(0x00ff00ff00ff00ffULL,s,B64(MT[NU]),0),_mm512_maskz_xor_epi64(0xaa,Q,SWP(Q)));}
INL void pl_hs(Z r,u16*o){r=X(r,_mm512_srli_epi64(r,32));r=X(r,_mm512_srli_epi64(r,16));r=X(r,_mm512_srli_epi64(r,8));_mm_storel_epi64((__m128i*)o,_mm512_cvtepi64_epi8(r));}
#define PZ(n) static __attribute__((noinline)) void pl_z##n(const Z*s,int base,const Z*e,Z*A){Z x[16];_Pragma("unroll")for(int i=0;i<16;i++)x[i]=s[i];pl_f(x,base,n);_Pragma("unroll")for(int i=0;i<16;i++){Z f=e[i];A[2*i]=X(A[2*i],GM(x[i],f));A[2*i+1]=X(A[2*i+1],GM(x[i],SWP(f)));}}
PZ(0)PZ(1)PZ(2)PZ(3)PZ(4)
static int pl_rb;static u8*pl_gp;
// layers 4..6 (and 7,8 directly) of z on the 128 points from B
INL void pl_zz(const Z*s,Z*o,int B,const int big){int nb=pl_rb/16;const u64*dm=pl_DM[B>>7];for(int c=0;c<16;c++){Z x[8];_Pragma("unroll")for(int i=0;i<8;i++)x[i]=i<nb?s[16*i+c]:PZE;for(int b=8;b<nb;b+=8)_Pragma("unroll")for(int i=0;i<8;i++)if(b+i<nb)x[i]=X(x[i],AF(s[16*(b+i)+c],B64(dm[b/8])));
 _Pragma("unroll")for(int l=2;l>=0;l--)_Pragma("unroll")for(int i=0;i<8;i++)if(!(i>>l&1)){int m=(B>>4>>l)+((i>>l+1)<<1);PBF(x[i],x[i+(1<<l)],m,l<big)}_Pragma("unroll")for(int i=0;i<8;i++)o[17*i+c]=x[i];}}
static __attribute__((noinline)) void pl_z8(const Z*s,Z*o,int B){if(B<4096)pl_zz(s,o,B,0);else pl_zz(s,o,B,1);}
// z(a,q,j): zmm pl_Zc[(a*NZ+q)*rb+j]; last cell: constant 1 on symbol a
static void pl_zs(uint32_t*st){int W=pl_NZ,rb=pl_rb=(pl_rho+15)&~15,c=(pl_NC-1)%4;pl_xof(st,pl_Zc,pl_s*W*rb,0x32);for(int a=0;a<pl_s;a++){for(int q=0;q<W;q++)for(int j=pl_rho;j<rb;j++)pl_Zc[(a*W+q)*rb+j]=PZE;Z*z=pl_Zc+(a*W+W-1)*rb;for(int j=0;j<rb;j++)z[j]=_mm512_maskz_mov_epi8(PMK,z[j]);((u8*)z)[16*c+a]=1;}}
static void pl_ab(uint32_t*st,const void*p,long n,int d){static Z b[4200];int z=(n+63)/64;b[z-1]=PZE;memcpy(b,p,n);hash(st,b,z,d);}
static void pl_par(uint32_t*st){int p[12]={pl_n,pl_kd,pl_t,pl_NC,pl_s,pl_rho,pl_g,pl_mu,pl_T,pl_gz,pl_sp};h1(st,p,48,0x30);memcpy(pl_iv,st,32);}
// pl_hook, pl_hook2: where a test prover alters the committed word and the gadget messages
static void pl_hook(void);
// pl_seed = prover's secret seed (set before). col[kd][NC], last cell ignored
static void pl_commit(const u128*col,uint32_t*st,u8**pp){pl_t0=__rdtsc();int W=pl_NZ,NC=pl_NC,c=(NC-1)%4;pl_par(st);static Z rb[2200],T[544],S[16*257];pl_xof(pl_seed,S,pl_tl*W,1);pl_xof(pl_seed,rb,(pl_K1*2*pl_s+79)/64,2);
 u64 pm=PMK,mk=pl_s==8?~0ULL:(1ULL<<8*pl_s)-1;for(int J=0;J<(pl_K1+255&~255);J++){int j=J;if(j>=pl_K1)continue;Z l=PZE;if(j>=pl_tl&&j<pl_k){const u128*s=col+(long)(j-pl_tl)*NC;for(int q=0;q<W-1;q++)PC(j,q)=_mm512_loadu_si512(s+4*q);l=_mm512_maskz_loadu_epi8(pm,s+4*W-4);}else if(j<pl_tl){for(int q=0;q<W-1;q++)PC(j,q)=S[j*W+q];l=_mm512_maskz_mov_epi8(pm,S[j*W+W-1]);}
  u8*r=(u8*)rb+j*2*pl_s;PC(j,W-1)=X(l,_mm512_maskz_broadcast_i32x4(15<<4*c,_mm_set_epi64x(*(u64*)(r+pl_s)&mk,*(u64*)r&mk)));}PLAP(0)
 Z key[8],w[16],x[16];for(int i=0;i<8;i++)key[i]=_mm512_set1_epi32(pl_iv[i]);int bl=pl_pj&&W<6?512:4096;
 for(int A=0;A<pl_n;A+=bl)for(int q=0;q<W;q++)for(int a=A;a<A+bl&&a<pl_n;a+=256){pl_top(&PC(0,q),S,T,a,q==W-1?pl_K1:pl_k);for(int b=a;b<a+256;b+=16){Z*cv=pl_N+b/2;(b<256?pl_h0:b<512?pl_h1:b<1024?pl_h2:b<2048?pl_h3:pl_h4)(T+(b&511)/16*17,&PE(b,q),w,b,pl_nt&&b>=pl_K1);b3(q?cv:key,w,b/16,q,cv);}}_mm_sfence();
 if(pl_cheat){pl_hook();for(int b=0;b<pl_n;b+=16)for(int q=0;q<W;q++){trd(&PE(b,q),w);b3(q?pl_N+b/2:key,w,b/16,q,pl_N+b/2);}}
 PLAP(1)pl_tree(st);memcpy(*pp,st,32);*pp+=32;PLAP(2)pl_zs(st);PLAP(3)
 for(int B=0;B<pl_K1;B+=128)for(int a=0;a<pl_s;a++){static Z A[256];int e=B+128<pl_K1?128:pl_K1-B+15&~15;for(int q=0;q<W;q++){pl_z8(pl_Zc+(a*W+q)*pl_rb,T,B);for(int b=B;b<B+e;b+=16)(b<256?pl_z0:b<512?pl_z1:b<1024?pl_z2:b<2048?pl_z3:pl_z4)(T+(b-B)/16*17,b,&PE(b,q),A+2*(b-B));}
  for(int i=0;i<e;i+=4){Z r[4];for(int j=0;j<4;j++)r[j]=pl_cmb(A[2*(i+j)],A[2*(i+j)+1]),A[2*(i+j)]=A[2*(i+j)+1]=PZE;tr4(r);pl_hs(X(X3(r[0],r[1],r[2]),r[3]),pl_gv+a*8192+B+i);}}
 static u16 AL gb[8*8192];for(int a=0;a<pl_s;a++)memcpy(gb+a*pl_K1,pl_gv+a*8192,2*pl_K1);pl_ab(st,gb,2L*pl_s*pl_K1,0x33);pl_gp=*pp;*pp+=2L*pl_s*(pl_K1-pl_t);memcpy(*pp,st,32);*pp+=32;PLAP(4)}
static void pl_fold(const u128*om,u128*y){pl_t0=__rdtsc();static Z M[PW][8][16];static u128 AL o[32*PW];int W=pl_NZ,on[PW];memset(o,0,sizeof o);memcpy(o,om,16*PNR);
 for(int q=0;q<W;q++){u128 z=0;for(int i=0;i<32;i++)z|=o[32*q+i];if(!(on[q]=!!z))continue;for(int p=0;p<16;p+=2){Z T[2][8];for(int h=0;h<2;h++){int b=p+h;u128 AL v[4]={o[32*q+b%8],o[32*q+8+b%8],o[32*q+16+b%8],o[32*q+24+b%8]};Z x[8];for(int i=0;i<8;i++){u128 e=EMB[b/8*8+7-i];static Z R[16][2];static int d;if(!d){d=1;for(int k=0;k<16;k++)R[k][0]=bk(EMB[k]),R[k][1]=bk(km(EMB[k],(u128)1<<64));}x[i]=mfix(*(Z*)v,R[b/8*8+7-i][0],R[b/8*8+7-i][1],PZE);}pl_t8(x,T[h]);}
   for(int i=0;i<8;i++){M[q][p/2][2*i]=AF(B64(0x0102040810204080ULL),_mm512_unpacklo_epi64(T[0][i],T[1][i]));M[q][p/2][2*i+1]=AF(B64(0x0102040810204080ULL),_mm512_unpackhi_epi64(T[0][i],T[1][i]));}}}
 static u8 AL pm[2][64];for(int i=0;i<128;i++){int c=i/16,ob=i%16;pm[i/64][i%64]=(ob/8)*64+(ob%8)*8+c;}
 for(int Q=0;Q<W;Q+=4)for(int j=0;j<pl_k;j+=8){Z c[16];for(int i=0;i<16;i++)c[i]=PZE;for(int q=Q;q<W&&q<Q+4;q++)if(on[q]){Z a[8],b[8];for(int i=0;i<8;i++)a[i]=PC(j+i,q);pl_t8(a,b);_Pragma("unroll")for(int i=0;i<8;i+=2)_Pragma("unroll")for(int k=0;k<16;k++)c[k]=X3(c[k],AF(b[i],M[q][i][k]),AF(b[i+1],M[q][i+1][k]));}
  Z d[8];for(int i=0;i<8;i++)d[i]=X(_mm512_unpacklo_epi64(c[2*i],c[2*i+1]),_mm512_unpackhi_epi64(c[2*i],c[2*i+1]));tr4(d);tr4(d+4);Z u=X(X3(d[0],d[1],d[2]),d[3]),v=X(X3(d[4],d[5],d[6]),d[7]);
  __mmask8 km=Q?255:0;_mm512_storeu_si512(y+j,X(_mm512_maskz_loadu_epi64(km,y+j),_mm512_permutex2var_epi8(u,*(Z*)pm[0],v)));_mm512_storeu_si512(y+j+4,X(_mm512_maskz_loadu_epi64(km,y+j+4),_mm512_permutex2var_epi8(u,*(Z*)pm[1],v)));}PLAP(5)}
// bit matrix on n K-elements (n padded to 64), in place
static void pl_cv(u128*a,int n,u64 M[16][16]){for(int i=0;i<n;i+=64){Z x[16],o[16];for(int j=0;j<16;j++)x[j]=((Z*)(a+i))[j];tr16(x);conv(x,1,M,o);for(int j=0;j<16;j++)((Z*)(a+i))[j]=o[j];}}
static u128 pl_ch(uint32_t*st){u128 r;memcpy(&r,st,16);return r;}
static uint32_t pl_gr(uint32_t*st,uint32_t from,int g,int dom,uint32_t*o){Z k[8],m[16],h[8];for(int i=0;i<8;i++)k[i]=_mm512_set1_epi32(st[i]);memset(m,0,sizeof m);for(uint32_t c=from/16;;c++){b3(k,m,c,dom,h);unsigned z=_mm512_testn_epi32_mask(h[7],_mm512_set1_epi32((1u<<g)-1));if(c==from/16)z&=~0u<<from%16;if(z){z=__builtin_ctz(z);for(int i=0;i<8;i++)o[i]=((uint32_t*)(h+i))[z];return c*16+z;}}}
static int pl_q[256],pl_dirty;static u8 pl_mk[1<<17];
// query set (sorted by draw), marks; returns number of co-path nodes
static int pl_qs(const uint32_t*o){Z r[32];pl_xof(o,r,16,0x36);int n=pl_n,c=0,L=__builtin_ctz(n)-4;static int pn;if(pn!=n||pl_dirty)memset(pl_mk,0,2*n);else for(int i=0;i<pl_t;i++)for(int q=pl_q[i],off=0,w=n,l=0;l<=L;l++)pl_mk[off+q]=0,off+=w,w/=2,q=(q>>5<<4)|q&15;pn=n;pl_dirty=0;for(int i=0;c<pl_t;i++){if(i==512)return pl_dirty=1<<30;int q=((u16*)r)[i]&(2<<31-__builtin_clz(n-1))-1;if(q<n&&!pl_mk[q])pl_mk[q]=1,pl_q[c++]=q;}
 int m=0;for(int i=0;i<c;i++){int q=pl_q[i],off=0,w=n,l=0;for(;l<L;l++){int p=(q>>5<<4)|q&15;off+=w;w/=2;if(pl_mk[off+p]){m--;break;}pl_mk[off+p]=1;m++;q=p;}if(l==L)m--;}return m+16*pl_tq;}
static int pl_om(int K,u8*f){int c=0;memset(f,0,K);for(int i=0;i<pl_t;i++)if(pl_q[i]<K)f[pl_q[i]]=1,c++;for(int x=K-1;c<pl_t;x--)if(!f[x])f[x]=2,c++;return 0;}
#include "open.h"
