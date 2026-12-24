// front.h: helpers of the node layer
#ifdef GFX
// GF(2)-linear map on nb input bytes by GFNI; inputs pre-transposed (qword = one byte of 8 elements); output accumulated transposed (16 qwords per 8 elements)
static void gtr(const u8*a,int sz,size_t n,vector<u64>&o){size_t g=(n+31)/32*4;o.assign(g*sz,0);for(size_t i=0;i<n;i++)for(int b=0;b<sz;b++)((u8*)&o[i/8*sz+b])[i%8]=a[i*sz+b];}
static void gapm(const Z*M,int nb,const u64*in,size_t n,u64*acc){
 for(size_t g=0;g<(n+31)/32*4;g+=4){Z r[8];for(int e=0;e<8;e++)r[e]=LD(acc+16*g+8*e);for(int i=0;i<nb;i+=2){Z m0=M[2*i],m1=M[2*i+1],n0=M[2*i+2],n1=M[2*i+3];_Pragma("GCC unroll 4") for(int e=0;e<4;e++){Z p=_mm512_set1_epi64(in[(g+e)*nb+i]),q=_mm512_set1_epi64(in[(g+e)*nb+i+1]);
    r[2*e]=X3(r[2*e],_mm512_gf2p8affine_epi64_epi8(p,m0,0),_mm512_gf2p8affine_epi64_epi8(q,n0,0));r[2*e+1]=X3(r[2*e+1],_mm512_gf2p8affine_epi64_epi8(p,m1,0),_mm512_gf2p8affine_epi64_epi8(q,n1,0));}}for(int e=0;e<8;e++)STO(acc+16*g+8*e,r[e]);}}
static void gap(const F*t,int nb,const u64*in,size_t n,u64*acc){Z M[48];gmat(t,nb,M);gapm(M,nb,in,n,acc);}
static void gsl(const F*a,size_t st,size_t n,u64*o){static const struct PT{alignas(64) u8 a[2][64];PT(){for(int j=0;j<8;j++)for(int e=0;e<8;e++)a[0][j*8+e]=e*16+j,a[1][j*8+e]=e*16+8+j;}}pt;for(size_t i=0;i<(n+31&-32);i+=8,o+=16){alignas(64) F t[8];const F*p=a+i;if(st>1||i+8>n){for(int e=0;e<8;e++)t[e]=i+e<n?a[(i+e)*st]:0;p=t;}Z x=LD(p),y=LD(p+4);STO(o,_mm512_permutex2var_epi8(x,LD(pt.a[0]),y));STO(o+8,_mm512_permutex2var_epi8(x,LD(pt.a[1]),y));}}
static void gun(u64*acc,size_t n){static const struct PT{alignas(64) u8 a[2][64];PT(){for(int e=0;e<4;e++)for(int j=0;j<16;j++)a[0][e*16+j]=j*8+e,a[1][e*16+j]=j*8+e+4;}}pt;for(size_t g=0;g<(n+7)/8;g++){Z x=LD(acc+16*g),y=LD(acc+16*g+8);STO(acc+16*g,_mm512_permutex2var_epi8(x,LD(pt.a[0]),y));STO(acc+16*g+8,_mm512_permutex2var_epi8(x,LD(pt.a[1]),y));}}
// o[i] ^= sum_c e[i+c] G[c], i,c<n (unreduced 256-bit, lo|mid|hi planes); Karatsuba on the Hankel structure
static void hank(const F*e,const F*G,int n,F*lo,F*md,F*hi){if(n<=16){for(int i=0;i<n;i+=4){Z l=LD(lo+i),m=LD(md+i),h=LD(hi+i);for(int c=0;c<n;c++){Z p=LD(e+i+c),q=_mm512_broadcast_i32x4(toX(G[c]));l^=CZ(p,q,0);m=X3(m,CZ(p,q,1),CZ(p,q,16));h^=CZ(p,q,17);}STO(lo+i,l);STO(md+i,m);STO(hi+i,h);}return;}
 int k=n/2;alignas(64) F g[64],a[128],t[192];for(int i=0;i<k;i+=4)STO(g+i,LD(G+i)^LD(G+k+i));memset(t,0,48*k);hank(e+k,g,k,t,t+k,t+2*k);for(int h=0;h<2;h++){for(int i=0;i<n;i+=4)STO(a+i,LD(e+k+i)^LD(e+h*n+i));for(int i=0;i<k;i+=4)STO(lo+h*k+i,LD(lo+h*k+i)^LD(t+i)),STO(md+h*k+i,LD(md+h*k+i)^LD(t+k+i)),STO(hi+h*k+i,LD(hi+h*k+i)^LD(t+2*k+i));hank(a,G+h*k,k,lo+h*k,md+h*k,hi+h*k);}}
#endif
void gun_(u64*a,size_t n){gun(a,n);}
#include "node_layer.h"
