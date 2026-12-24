// leaf_kernels_test.cpp: the kernels against plain definitions.
#include "../src/leaf_kernels.h"
#include <random>
std::mt19937_64 g(1); K rk(){return _mm_set_epi64x(g(),g());}
static int tried, bad;
#define T(c) (tried++, bad += !(c))
int main(){ leaf_kernels_init();
 {Sha256 s; u8 b[128]; for(int i=0;i<128;i++)b[i]=i; s.fill(b,128); u8 o[32]; Sha256 t; V h[8],w[16]; for(int i=0;i<8;i++)h[i]=_mm512_set1_epi32(t.h[i]); for(int k=0;k<2;k++){for(int i=0;i<16;i++)w[i]=_mm512_set1_epi32(__builtin_bswap32(((u32*)b)[16*k+i])); sha_block16<false>(h,w);} T(((u32*)&h[3])[5]==s.h[3]); s.finish(o); T(o[0]==0x47&&o[1]==0x1f&&o[31]==0xe5);}
 {KV a,b,c; K x[64]; for(auto&y:x)y=rk(); aos2kv(x,&a); kinv(&a,&b); km(&a,&b,&c); T(eq(kget(&c,7),K1));}
 {KV p[2],q[2]; K th=rk(),im[128],iv[128],iw[128]; powers(th,K1,2,p); from_kv(p,128,im); invert_map(im,iv); invert_images(p,q); from_kv(q,128,iw); T(!memcmp(iv,iw,2048));}
 {u16 a[512],b[512],X[512]; for(auto&y:a)y=g(); memcpy(b,a,1024); to_graded(b,512); int q=4321; x_basis_b(q,512,X); u16 s=0,t=0,p=1; for(int i=0;i<512;i++)s^=b16(a[i],p),p=b16(p,WB[q]),t^=b16(b[i],X[i]); T(s==t); to_monomial(b,512); T(!memcmp(a,b,1024));}
 {static V a[2048],b[2048],s[2048]; for(int i=0;i<2*912;i++)for(int j=0;j<8;j++)a[i][j]=g(); memcpy(b,a,sizeof a); pair_interpolate(b,912,0,s); pair_fft(b,10,0,false); T(!memcmp(a,b,128*912));}
 {KV w[25],o[25]; K x[1600],y[1600]; for(auto&e:x)e=rk(); to_kv(x,1600,w); weights_through_inverse(w,o); from_kv(o,1600,y); u64 b[25],a[25]; for(auto&e:b)e=g(); keccak_linear_inverse(b,a); K s=K0; for(int i=0;i<1600;i++){if(a[i/64]>>(i&63)&1)s^=x[i]; if(b[i/64]>>(i&63)&1)s^=y[i];} T(is0(s));}
 {BitSums s; K w[64],o[8]; for(auto&e:w)e=rk(); KV v; aos2kv(w,&v); V x; for(int j=0;j<8;j++)x[j]=g(); s.add(x,&v); s.read(o); K r=K0; for(int j=0;j<64;j++)if(((u8*)&x)[j]>>3&1)r^=w[j]; T(eq(r,o[3]));}
 printf("%d comparisons, %d failed\n", tried, bad); return bad;
}
