// trial.c: trial tags, AES-256 by intrinsics: keys x rows. clang -O3 -maes -msse4.1 -shared -fPIC trial.c -o libtrial.so
#include <stdint.h>
#include <string.h>
#include <immintrin.h>
#define SH(t) t=_mm_xor_si128(t,_mm_slli_si128(t,4));t=_mm_xor_si128(t,_mm_slli_si128(t,8));
#define ST(i,rc) SH(a) a=_mm_xor_si128(a,_mm_shuffle_epi32(_mm_aeskeygenassist_si128(b,rc),0xff));K[i]=a;if(i<14){SH(b) b=_mm_xor_si128(b,_mm_shuffle_epi32(_mm_aeskeygenassist_si128(a,0),0xaa));K[i+1]=b;}
void expand_all(const uint8_t*k,int q,uint8_t*o){for(int u=0;u<q;u++){__m128i K[15],a=_mm_loadu_si128((void*)(k+32*u)),b=_mm_loadu_si128((void*)(k+32*u+16));K[0]=a;K[1]=b;ST(2,1)ST(4,2)ST(6,4)ST(8,8)ST(10,16)ST(12,32)ST(14,64)memcpy(o+240L*u,K,240);}}
long trial(const uint8_t*ks,int q,const uint64_t*nu,const uint64_t*tg,long n,uint64_t m,int64_t*o,long cap){long h=0;__m128i in[1024],tt[1024],M=_mm_set_epi64x(0,m);
 for(long c=0;c<n;c+=1024){int w=n-c<1024?n-c:1024,w8=(w+7)&~7;for(int i=0;i<w8;i++)in[i]=_mm_set_epi64x(0,i<w?nu[c+i]:0),tt[i]=_mm_set_epi64x(0,i<w?tg[c+i]:0);
  for(int k=0;k<q;k++){__m128i K[15];memcpy(K,ks+240L*k,240);for(int i=0;i<w8;i+=8){__m128i x[8];int z=0;for(int j=0;j<8;j++)x[j]=_mm_xor_si128(in[i+j],K[0]);
   for(int r=1;r<14;r++)for(int j=0;j<8;j++)x[j]=_mm_aesenc_si128(x[j],K[r]);
   for(int j=0;j<8;j++)z|=_mm_testz_si128(_mm_xor_si128(_mm_aesenclast_si128(x[j],K[14]),tt[i+j]),M)<<j;
   if(z)for(int j=0;j<8;j++)if(z>>j&1&&i+j<w&&h<cap)o[2*h]=c+i+j,o[2*h+++1]=k;}}}return h;}
