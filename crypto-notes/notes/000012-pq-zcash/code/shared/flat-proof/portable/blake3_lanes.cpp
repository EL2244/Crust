// BLAKE3 (32 B), eight chunks or parents side by side
#include <string.h>
#include <stdlib.h>
typedef uint32_t u32;typedef u32 W8 __attribute__((vector_size(32)));static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
template<class T>AI void cmp(T*h,const T*w,T c,u32 n,u32 f){T v[16],m[32];U_ for(int i=0;i<16;i++)m[i]=w[i],v[i]=i<8?h[i]:T{}+IV[i&7];v[12]=c;v[13]=T{};v[14]=T{}+n;v[15]=T{}+f;U_ for(int r=0;r<7;r++){U_ for(int i=0;i<16;i++){const int j=i/2,q=j/4,a=j&3,b=4|j+q&3,e=8|j+2*q&3,d=12|j+3*q&3,x=i&1?8:16,y=i&1?7:12;v[a]+=v[b]+m[i];v[d]^=v[a];v[d]=v[d]>>x|v[d]<<32-x;v[e]+=v[d];v[b]^=v[e];v[b]=v[b]>>y|v[b]<<32-y;m[16+i]=m["CGDKHAENBLMFJOPI"[i]-65];}U_ for(int i=0;i<16;i++)m[i]=m[16+i];}U_ for(int i=0;i<8;i++)h[i]=v[i]^v[8+i];}
extern "C" void b3(void*o,size_t,const void*in,size_t n){const u32*p=(u32*)in;size_t k=n?(n+1023)/1024:1,c=0;u32*t=(u32*)malloc(32*k),m[16];for(;(c+8)*1024<=n;c+=8){W8 h[8],w[16];for(int i=0;i<8;i++)h[i]=W8{}+IV[i];for(int j=0;j<16;j++){for(int i=0;i<128;i++)w[i%16][i/16]=p[256*(c+i/16)+16*j+i%16];cmp(h,w,W8{0,1,2,3,4,5,6,7}+(u32)c,64,!j+2*(j>14));}for(int i=0;i<64;i++)t[8*c+i]=h[i%8][i/8];}
 for(;c<k;c++){size_t q=n-1024*c<1024?n-1024*c:1024;memcpy(t+8*c,IV,32);for(size_t j=0;!j||j<q;j+=64){u32 l=q-j<64?q-j:64;memset(m,0,64);memcpy(m,(char*)p+1024*c+j,l);cmp<u32>(t+8*c,m,c,l,!j+(j+64>=q)*(k>1?2:10));}}
 for(;k>1;k=(k+1)/2){for(c=0;c<k/2;c++)memcpy(m,t+16*c,64),memcpy(t+8*c,IV,32),cmp<u32>(t+8*c,m,0,64,k>2?4:12);if(k&1)memmove(t+8*c,t+16*c,32);}memcpy(o,t,32);free(t);}
