// keccak_lanes.cpp: Keccak-f[1600] on KL lanes (4: AVX2, 2: 128-bit, 1: scalar) for states laid out 8 side by side
#include <stdint.h>
typedef uint64_t u64;
#if KL>1
typedef u64 W __attribute__((vector_size(8*KL),may_alias,aligned(16)));
#else
typedef u64 W;
#endif
#define U_ _Pragma("GCC unroll 25")
#define AI static inline __attribute__((always_inline))
static const u64 RC[24]={0x1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008};static constexpr int RHO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define RL(a,n) (n?(a)<<(n)|(a)>>(64-(n)&63):(a))
template<class T,int y0,int y1>AI void rnd(const T*A,T*E,T*C,u64 r){T D[5];U_ for(int x=0;x<5;x++)D[x]=C[(x+4)%5]^(C[(x+1)%5]+C[(x+1)%5]|C[(x+1)%5]>>63);U_ for(int y=y0;y<y1;y++){T b[5];U_ for(int x=0;x<5;x++){const int u=(x+3*y)%5;T t=A[u+5*x]^D[u];b[x]=RL(t,RHO[u+5*x]);}U_ for(int x=0;x<5;x++){T t=b[x]^(~b[(x+1)%5]&b[(x+2)%5]);if(!x&&!y)t^=r;E[x+5*y]=t;C[x]=y?C[x]^t:t;}}}
template<class T>AI void r23(T*A,T*B,T*C){U_ for(int x=0;x<5;x++)C[x]=A[x]^A[x+5]^A[x+10]^A[x+15]^A[x+20];for(int r=0;;r+=2){rnd<T,0,5>(A,B,C,RC[r]);if(r==22)break;rnd<T,0,5>(B,A,C,RC[r+1]);}}
enum{S=8/KL};extern "C"{void kp(u64*s,int){u64 B[25],C[5];r23(s,B,C);rnd<u64,0,5>(B,s,C,RC[23]);}
void kq8(W*s){for(int l=0;l<S;l++){W A[25],B[25],C[5];U_ for(int i=0;i<25;i++)A[i]=s[S*i+l];r23(A,B,C);rnd<W,0,5>(B,A,C,RC[23]);U_ for(int i=0;i<25;i++)s[S*i+l]=A[i];}}
void kl8_(const W*const*p,W*o){for(int l=0;l<S;l++){W A[25],B[25],C[5];U_ for(int i=0;i<25;i++)A[i]=i<21?p[i/4][i%4*S+l]:W{};r23(A,B,C);rnd<W,0,1>(B,A,C,RC[23]);U_ for(int i=0;i<4;i++)o[S*i+l]=A[i];}}
int kn8_(const W*s,const W*n,u64 m,int k,W*o){for(int l=0;k>>l*KL;l++)if(k>>l*KL&(1<<KL)-1){W A[25],B[25],C[5],D[5];U_ for(int i=0;i<25;i++)A[i]=i==20?n[l]:s[S*i+l];r23(A,B,C);U_ for(int i=0;i<5;i++)D[i]=C[i];rnd<W,4,5>(B,A,D,0);int z=0;for(int i=0;i<KL;i++)z|=!(((u64*)(A+20))[i]&m)<<l*KL+i;if(z&=k){rnd<W,0,4>(B,A,C,RC[23]);U_ for(int i=0;i<25;i++)o[S*i+l]=A[i];return z;}}return 0;}}
