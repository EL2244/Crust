// Built and run by rates.py. Needs AVX-512, GFNI, VPCLMULQDQ and about 5 GB of memory.
// Times, on one core, the steps that the construction adds to the prototype's wallet proof and block proof.
// H is one call of the 12-round Keccak permutation. G is a stand-in with the cost of SHAKE256: the same permutation twice.
#include <immintrin.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
typedef __m512i V; typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
static u64 rs=88172645463325252ULL; static u64 rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
#define X(a,b) _mm512_xor_si512(a,b)
#define X3(a,b,c) _mm512_ternarylogic_epi64(a,b,c,0x96)

/* ---- Keccak, twelve rounds: eight states at once, and one state ---- */
static const u64 RC[12]={0x8000808B,0x800000000000008BULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800A,0x800000008000000AULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001,0x8000000080008008ULL};
static const int RO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
static inline __attribute__((always_inline)) void kp8(V*a){for(int r=0;r<12;r++){V c[5],d[5],b[25];
  _Pragma("GCC unroll 5") for(int x=0;x<5;x++)c[x]=X3(X3(a[x],a[x+5],a[x+10]),a[x+15],a[x+20]);
  _Pragma("GCC unroll 5") for(int x=0;x<5;x++)d[x]=_mm512_rol_epi64(c[(x+1)%5],1);
#define R(i,n) b[i/5+5*((2*(i%5)+3*(i/5))%5)]=_mm512_rol_epi64(X3(a[i],c[(i%5+4)%5],d[i%5]),n);
  R(0,0)R(1,1)R(2,62)R(3,28)R(4,27)R(5,36)R(6,44)R(7,6)R(8,55)R(9,20)R(10,3)R(11,10)R(12,43)R(13,25)R(14,39)R(15,41)R(16,45)R(17,15)R(18,21)R(19,8)R(20,18)R(21,2)R(22,61)R(23,56)R(24,14)
  _Pragma("GCC unroll 25") for(int i=0;i<25;i++){int x=i%5,y=i-x;a[i]=_mm512_ternarylogic_epi64(b[i],b[y+(x+1)%5],b[y+(x+2)%5],0xD2);}
  a[0]=X(a[0],_mm512_set1_epi64(RC[r]));}}
#define RL(x,n) ((n)?((x)<<(n)|(x)>>(64-(n))):(x))
static void kp1(u64*a){for(int r=0;r<12;r++){u64 c[5],b[25];
  _Pragma("GCC unroll 5") for(int x=0;x<5;x++)c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
  _Pragma("GCC unroll 25") for(int i=0;i<25;i++){int x=i%5,y=i/5;u64 t=a[i]^c[(x+4)%5]^RL(c[(x+1)%5],1);b[y+5*((2*x+3*y)%5)]=RL(t,RO[i]);}
  _Pragma("GCC unroll 25") for(int i=0;i<25;i++){int x=i%5,y=i-x;a[i]=b[i]^(~b[y+(x+1)%5]&b[y+(x+2)%5]);}
  a[0]^=RC[r];}}
/* hash n inputs of iw words each into outputs of ow words; calls = 1 for H, 2 for G; the index goes in as an address */
static void layer(const u64*in,int iw,u64*out,int ow,u64 n,int calls,u64 dom){
  V k=_mm512_set_epi64(7,6,5,4,3,2,1,0),gi=_mm512_mullo_epi64(k,_mm512_set1_epi64(iw)),go=_mm512_mullo_epi64(k,_mm512_set1_epi64(ow));
  for(u64 o=0;o<n;o+=8){V a[25];__mmask8 m=n-o>=8?255:(1<<(n-o))-1;
    for(int i=0;i<25;i++)a[i]=i<iw?_mm512_mask_i64gather_epi64(_mm512_setzero_si512(),m,gi,in+iw*o+i,8):_mm512_setzero_si512();
    a[16]=X(a[16],_mm512_add_epi64(_mm512_set1_epi64(dom<<40|o),k));
    for(int c=0;c<calls;c++)kp8(a);
    for(int i=0;i<ow;i++)_mm512_mask_i64scatter_epi64(out+ow*o+i,m,go,a[i],8);}}
/* a binary tree over n leaves of iw words with nodes of ow words, down to top nodes; buf holds 2*n*ow words */
static u64 tree(const u64*leaf,int iw,int ow,u64 n,u64 top,int calls,u64*buf){u64*p=buf,h=n;layer(leaf,iw,p,ow,n,calls,0);
  for(int l=1;n>top;l++){u64 m=n/2;layer(p,2*ow,p+ow*n,ow,m,calls,l);p+=ow*n;n=m;h+=m;}return h+(p[0]==1);}

/* ---- GF(2^32) = GF(2)[x]/(x^32+x^7+x^3+x^2+1) ---- */
static u32 mul(u32 a,u32 b){u64 p=_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi32_si128(a),_mm_cvtsi32_si128(b),0));
  for(int i=0;i<2;i++){u64 h=p>>32;p=(p&0xffffffff)^h^h<<2^h<<3^h<<7;}return p;}
static u32 inv(u32 a){u32 r=1;for(int i=0;i<31;i++){a=mul(a,a);r=mul(r,a);}return r;}
static inline V mul8(V a,V c){V e=_mm512_clmulepi64_epi128(a,c,0),o=_mm512_clmulepi64_epi128(a,c,0x11),p=_mm512_unpacklo_epi64(e,o),M=_mm512_set1_epi64(0xffffffff);
  for(int i=0;i<2;i++){V h=_mm512_srli_epi64(p,32);p=X3(X3(_mm512_and_si512(p,M),h,_mm512_slli_epi64(h,2)),_mm512_slli_epi64(h,3),_mm512_slli_epi64(h,7));}return p;}

/* ---- additive FFT (Lin, Chung and Han) with points in GF(2^32). A symbol of GF(2^128) is four coordinates over GF(2^32).
   A block of 64 bytes holds 16 coordinates, byte-sliced: bytes 16j..16j+15 are byte j of each. A column is nb blocks. ---- */
typedef struct{V m[4];}Mat;               /* multiplication by a constant, as 16 bit matrices for GF2P8AFFINEQB */
static u32 W[32][32]; static Mat T[32][32],P[32][32];   /* W[i][b] = normalised subspace polynomial i at basis point b; P = prefix sums */
static Mat matof(u32 c){u64 q[4][4];for(int j=0;j<4;j++)for(int i=0;i<4;i++){u64 A=0;for(int r=0;r<8;r++){u8 mk=0;
    for(int s=0;s<8;s++){mk|=(mul(c,1u<<(8*i+s))>>(8*j+r)&1)<<s;}
    A|=(u64)mk<<(8*(7-r));}q[j][i]=A;}
  Mat M;for(int r=0;r<4;r++)M.m[r]=_mm512_set_epi64(q[3][(3+r)&3],q[3][(3+r)&3],q[2][(2+r)&3],q[2][(2+r)&3],q[1][(1+r)&3],q[1][(1+r)&3],q[0][r],q[0][r]);return M;}
static inline V app(V z,const Mat*M){return X(X3(_mm512_gf2p8affine_epi64_epi8(z,M->m[0],0),_mm512_gf2p8affine_epi64_epi8(_mm512_shuffle_i64x2(z,z,0x39),M->m[1],0),
  _mm512_gf2p8affine_epi64_epi8(_mm512_shuffle_i64x2(z,z,0x4e),M->m[2],0)),_mm512_gf2p8affine_epi64_epi8(_mm512_shuffle_i64x2(z,z,0x93),M->m[3],0));}
static inline void addm(Mat*a,const Mat*b){for(int r=0;r<4;r++)a->m[r]=X(a->m[r],b->m[r]);}
static void setup(void){u32 w[32];for(int b=0;b<32;b++)w[b]=1u<<b;
  for(int i=0;i<31;i++){u32 s=inv(w[i]);for(int b=0;b<32;b++){W[i][b]=mul(w[b],s);T[i][b]=matof(W[i][b]);}
    for(int b=i+1;b<32;b++){P[i][b]=T[i][b];if(b>i+1)addm(&P[i][b],&P[i][b-1]);}
    u32 wi=w[i];for(int b=0;b<32;b++)w[b]=mul(w[b],w[b]^wi);}}
static Mat twid(int i,u32 x){Mat M;memset(&M,0,sizeof M);for(int b=i+1;b<32;b++)if(x>>b&1)addm(&M,&T[i][b]);return M;}
static inline void fly(V*a,V*b,u64 n,const Mat*M){Mat m=*M;for(u64 k=0;k<n;k++){V y=b[k],x=X(a[k],app(y,&m));a[k]=x;b[k]=X(x,y);}}
/* coefficients to values on the points x, x+1, ..., x+2^l-1 (x a multiple of 2^l) */
static void fft(V*a,int l,int nb,u32 x){
  if(((u64)nb<<l)>4096){Mat M=twid(l-1,x);u64 h=(u64)nb<<(l-1);fly(a,a+h,h,&M);fft(a,l-1,nb,x);fft(a+h,l-1,nb,x|1u<<(l-1));return;}
  for(int i=l-1;i>=0;i--){Mat M=twid(i,x);u64 h=(u64)nb<<i,n=1ULL<<(l-1-i);
    for(u64 j=0;j<n;j++){if(j)addm(&M,&P[i][i+1+__builtin_ctzll(j)]);fly(a+2*h*j,a+2*h*j+h,h,&M);}}}
/* values on the 2^s points from x only, out of k <= 2^l coefficients: follow one branch of the recursion */
static void branch(const V*c,u64 k,int l,int s,int nb,u32 x,V*t){u64 in=0;   /* the first "in" blocks of the current word are in t, the rest still in c */
  for(int i=l-1;i>=s;i--){u64 h=(u64)nb<<i,u=k*nb;if(u<=h)continue;u-=h;Mat M=twid(i,x);if(x>>i&1)addm(&M,&T[i][i]);
    for(u64 j=0;j<u;j++)t[j]=X(j<in?t[j]:c[j],app(h+j<in?t[h+j]:c[h+j],&M));
    if(u>in)in=u;
    if(in>h)in=h;
    k=1ULL<<i;}
  fft(t,s,nb,x);}
static u32 coord(const V*z){const u8*b=(const u8*)z;return b[0]|b[16]<<8|b[32]<<16|(u32)b[48]<<24;}
static u32 direct(const V*c,u64 k,int nb,u32 x){u32 w[32],r=0;for(int i=0;i<31;i++){w[i]=0;for(int b=i;b<32;b++)if(x>>b&1)w[i]^=W[i][b];}
  for(u64 j=0;j<k;j++){u32 y=coord(c+j*nb);for(int i=0;j>>i;i++)if(j>>i&1)y=mul(y,w[i]);r^=y;}return r;}
static void*mem(u64 n){void*p=aligned_alloc(64,(n+63)/64*64);memset(p,1,n);return p;}
static V*randv(u64 n,u64 z){u64*p=mem(64*(n+z));for(u64 i=0;i<8*n;i++)p[i]=rnd();memset(p+8*n,0,64*z);return(V*)p;}

/* ---- GF(2^128) and GF(2^256) = GF(2^128)[y]/(y^2+y+x^121) ---- */
typedef __m128i F; typedef struct{F a,b;}E;
static inline F red(F lo,F hi){F p=_mm_set_epi64x(0,0x87),t=_mm_clmulepi64_si128(hi,p,0x01);lo=_mm_xor_si128(lo,_mm_slli_si128(t,8));
  hi=_mm_xor_si128(hi,_mm_srli_si128(t,8));return _mm_xor_si128(lo,_mm_clmulepi64_si128(hi,p,0));}
static inline F fm(F a,F b){F m=_mm_xor_si128(_mm_clmulepi64_si128(a,b,1),_mm_clmulepi64_si128(a,b,0x10));
  return red(_mm_xor_si128(_mm_clmulepi64_si128(a,b,0),_mm_slli_si128(m,8)),_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x11),_mm_srli_si128(m,8)));}
static inline E em(E x,E y){F p=fm(x.a,y.a),q=fm(x.b,y.b),r=fm(_mm_xor_si128(x.a,x.b),_mm_xor_si128(y.a,y.b));
  return(E){_mm_xor_si128(p,fm(q,_mm_set_epi64x(1ULL<<57,0))),_mm_xor_si128(r,p)};}

int main(int argc,char**argv){int lk=argc>1?atoi(argv[1]):23;u64 z=0;double t;setup();
  { /* tags: five polynomials of degree 5 at 49*3^10 points, one call of G each, 22 bits kept, 49 to a leaf, then the tag tree */
    u64 n=2893401,nl=n/49;u32*tg=mem(4*n+64);u64*lf=mem(136*nl+64),*buf=mem(128*nl+1024);V f[30];for(int i=0;i<30;i++)f[i]=_mm512_set1_epi64((u32)rnd());
    t=now();for(u64 c=0;c<n;c+=8){V x=_mm512_add_epi64(_mm512_set1_epi64(c),_mm512_set_epi64(7,6,5,4,3,2,1,0)),s[5],a[25];
      for(int i=0;i<5;i++){s[i]=f[6*i+5];for(int j=4;j>=0;j--)s[i]=X(mul8(s[i],x),f[6*i+j]);}
      for(int i=0;i<25;i++)a[i]=i<4?f[i]:_mm512_setzero_si512();
      a[4]=X(x,_mm512_slli_epi64(s[0],32));a[5]=X(s[1],_mm512_slli_epi64(s[2],32));a[6]=X(s[3],_mm512_slli_epi64(s[4],32));
      kp8(a);kp8(a);_mm256_storeu_si256((void*)(tg+c),_mm512_cvtepi64_epi32(a[0]));}
    double t1=now();for(u64 l=0;l<nl;l++){u64*o=lf+17*l;memset(o,0,136);for(int i=0;i<49;i++){u64 v=tg[49*l+i]&0x3fffff;int b=22*i;o[b/64]|=v<<b%64;if(b%64>42)o[b/64+1]|=v>>(64-b%64);}}
    z^=tree(lf,17,8,nl,8,1,buf);printf("tags_ms %.1f\ntag_tree_ms %.1f\n",(t1-t)*1e3,(now()-t1)*1e3);free(tg);free(lf);free(buf);}
  { /* one try of a wallet's grind is a call of H and a call of G; one try of a node's grind is a call of G */
    V acc=_mm512_setzero_si512();u64 n=1<<22;for(int h=1;h>=0;h--){t=now();for(u64 c=0;c<n;c+=8){V a[25];for(int i=0;i<25;i++)a[i]=_mm512_set1_epi64(i);
      a[16]=_mm512_add_epi64(_mm512_set1_epi64(c),_mm512_set_epi64(7,6,5,4,3,2,1,0));if(h){kp8(a);for(int i=3;i<25;i++)a[i]=_mm512_set1_epi64(i);}kp8(a);kp8(a);acc=X(acc,a[0]);}
      printf(h?"wallet_try_ns %.1f\n":"node_try_ns %.1f\n",(now()-t)*1e9/n);}z^=_mm512_reduce_add_epi64(acc);}
  { /* tree 2: 8 rows of 17,376 symbols on 31*2^15 points, columns of 128 bytes, binary tree of 64-byte nodes */
    u64 k=17376,nc=31,n=nc<<15;V*c=randv(2*k,2*(32768-k)),*w=mem(128*n),*s=mem(128<<15);u64*buf=mem(128*n+1024);
    t=now();for(u64 j=0;j<nc;j++){memcpy(w+(j<<16),c,128<<15);fft(w+(j<<16),15,2,j<<15);}
    double t1=now();z^=tree((u64*)w,16,8,n,31,1,buf);double t2=now();int ok=1;
    for(int i=0;i<4;i++){u32 x=rnd()%n;ok&=coord(w+2*x)==direct(c,k,2,x);}
    printf("enc2_ms %.1f\ntree2_ms %.1f\n",(t1-t)*1e3,(t2-t1)*1e3);
    /* one subtree of 256 leaves, recomputed from the message */
    int r=400;t=now();for(int i=0;i<r;i++){u32 x=rnd()%n&~255u;branch(c,k,15,8,2,x,s);ok&=!memcmp(s,w+2*x,128*256);z^=tree((u64*)s,16,8,256,1,1,buf);}
    printf("subtree_us %.1f\nencodings_correct %d\n",(now()-t)*1e6/r,ok);free(c);free(w);free(s);free(buf);}
  { /* keel: 4 rows of 2^lk symbols at rate 1/4, columns of 64 bytes, forest under G with 32-byte slots for its values */
    u64 k=1ULL<<lk,n=4*k;V*c=randv(k,0),*w=mem(64*n);u64*buf=mem(64*n+1024);
    t=now();for(u64 j=0;j<4;j++){memcpy(w+j*k,c,64*k);fft(w+j*k,lk,1,j*k);}
    double t1=now();u64 h=tree((u64*)w,8,4,n,1<<15,2,buf);double t2=now();u32 x=rnd()%n;
    printf("keel_log2_columns %d\nkeel_enc_ns_per_byte %.3f\nkeel_hash_ns %.1f\nkeel_correct %d\n",lk+2,(t1-t)*1e9/(64*n),(t2-t1)*1e9/h,coord(w+x)==direct(c,k,1,x));free(c);free(w);free(buf);}
  { /* single calls, as a validator makes them for one part; products in GF(2^256) */
    u64 a[25]={1},n=1<<21;t=now();for(u64 c=0;c<n;c++){a[4]^=c;kp1(a);}printf("scalar_H_ns %.1f\n",(now()-t)*1e9/n);z^=a[0];
    n=1<<18;E*v=mem(32*n),s={_mm_setzero_si128(),_mm_setzero_si128()};for(u64 i=0;i<4*n;i++)((u64*)v)[i]=rnd();
    t=now();for(int r=0;r<16;r++)for(u64 i=0;i+1<n;i++){E p=em(v[i],v[i+1]);s.a=_mm_xor_si128(s.a,p.a);s.b=_mm_xor_si128(s.b,p.b);v[i].a=_mm_xor_si128(v[i].a,p.b);}
    printf("E_mul_ns %.1f\n",(now()-t)*1e9/(16*n));z^=_mm_cvtsi128_si64(s.a)^_mm_cvtsi128_si64(s.b);}
  return z==1;}
