// clang -O3 -march=native stage_one.c -o stage_one
// Stage 1 of Dec*: K-PKE.Decrypt for 32 keys per batch, tested against schoolbook arithmetic.
// For timing, nh Keccak-f calls per key on dummy inputs stand in for the stage's hashes.
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define Q 3329
typedef __m512i V; static int Z[128],G[128];
static int pw(int b,int e){int r=1;while(e){if(e&1)r=r*b%Q;b=b*b%Q;e>>=1;}return r;}
static int br(int x){int r=0;for(int i=0;i<7;i++)r|=((x>>i)&1)<<(6-i);return r;}
static int cen(int x){x%=Q;if(x<0)x+=Q;return x>Q/2?x-Q:x;}
static void ntt(int*f){int k=1;for(int l=128;l>=2;l/=2)for(int s=0;s<256;s+=2*l){int z=Z[k++];for(int j=s;j<s+l;j++){int t=z*f[j+l]%Q;f[j+l]=(f[j]-t+Q)%Q;f[j]=(f[j]+t)%Q;}}}
static int16_t zm[128],zq[128];
static inline V mm(V a,int16_t z,int16_t q){V h=_mm512_mulhi_epi16(a,_mm512_set1_epi16(z)),l=_mm512_mullo_epi16(a,_mm512_set1_epi16(q));return _mm512_sub_epi16(h,_mm512_mulhi_epi16(l,_mm512_set1_epi16(Q)));}
static inline V red(V a){V t=_mm512_mulhrs_epi16(a,_mm512_set1_epi16(10));return _mm512_sub_epi16(a,_mm512_mullo_epi16(t,_mm512_set1_epi16(Q)));}
static const uint64_t RC[24]={1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008};
#define T _mm512_ternarylogic_epi64
#define R(x,y,n) b[y+5*((2*x+3*y)%5)]=_mm512_rol_epi64(T(a[x+5*y],c[(x+4)%5],d[(x+1)%5],0x96),n);
static void kf(V*s){V a[25],b[25],c[5],d[5];memcpy(a,s,sizeof a);for(int r=0;r<24;r++){
 _Pragma("unroll")for(int x=0;x<5;x++){c[x]=T(T(a[x],a[x+5],a[x+10],0x96),a[x+15],a[x+20],0x96);d[x]=_mm512_rol_epi64(c[x],1);}
 R(0,0,0)R(1,0,1)R(2,0,62)R(3,0,28)R(4,0,27)R(0,1,36)R(1,1,44)R(2,1,6)R(3,1,55)R(4,1,20)R(0,2,3)R(1,2,10)R(2,2,43)R(3,2,25)R(4,2,39)R(0,3,41)R(1,3,45)R(2,3,15)R(3,3,21)R(4,3,8)R(0,4,18)R(1,4,2)R(2,4,61)R(3,4,56)R(4,4,14)
 _Pragma("unroll")for(int y=0;y<25;y+=5)_Pragma("unroll")for(int x=0;x<5;x++)a[y+x]=T(b[y+x],b[y+(x+1)%5],b[y+(x+2)%5],0xD2);
 a[0]=_mm512_xor_si512(a[0],_mm512_set1_epi64(RC[r]));}memcpy(s,a,sizeof a);}
typedef struct{V s[128][4][2];}Keys; // pair p, rank r, half h: lane i (32 bit) = (s0,s1) of key 2i+h
typedef struct{int32_t a[128][4],b[128][4];int16_t v[256];}Ct;
static inline V mr(V e,V o){ // Montgomery 32->16, interleave keys
 V lo=_mm512_mask_blend_epi16(0xAAAAAAAA,e,_mm512_slli_epi32(o,16)),hi=_mm512_mask_blend_epi16(0xAAAAAAAA,_mm512_srli_epi32(e,16),o);
 return _mm512_sub_epi16(hi,_mm512_mulhi_epi16(_mm512_mullo_epi16(lo,_mm512_set1_epi16(-3327)),_mm512_set1_epi16(Q)));} // Seiler's signed Montgomery reduction (ePrint 2018/039)
static void dec(const Keys*k,const Ct*c,V*m){V f[256];
 for(int p=0;p<128;p++){V x0=_mm512_setzero_si512(),x1=x0,y0=x0,y1=x0;for(int r=0;r<4;r++){V A=_mm512_set1_epi32(c->a[p][r]),B=_mm512_set1_epi32(c->b[p][r]);
  x0=_mm512_dpwssd_epi32(x0,k->s[p][r][0],A);x1=_mm512_dpwssd_epi32(x1,k->s[p][r][1],A);y0=_mm512_dpwssd_epi32(y0,k->s[p][r][0],B);y1=_mm512_dpwssd_epi32(y1,k->s[p][r][1],B);}
  f[2*p]=mr(x0,x1);f[2*p+1]=mr(y0,y1);}
 int i=127,lv=0;for(int l=2;l<=128;l*=2,lv++)for(int s=0;s<256;s+=2*l){int16_t z=zm[i],q=zq[i];i--;for(int j=s;j<s+l;j++){V t=f[j],u=f[j+l];V a=_mm512_add_epi16(t,u);if(lv==2||lv==4||lv==6)a=red(a);f[j]=a;f[j+l]=mm(_mm512_sub_epi16(u,t),z,q);}}
 for(int w=0;w<16;w++){V acc=_mm512_setzero_si512();for(int b=0;b<16;b++){V x=red(_mm512_sub_epi16(_mm512_set1_epi16(c->v[16*w+b]),f[16*w+b]));
  __mmask32 t=_mm512_cmpgt_epi16_mask(_mm512_abs_epi16(x),_mm512_set1_epi16(832));acc=_mm512_mask_add_epi16(acc,t,acc,_mm512_set1_epi16(1<<b));}m[w]=acc;}}
static int hsh(const V*m,int nh){int hit=0;const __m128i*mp=(const __m128i*)m;for(int g=0;g<4;g++){V M[4],s[25],c[4];for(int l=0;l<4;l++){V x=_mm512_setzero_si512();for(int w=0;w<4;w++)x=_mm512_or_si512(x,_mm512_slli_epi64(_mm512_cvtepu16_epi64(mp[(4*l+w)*4+g]),16*w));c[l]=M[l]=x;}
 for(int h=0;h<nh;h++){for(int i=0;i<25;i++)s[i]=_mm512_set1_epi64(RC[i%24]+h);for(int l=0;l<4;l++){s[l]=_mm512_xor_si512(s[l],c[l]);s[l+4]=_mm512_xor_si512(s[l+4],M[l]);}kf(s);memcpy(c,s,sizeof c);}
 __mmask8 e=255;for(int l=0;l<4;l++)e&=_mm512_cmpeq_epi64_mask(c[l],M[l]);hit|=e<<(8*g);}return hit;}
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
#define NC 256
int main(){for(int i=0;i<128;i++){Z[i]=pw(17,br(i));G[i]=pw(17,2*br(i)+1);zm[i]=cen(Z[i]*2285);zq[i]=(int16_t)(zm[i]*-3327);}
 V z[25];memset(z,0,sizeof z);kf(z);int kok=((uint64_t*)z)[0]==0xF1258F7940E1DDE7ULL;printf("keccak %s\n",kok?"ok":"BAD");
 int NB=64;Keys*K=aligned_alloc(64,NB*sizeof(Keys));static int S[32][4][256],U[NC][4][256];static Ct C[NC];
 int sc=2285*3303%Q;
 for(int b=NB-1;b>=0;b--)for(int k=0;k<32;k++)for(int r=0;r<4;r++){int f[256];for(int j=0;j<256;j++){int x=rand();S[k][r][j]=(x&1)+(x>>1&1)-(x>>2&1)-(x>>3&1);f[j]=(S[k][r][j]+Q)%Q;}ntt(f);
  for(int p=0;p<128;p++){int16_t*d=(int16_t*)&K[b].s[p][r][k&1];d[2*(k/2)]=cen(f[2*p]*sc);d[2*(k/2)+1]=cen(f[2*p+1]*sc);}}
 for(int c=0;c<NC;c++){for(int r=0;r<4;r++){int f[256];for(int j=0;j<256;j++)U[c][r][j]=f[j]=((rand()&2047)*Q+1024)>>11;ntt(f);for(int p=0;p<128;p++){C[c].a[p][r]=(uint16_t)cen(f[2*p])|(uint32_t)cen(f[2*p+1]*G[p])<<16;C[c].b[p][r]=(uint16_t)cen(f[2*p+1])|(uint32_t)cen(f[2*p])<<16;}}
  for(int j=0;j<256;j++)C[c].v[j]=cen(((rand()&31)*Q+16)>>5);}
 long bad=0,tot=0;for(int c=0;c<32;c++){V m[16];dec(K,C+c,m);for(int k=0;k<32;k++)for(int j=0;j<256;j++){int a=0;for(int r=0;r<4;r++)for(int i=0;i<256;i++)a+=(i<=j?1:-1)*S[k][r][i]*U[c][r][(j-i)&255];int x=((C[c].v[j]-a)%Q+Q)%Q;int bit=((2*x+Q/2)/Q)&1;bad+=bit!=((((uint16_t*)&m[j/16])[k]>>(j%16))&1);tot++;}}
 printf("bits wrong %ld of %ld\n",bad,tot);if(bad||!kok)return 1;
 for(int nh=0;nh<=6;nh+=(nh?1:5))for(int rep=0;rep<3;rep++){int h=0;double t=now();for(int b=0;b<NB;b++)for(int c=0;c<NC;c++){V m[16];dec(K+b,C+c,m);h|=nh?hsh(m,nh):((int*)m)[c&63];}t=now()-t;printf("nh %d: %.3f us a key trial (%d)\n",nh,1e6*t/(NB*32.0*NC),h&1);}
}
