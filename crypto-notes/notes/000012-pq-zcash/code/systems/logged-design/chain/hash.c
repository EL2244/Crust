// hash.c: h (whole TurboSHAKE256 calls), trees, tower product, ML-KEM and SLH-DSA (OpenSSL).
#include <openssl/evp.h>
#include <openssl/core_names.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef unsigned char u8;
#include <openssl/crypto.h>
__attribute__((constructor)) static void noconf(void){OPENSSL_init_crypto(OPENSSL_INIT_NO_LOAD_CONFIG,0);} // no openssl.cnf, no OPENSSL_CONF
void*gen(const char*alg,u8*seed,int n,u8*pub,size_t pl){EVP_PKEY*k=0; EVP_PKEY_CTX*c=EVP_PKEY_CTX_new_from_name(0,alg,0); OSSL_PARAM p[2]={OSSL_PARAM_construct_octet_string("seed",seed,n),OSSL_PARAM_construct_end()};
 if(EVP_PKEY_keygen_init(c)<1||EVP_PKEY_CTX_set_params(c,p)<1||EVP_PKEY_generate(c,&k)<1||EVP_PKEY_get_raw_public_key(k,pub,&pl)<1)k=0; EVP_PKEY_CTX_free(c); return k;}
void rel(void*k){EVP_PKEY_free(k);}
int enc(const char*alg,u8*ek,int el,u8*coin,u8*ct,size_t a,u8*ss){EVP_PKEY*k=EVP_PKEY_new_raw_public_key_ex(0,alg,0,ek,el); if(!k)return 0; EVP_PKEY_CTX*c=EVP_PKEY_CTX_new_from_pkey(0,k,0); OSSL_PARAM p[2]={OSSL_PARAM_construct_octet_string("ikme",coin,32),OSSL_PARAM_construct_end()}; size_t b=32;
 int r=EVP_PKEY_encapsulate_init(c,p)>0&&EVP_PKEY_encapsulate(c,ct,&a,ss,&b)>0; EVP_PKEY_CTX_free(c); EVP_PKEY_free(k); return r;}
int dec(void*k,u8*ct,size_t a,u8*ss){EVP_PKEY_CTX*c=EVP_PKEY_CTX_new_from_pkey(0,k,0); size_t b=32; int r=EVP_PKEY_decapsulate_init(c,0)>0&&EVP_PKEY_decapsulate(c,ss,&b,ct,a)>0; EVP_PKEY_CTX_free(c); return r;}
// stock SLH-DSA, pure, deterministic; k = 0: verify under pk
int slh(const char*alg,void*k,u8*pk,u8*m,size_t n,u8*s,size_t l){EVP_PKEY*p=k?k:EVP_PKEY_new_raw_public_key_ex(0,alg,0,pk,32); if(!p)return -1; EVP_PKEY_CTX*c=EVP_PKEY_CTX_new_from_pkey(0,p,0); EVP_SIGNATURE*a=EVP_SIGNATURE_fetch(0,alg,0); int d=1; OSSL_PARAM q[3]={OSSL_PARAM_construct_octet_string("context-string","pq clear",8),k?OSSL_PARAM_construct_int("deterministic",&d):OSSL_PARAM_construct_end(),OSSL_PARAM_construct_end()};
 int r=k?EVP_PKEY_sign_message_init(c,a,q)>0&&EVP_PKEY_sign(c,s,&l,m,n)>0:EVP_PKEY_verify_message_init(c,a,q)>0?EVP_PKEY_verify(c,s,l,m,n):-1; EVP_SIGNATURE_free(a); EVP_PKEY_CTX_free(c); if(!k)EVP_PKEY_free(p); return r;}
static const u64 RC[12]={0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
static const int RHO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define ROL(a,r) ((a)<<(r)|(a)>>(-(r)&63))
#define U _Pragma("GCC unroll 25")
static void kp(u64*A){for(int r=0;r<12;r++){u64 C[5],B[25]; U for(int x=0;x<5;x++)C[x]=A[x]^A[x+5]^A[x+10]^A[x+15]^A[x+20];
 U for(int x=0;x<5;x++){u64 D=C[(x+4)%5]^ROL(C[(x+1)%5],1); U for(int y=0;y<5;y++){u64 t=A[x+5*y]^D; B[y+5*((2*x+3*y)%5)]=ROL(t,RHO[x+5*y]);}}
 U for(int i=0;i<25;i++)A[i]=B[i]^(~B[i/5*5+(i+1)%5]&B[i/5*5+(i+2)%5]); A[0]^=RC[r];}}
#define PD (0x9FULL<<56)
void h2(const u8*a,int na,const u8*b,int nb,u64 w,u8*o){u64 A[25]={0}; memcpy(A,a,na); memcpy(A+8,b,nb); A[16]=w|PD; kp(A); memcpy(o,A,64);}
void hl(const u8*d,size_t n,u64 w,u8*o,size_t k){u64 A[25]={0},b[17]; for(;n>128;){size_t c=n<136?n:136; memset(b,0,136); memcpy(b,d,c); for(int i=0;i<17;i++)A[i]^=b[i]; kp(A); d+=c; n-=c;} memset(b,0,136); memcpy(b,d,n); for(int i=0;i<16;i++)A[i]^=b[i]; A[16]^=w|PD; for(;;){kp(A); memcpy(o,A,k<136?k:136); if(k<=136)return; k-=136; o+=136;}}
void climb(const u8*x,u64 dir,const u8*s,int n,u64 w,u8*o){memmove(o,x,64); for(int i=0;i<n;i++,s+=64)if(dir>>i&1)h2(s,64,o,64,w+i+1,o); else h2(o,64,s,64,w+i+1,o);}
void level(const u8*p,size_t n,const u8*e,u64 w,u8*o){for(size_t i=0;i<n;i+=2)h2(p+64*i,64,i+1<n?p+64*i+64:e,64,w,o+32*i);} // one level up; e fills an odd end
void fleaf(const u8*k,size_t n,u64 w,u8*o){for(size_t j=0;j<n;j++)h2(k+96*j,64,k+96*j+64,64,w,o+64*j);}
static void tw(const u8*a,const u8*b,u8*o,int n){if(n==1){int r=0; for(int i=7;i>=0;i--)r=r<<1^(r>>7)*0x11b^(*b>>i&1)**a; *o=r; return;} n/=2; u8 p[4][8],g[8]={0},t[8]; for(int i=0;i<4;i++)tw(a+i/2*n,b+i%2*n,p[i],n); if(n>1)g[n/2]=1; else *g=0x21; tw(p[3],g,t,n); for(int i=0;i<n;i++)o[i]=p[0][i]^p[3][i],o[n+i]=p[1][i]^p[2][i]^t[i];}
void hk(const u8*m,const u8*y,u8*o){memset(o,0,112); for(int j=0;j<7;j++)for(int i=0;i<3;i++){u8 t[16]; tw(m+16*(i+j),y+16*i,t,16); for(int k=0;k<16;k++)o[16*j+k]^=t[k];}}
typedef uint32_t u32;
#define GB_TYPES
#define GBP "pq logged G "
#include "blake_calls.h"
void go(int a,const char*r,const u8*p,u64 n,u8*o,int k){u64 m[16]; b2in(a,r,p,n,m); for(int j=0;j<k;j++)b2out(m,j,o+64*j);}
