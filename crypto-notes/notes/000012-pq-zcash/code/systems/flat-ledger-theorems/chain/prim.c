// prim.c: stock signer and KEM (OpenSSL), and a scalar 12-round call
#include <openssl/evp.h>
#include <openssl/core_names.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef unsigned char u8;
void*gen(const char*alg,u8*seed,int n,u8*pub,size_t*pl){EVP_PKEY*k=0; EVP_PKEY_CTX*c=EVP_PKEY_CTX_new_from_name(0,alg,0); OSSL_PARAM p[2]={OSSL_PARAM_construct_octet_string("seed",seed,n),OSSL_PARAM_construct_end()};
 if(EVP_PKEY_keygen_init(c)<1||EVP_PKEY_CTX_set_params(c,p)<1||EVP_PKEY_generate(c,&k)<1||EVP_PKEY_get_raw_public_key(k,pub,pl)<1)k=0; EVP_PKEY_CTX_free(c); return k;}
void rel(void*k){EVP_PKEY_free(k);}
static int sv(const char*alg,EVP_PKEY*k,u8*ctx,int cl,u8*m,int ml,u8*s,size_t sl,int v){int one=1,r; EVP_PKEY_CTX*c=EVP_PKEY_CTX_new_from_pkey(0,k,0); EVP_SIGNATURE*a=EVP_SIGNATURE_fetch(0,alg,0);
 OSSL_PARAM p[3]={OSSL_PARAM_construct_octet_string("context-string",ctx,cl),v?OSSL_PARAM_construct_end():OSSL_PARAM_construct_int("deterministic",&one),OSSL_PARAM_construct_end()};
 r=v?EVP_PKEY_verify_message_init(c,a,p)>0&&EVP_PKEY_verify(c,s,sl,m,ml)==1:EVP_PKEY_sign_message_init(c,a,p)>0&&EVP_PKEY_sign(c,s,&sl,m,ml)>0; EVP_SIGNATURE_free(a); EVP_PKEY_CTX_free(c); return r;}
int sign(const char*alg,void*k,u8*ctx,int cl,u8*m,int ml,u8*s,int sl){return sv(alg,k,ctx,cl,m,ml,s,sl,0);}
int ver(const char*alg,u8*pk,int pl,u8*ctx,int cl,u8*m,int ml,u8*s,int sl){EVP_PKEY*k=EVP_PKEY_new_raw_public_key_ex(0,alg,0,pk,pl); if(!k)return 0; int r=sv(alg,k,ctx,cl,m,ml,s,sl,1); EVP_PKEY_free(k); return r;}
int enc(const char*alg,u8*ek,int el,u8*coin,u8*ct,u8*ss){EVP_PKEY*k=EVP_PKEY_new_raw_public_key_ex(0,alg,0,ek,el); if(!k)return 0; EVP_PKEY_CTX*c=EVP_PKEY_CTX_new_from_pkey(0,k,0); OSSL_PARAM p[2]={OSSL_PARAM_construct_octet_string("ikme",coin,32),OSSL_PARAM_construct_end()}; size_t a=1088,b=32;
 int r=EVP_PKEY_encapsulate_init(c,p)>0&&EVP_PKEY_encapsulate(c,ct,&a,ss,&b)>0; EVP_PKEY_CTX_free(c); EVP_PKEY_free(k); return r;}
int dec(void*k,u8*ct,u8*ss){EVP_PKEY_CTX*c=EVP_PKEY_CTX_new_from_pkey(0,k,0); size_t b=32; int r=EVP_PKEY_decapsulate_init(c,0)>0&&EVP_PKEY_decapsulate(c,ss,&b,ct,1088)>0; EVP_PKEY_CTX_free(c); return r;}
static const u64 RC[12]={0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
static const int RHO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define ROL(a,r) ((a)<<(r)|(a)>>(-(r)&63))
#define U _Pragma("GCC unroll 25")
static void kp(u64*A){for(int r=0;r<12;r++){u64 C[5],B[25]; U for(int x=0;x<5;x++)C[x]=A[x]^A[x+5]^A[x+10]^A[x+15]^A[x+20];
 U for(int x=0;x<5;x++){u64 D=C[(x+4)%5]^ROL(C[(x+1)%5],1); U for(int y=0;y<5;y++){u64 t=A[x+5*y]^D; B[y+5*((2*x+3*y)%5)]=ROL(t,RHO[x+5*y]);}}
 U for(int i=0;i<25;i++)A[i]=B[i]^(~B[i/5*5+(i+1)%5]&B[i/5*5+(i+2)%5]); A[0]^=RC[r];}}
void h1(const u8*in,u64 pad,u8*o){u64 A[25]={0}; memcpy(A,in,128); A[16]=pad; kp(A); memcpy(o,A,64);}
void climb(const u8*x,u64 dir,const u8*sib,int n,u64 pad,u8*o){u8 b[128]; memcpy(o,x,64); for(int i=0;i<n;i++){int s=dir>>i&1; memcpy(b+64*s,o,64); memcpy(b+64-64*s,sib+64*i,64); h1(b,pad+i+1,o);}}
