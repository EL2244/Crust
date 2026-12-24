// utilities: scalar K, vector helpers, transcript, pad ledger
typedef u128 K;
#define ZZ _mm512_setzero_si512()
#define LDU(p) _mm512_loadu_si512(p)
#define STU(p,x) _mm512_storeu_si512(p,x)
static inline K M(K a,K b){__m128i x=_mm_loadu_si128((__m128i*)&a),y=_mm_loadu_si128((__m128i*)&b),p=_mm_set1_epi64x(0x87),l=_mm_clmulepi64_si128(x,y,0),h=_mm_clmulepi64_si128(x,y,17),m=_mm_clmulepi64_si128(x,y,1)^_mm_clmulepi64_si128(x,y,16);
 m^=_mm_clmulepi64_si128(h,p,1)^_mm_bslli_si128(h,8);l^=_mm_clmulepi64_si128(m,p,1)^_mm_bslli_si128(m,8);K r;_mm_storeu_si128((__m128i*)&r,l);return r;}
static K SQ(K a,int n){while(n--)a=M(a,a);return a;}
static K INV(K a){K b=a;for(int k=1;k<64;k=2*k+1){b=M(SQ(b,k),b);b=M(M(b,b),a);}return M(b,b);}
static K SX;static inline K RT_(K a){u64 l=a,h=a>>64,E=0x5555555555555555ULL;return (K)(_pext_u64(l,E)|_pext_u64(h,E)<<32)^M(SX,_pext_u64(l,~E)|_pext_u64(h,~E)<<32);}
static u128 ly_inv(u128);static void binv(K*a,int n){K p[64];p[0]=1;for(int i=0;i<n;i++)p[i+1]=M(p[i],a[i]);K x=ly_inv(p[n]);for(int i=n-1;i>=0;i--){K y=M(p[i],x);x=M(x,a[i]);a[i]=y;}}
#define X64 ((K)1<<64)
typedef struct{Z l,m,h;}AC;
INL void mac(AC*c,Z a,Z b){c->l=X(c->l,CL(a,b,0));c->h=X(c->h,CL(a,b,17));c->m=X(c->m,CL(sw(a),sw(b),0));}
INL Z acr(AC*c){return red(c->l,X3(c->m,c->l,c->h),c->h);}
static K dot(const K*a,const K*b,int n){AC c={ZZ,ZZ,ZZ};int i=0;for(;i+4<=n;i+=4)mac(&c,LDU(a+i),LDU(b+i));K r=hx(acr(&c));for(;i<n;i++)r^=M(a[i],b[i]);return r;}
static void dot2(const K*a,const K*b,const K*d,const K*e,int n,K*o){AC c={ZZ,ZZ,ZZ},f=c;int i=0;for(;i+4<=n;i+=4)mac(&c,LDU(a+i),LDU(b+i)),mac(&f,LDU(d+i),LDU(e+i));o[0]=hx(acr(&c));o[1]=hx(acr(&f));for(;i<n;i++)o[0]^=M(a[i],b[i]),o[1]^=M(d[i],e[i]);}
// o=l+r*h (l may be 0)
#define WK(r,P,Q,k0,k1) {Z r0=bk(r),r1=X(CL(r0,B64(0x87),1),_mm512_bslli_epi128(r0,8));P=_mm512_unpacklo_epi64(r1,r0);Q=_mm512_unpackhi_epi64(r1,r0);k0=X(k0,CL(P,P,1));k1=X(k1,CL(Q,Q,1));}
INL Z wfx(Z a,Z P,Z Q,Z k0,Z k1){Z x=X(a,P),y=X(a,Q),f=CL(a,a,1),mi=X3(CL(y,y,1),f,k1);return X3(X3(CL(x,x,1),f,k0),CL(mi,B64(0x87),1),_mm512_bslli_epi128(mi,8));}
static void axp(K*o,const K*l,const K*h,K r,int n){int i=0;if(n>3){Z P,Q,k0=ZZ,k1=ZZ;WK(r,P,Q,k0,k1)if(l)for(;i+4<=n;i+=4)STU(o+i,wfx(LDU(h+i),P,Q,X(k0,LDU(l+i)),k1));else for(;i+4<=n;i+=4)STU(o+i,wfx(LDU(h+i),P,Q,k0,k1));}for(;i<n;i++)o[i]=(l?l[i]:0)^M(r,h[i]);}
static void lin(K*o,const K*a,long st,const K*c,int q,int n){Z P[16],Q[16],k0=ZZ,k1=ZZ;int i=0;if(n>3){for(int s=0;s<q;s++)WK(c[s],P[s],Q[s],k0,k1)
 for(;i+4<=n;i+=4){Z lo=k0,mi=k1;for(int s=0;s<q;s++){Z z=LDU(a+s*st+i),x=X(z,P[s]),y=X(z,Q[s]),f=CL(z,z,1);lo=X3(lo,CL(x,x,1),f);mi=X3(mi,CL(y,y,1),f);}STU(o+i,X3(lo,CL(mi,B64(0x87),1),_mm512_bslli_epi128(mi,8)));}}
 for(;i<n;i++){K y=0;for(int s=0;s<q;s++)y^=M(c[s],a[s*st+i]);o[i]=y;}}
// SHA-256 compression
static const uint32_t AL KS_[64]={0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
__attribute__((noinline)) void sx_sha(uint32_t*st,const void*d){_mm256_zeroupper();const __m128i bs=_mm_set_epi64x(0x0c0d0e0f08090a0bULL,0x0405060700010203ULL);__m128i s0=_mm_set_epi32(st[0],st[1],st[4],st[5]),s1=_mm_set_epi32(st[2],st[3],st[6],st[7]),a=s0,b=s1,m[4];
 for(int i=0;i<4;i++)m[i]=_mm_shuffle_epi8(_mm_loadu_si128((__m128i*)d+i),bs);
 _Pragma("unroll")for(int i=0;i<16;i++){__m128i w=_mm_add_epi32(m[i&3],_mm_load_si128((__m128i*)KS_+i));s1=_mm_sha256rnds2_epu32(s1,s0,w);s0=_mm_sha256rnds2_epu32(s0,s1,_mm_shuffle_epi32(w,0x0E));
  if(i<12)m[i&3]=_mm_sha256msg2_epu32(_mm_add_epi32(_mm_sha256msg1_epu32(m[i&3],m[(i+1)&3]),_mm_alignr_epi8(m[(i+3)&3],m[(i+2)&3],4)),m[(i+3)&3]);}
 uint32_t x[8];_mm_storeu_si128((__m128i*)x,_mm_add_epi32(s0,a));_mm_storeu_si128((__m128i*)x+1,_mm_add_epi32(s1,b));st[0]=x[3],st[1]=x[2],st[2]=x[7],st[3]=x[6],st[4]=x[1],st[5]=x[0],st[6]=x[5],st[7]=x[4];}
// transcript + ledger. isP: prover. ms = message stream
static uint32_t ST[8];static int isP,nm,np,ne,bad,rounds;static K AL ms[8192],pv[8192],pw[8192],es[1024],vp;static short pe[8192];static int ps[8192];
static int cheat_at=-1;static K cheat_d;
static int ad=-1,adm,adk;static K er0,ASET[256],apo[66];static void apol(int n){memset(apo,0,sizeof apo);apo[0]=1;for(int i=0;i<n;i++)for(int j=i+1;j>=0;j--)apo[j]=(j?apo[j-1]:0)^M(apo[j],ASET[i]);}
// grinding: g zero bits, found with a 16-bit nonce at pp; gen: the prover also skips challenges that do not generate K. The tests with shortened or fixed challenges run without it.
static u8*pp;static int xp,dry,gb64;static uint32_t pl_gr(uint32_t*,uint32_t,int,int,uint32_t*);
static void grind(int g,int gen){if(!g||xp||dry||ad>=0)return;uint32_t o[8],n=isP?-1:0;K t;if(isP){do n=pl_gr(ST,n+1,g,11,o),memcpy(&t,o,16);while(gen&&SQ(t,64)==t);if(n>>16)bad=1;memcpy(pp,&n,2);}else{memcpy(&n,pp,2);if(pl_gr(ST,n,g,11,o)!=n)bad=1;}pp+=2;memcpy(ST,o,32);}
static K coin(const K*m,int n,int g){K AL t[4];int i=0;if(n==64){Z w[16];memcpy(w,m,1024);hash(ST,w,16,10);i=64;}for(;i+4<=n;i+=4)sx_sha(ST,m+i);if(i<n||!n){for(int j=0;j<4;j++)t[j]=i+j<n?m[i+j]:0;sx_sha(ST,t);}grind(g,n==64);K r;memcpy(&r,ST,16);rounds++;if(rounds==ad)r=ASET[r&adm];if(r<2)bad=1;return r;}
// send n padded elements; returns pointer to sent values and the challenge
static int drop=-1;static K AL tg[8192];
static K*snd(const K*h,int n,K*r){K*m=ms+nm;if(isP)for(int i=0;i<n;i++){if(xp&&np+i!=drop)pv[np+i]=tg[nm+i]^h[i];m[i]=h[i]^pv[np+i];if(nm+i==cheat_at)m[i]^=cheat_d;}nm+=n;*r=coin(m,n,n==64?gb64:n/2);return m;}
static void scl(K c){es[ne++]=c;if(!isP)vp=M(vp,c);}
static inline void wt(K c,K m){pw[np]=c;pe[np++]=ne;if(!isP)vp^=M(c,m);}
static K since(int e){K c=1;for(;e<ne;e++)c=M(c,es[e]);return c;}
static K halve(K*c){if(rounds+1==ad&&isP){adk=2;apol(2);K d=M(M(er0,since(0)),INV(apo[1]));c[0]^=M(d,apo[0]);c[1]^=d;}K r,*m=snd(c,2,&r);scl(r);wt(1,m[0]);wt(M(r,r),m[1]);return r;}
static void coins(K*o,int n){Z t[16];xof(ST,t,16,9);memcpy(o,t,16*n);K z=0;coin(&z,0,0);rounds--;for(int i=0;i<n;i++)if(o[i]<2)bad=1;}
