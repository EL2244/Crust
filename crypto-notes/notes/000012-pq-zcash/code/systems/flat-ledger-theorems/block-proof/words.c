// words.c: public words of a record (words.h). Fields, plain words, slow reference
#include <immintrin.h>
#include <string.h>
#include <stdlib.h>
#include "words.h"
typedef GF_ F; typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef unsigned __int128 u128;
#define I static inline __attribute__((always_inline))
#define R(i,n) for(int i=0;i<(n);i++)
#define O ((F){1,0})
#define Z ((F){0,0})
#define CL(a,b,i) (F)_mm_clmulepi64_si128((__m128i)(a),(__m128i)(b),i)
typedef struct{F l,m,h;}W;
I void mac(W*w,F a,F b){w->l^=CL(a,b,0); w->h^=CL(a,b,17); w->m^=CL(a,b,1)^CL(a,b,16);}
I F red(W w){const F p={0x87,0}; w.m^=CL(w.h,p,1); return w.l^(F)_mm_slli_si128((__m128i)w.m,8)^CL(w.h^(F)_mm_srli_si128((__m128i)w.m,8),p,0);}
I F mul(F a,F b){W w={Z,Z,Z}; mac(&w,a,b); return red(w);} I F sq(F a){W w={CL(a,a,0),Z,CL(a,a,17)}; return red(w);} I int z0(F a){return !(a[0]|a[1]);} I int bt(F a,int i){return a[i>>6]>>(i&63)&1;}
static F sqn(F a,int n){while(n--)a=sq(a); return a;} static F inv(F a){F r=a; for(int k=1;k<64;k=2*k+1)r=mul(sq(mul(sqn(r,k),r)),a); return sq(r);}
F pw_img[128],pw_kap; u16 pw_wb[65536]; static F PH[16][256],UP[128],WF[256],DF[16]; static u8 GM[256][256]; static u16 LG[65536],EX[131072],DU[16];
I u16 b16(u16 a,u16 b){return a&&b?EX[LG[a]+LG[b]]:0;} I F phb(u16 b){return PH[0][b&255]^PH[1][b>>8];}
F pw_phib(u16 b){return phb(b);} F pw_phi(const void*k){const u8*p=k; F a=Z,b=Z; R(i,8)a^=PH[2*i][p[2*i]],b^=PH[2*i+1][p[2*i+1]]; return a^b;}
I F lin(const F*m,F y){F r=Z; R(h,2)for(u64 x=y[h];x;x&=x-1)r^=m[64*h+__builtin_ctzll(x)]; return r;}
void pw_unphi(F y,void*k){F r=lin(UP,y); memcpy(k,&r,16);}
typedef u64 Y4 __attribute__((vector_size(32)));
// o[i] = coordinates of x^i in the basis c; 0 if singular
static int minv(const F*c,F*o){Y4 q[128]; R(i,128)q[i]=(Y4){c[i][0],c[i][1],i<64?1ULL<<i:0,i<64?0:1ULL<<(i-64)}; R(b,128){int p=b,h=b>>6,s=63-(b&63); while(!(q[p][h]<<s>>63))if(++p==128)return 0; Y4 t=q[p]; q[p]=q[b]; R(i,128){u64 k=(int64_t)(q[i][h]<<s)>>63; q[i]^=t&k;} q[b]=t;} R(i,128)o[i]=(F){q[i][2],q[i][3]}; return 1;}
static F quad(F c){u128 a[128]={0},b[128]; F d=inv(sq(c)); for(int i=1;i<129;i++){F e={i<64?1ULL<<i:0,i<64||i>127?0:1ULL<<(i-64)},y=i>127?d:sq(e)^e; u128 t=(u128)y[1]<<64|y[0],u=i>127?0:(u128)1<<i; for(int k=127;k>=0&&t;k--)if(t>>k&1){if(!a[k]){if(i>127)abort(); a[k]=t;b[k]=u;break;} t^=a[k];u^=b[k];} if(i>127)return mul(c,(F){u,u>>64});} return Z;} // y^2 = c y + 1
static u16 b16s(u16 a,u16 b){u8 a0=a,a1=a>>8,b0=b,b1=b>>8,z=GM[a1][b1]; return (GM[a0][b0]^z)|(u16)(GM[a0][b1]^GM[a1][b0]^GM[0x21][z])<<8;}
static void fast_init(void);
void pw_init(void){if(pw_wb[1])return; R(a,256)R(b,256){u8 r=0,x=a,y=b; for(;y;y>>=1){if(y&1)r^=x; x=x<<1^(x&128?0x1b:0);} GM[a][b]=r;}
 for(int g=256;;g++){u16 x=1;int o=0; do EX[o]=x,LG[x]=o,x=b16s(x,g),o++; while(x!=1&&o<65535); if(o==65535&&x==1)break;} R(i,65535)EX[65535+i]=EX[i];
 u16 c=1; R(i,16){if(i){int x=2; while((b16(x,x)^x)!=c)x++; c=x;} R(j,1<<i)pw_wb[(1<<i)+j]=pw_wb[j]^c;}
 for(int x=1;x<65536;x++){int m=0; R(u,16)m|=(b16(x,1<<u)&1)<<u; if(!(m&m-1))DU[__builtin_ctz(m)]=x;}
 F w=Z,y[4]; for(u64 t=2;z0(w);t++){F a={t,0},g=O,x=O; R(i,16)g=mul(g,a),a=sqn(a,8); R(k,255){x=mul(x,g); F s=sq(x),q=sq(s); if(z0(sq(q)^q^mul(s,x)^x^O)){w=x;break;}}}
 F p[8]={O}; for(int u=1;u<8;u++)p[u]=mul(p[u-1],w); R(j,4)y[j]=quad(j?y[j-1]:p[0]^p[5]); R(b,128){F x=p[b&7]; R(j,4)if(b>>3>>j&1)x=mul(x,y[j]); pw_img[b]=x;}
 R(i,16)R(k,8)R(j,1<<k)PH[i][(1<<k)+j]=PH[i][j]^pw_img[8*i+k]; if(!minv(pw_img,UP))abort(); R(i,256)WF[i]=phb(pw_wb[i]); R(u,16)DF[u]=phb(DU[u]); pw_kap=pw_img[112]; fast_init();}
static void xall(F r,int n,F*o){o[0]=O; for(int k=1;k<n;k*=2,r^=sq(r))for(int i=0;i<k&&k+i<n;i++)o[k+i]=mul(o[i],r);}
typedef struct{F a[64],b[32],c[128],w[17];}Lg; // Lagrange values; w: N, Q^0, Q^(i,e)
static void lag(const Rec*r,Lg*g){F d[224],p[224],s[3],t=O,*o=(F*)g; int n=96+r->M3; R(i,3){s[i]=r->r[i]; for(int m=i?i>1?r->M3:32:64;m>1;m/=2)s[i]^=sq(s[i]);} R(i,n)p[i]=t,t=mul(t,d[i]=i<64?r->r[0]^WF[i]:i<96?r->r[1]^WF[i-64]:r->r[2]^WF[i-96]); t=inv(t); for(int i=n;i--;)o[i]=mul(mul(t,p[i]),s[(i>63)+(i>95)]),t=mul(t,d[i]);
 g->w[0]=g->c[r->M3-1]; g->w[1]=r->xi; R(i,15)g->w[2+i]=mul(g->w[i%5?1+i:1],r->r[i/5]);}
void pw_pub(const Rec*r,F*o){int M=r->M3,D=dlt(M); memset(o,0,16*PB_); R(i,6)memcpy(o+4*i,r->d[i],52); memcpy(o+PA_,r->a,32); memcpy(o+PN_,r->nf,r->p?128:64); o[PP_][0]=r->p; o[PY_]=r->y0; R(q,TQ)R(l,9)o[PB_+9*q+l]=(F){r->x[q]%SWD>>l&1,0};
 memcpy(o+PL_,r->la,sizeof r->la); xall(r->r[0],316,o+PX1); xall(r->r[1],156,o+PX2); R(y,23)R(z,64)o[PW_+64*y+z]=mul(r->WE[y],r->ga[z]); memcpy(o+PAL,r->AL,sizeof r->AL); memcpy(o+PRC,r->RC,sizeof r->RC); xall(r->th,1792,o+PT_); xall(r->r[2],n3(M),o+PX3);
 F l[3],*s=o+PS_(M); R(i,3){F x=r->r[i]; l[i]=O; for(int m=i?i>1?M:32:64;m>1;m/=2)l[i]=mul(l[i],x^O),x^=sq(x);} R(i,3){F x=mul(l[(i+1)%3],l[(i+2)%3]),y=mul(sq(sq(r->r[i])),r->r[i]); R(d,i?i>1?M-1:31:63)*s++=x,x=mul(x,y);}
 R(i,D)*s++=mul(r->xi,o[PT_+i]); while(s<o+npub(M))*s++=Z;}
F pw_dot(const Rec*r,const F*w){F o[9216]; pw_pub(r,o); W a={Z,Z,Z},b=a; for(int i=0,n=npub(r->M3);i<n;i+=2)mac(&a,o[i],w[i]),mac(&b,o[i+1],w[i+1]); return red(a)^red(b);}
F pw_msg(const Rec*r,const F*nu,const F*y){W s={Z,Z,Z}; R(q,TQ){F w[14],a=nu[q],b; R(i,14)w[i]=phb(pw_wb[r->x[q]>>i]); b=mul(mul(y[11]^w[11],y[12]^w[12]),y[13]^w[13])^mul(mul(w[11],w[12]),w[13]); R(i,6)a=mul(a,y[i]^w[i]); R(i,5)b=mul(b,y[6+i]^w[6+i]); mac(&s,a,b);} return red(s);}
I F aw(const Rec*r,int k,int j){if(!k&&(j<16||j>37))return j>37&&j<38+SD?pw_img[16*(j-38)]:Z; F a=Z,b=Z; R(p,SD){u16 x=r->alpha[p][k][j]; a^=PH[2*p][x&255]; b^=PH[2*p+1][x>>8];} return a^b;}
I u16 bet(int p,int x){u16 b=1; R(i,3)if(~p>>i&1)b=b16(b,1^pw_wb[x>>i]); return b;}
typedef u16 Q __attribute__((vector_size(2*QS)));
// from the definitions: basis X_b(theta), one weight at a time
void pw_big_slow(const Rec*r,F*A,u16*Rr){Lg g; lag(r,&g); F X[129],iv[128]; xall(r->th,129,X); if(!minv(X,iv))abort(); static __thread Q XT[129]; static __thread u16 c[8][16][TQ]; R(q,TQ){R(b,129){u16 t=1; R(i,8)if(b>>i&1)t=b16(t,pw_wb[r->x[q]>>3>>i]); XT[b][q]=t;} R(p,8)R(u,16)c[p][u][q]=b16(DU[u],bet(p,r->x[q]));}
 R(k,r->beta+1)R(j,64){A[64*k+j]=aw(r,k,j); u16 o[TQ]={0}; R(p,8)R(u,16){F y=Z; int e=112*(j-16)+16*(p-1)+u; if(k)y=mul(g.a[16*(p&3)+u],mul(g.b[j&31],g.c[4*(k-1)+2*(j>>5)+(p>>2)])); else if(j>15&&j<36&&p&&e&&e<2176)y=mul(g.w[e>>7],pw_img[e&127]); else if(j==36&&p==7&&!u)y=g.w[0]; else if(j==37&&!p&&!u)y=X[128]; if(z0(y))continue; y=lin(iv,y); Q s={0}; R(h,2)for(u64 x=y[h];x;x&=x-1)s^=XT[64*h+__builtin_ctzll(x)]; R(q,TQ)o[q]^=!k&&j==37?s[q]^XT[128][q]:b16(s[q],c[p][u][q]);} R(q,TQ)Rr[RS*k+64*q+j]=o[q];}}
static F cols(const Rec*r,const F*fb,const F*fq,const F*fs,void(*big)(const Rec*,F*,u16*)){F*A=malloc(16*2048+2*RS*32),s=Z; u16*Rr=(u16*)(A+2048); big(r,A,Rr); R(k,r->beta+1)R(q,TQ){W w={Z,Z,Z},v=w; R(j,64)mac(&w,fs[j],A[64*k+j]),mac(&v,fs[j],phb(Rr[RS*k+64*q+j])); s^=mul(red(w)^mul(red(v),pw_kap),mul(fb[k],fq[q]));} free(A); return s;}
F pw_cols_slow(const Rec*r,const F*fb,const F*fq,const F*fs){return cols(r,fb,fq,fs,pw_big);} F pw_cols_ref(const Rec*r,const F*fb,const F*fq,const F*fs){return cols(r,fb,fq,fs,pw_big_slow);}
u16 pw_b16(u16 a,u16 b){return b16(a,b);} u16 pw_bi(u16 a){return EX[65535-LG[a]];} F pw_mul(F a,F b){return mul(a,b);}
#include "words_fast.h"
#include "derive.h"
#include "derive.c"
