// scalar verifier of the column commitment; shares primitives, field tables, parameter text and a test hook with the prover
#include "../../../shared/simd/primitives.h"
#include "field.h"
#include "params.h"
extern int v_kept;void v_enc(const u8*,int,u64,int,u8*),v_long(const u8*,int,int,u8*),fsv_q(u8*,const void*,int,void*,int),fsv_kept(u8*,const void*,int,void*,int),fsv_long(u8*,const void*,int,int,void*,int);
extern int lc_toy;const char*lcv_dump;static u128 rho[80],col[128][64];static u8 sb[256],dig[2][9][96][8][32],kn[2][9][96][8];static uint16_t M[128][256];static int P[128];
void lcv_init(int n){par(n);fields2();for(int i=0;i<256;i++){u8 x=gi(i);sb[i]=0x63;for(int j=0;j<5;j++)sb[i]^=x<<j|x>>(8-j);}}
static u128 mu_(u128 a,u128 b){__m128i x,y,p=_mm_set_epi64x(0,0x87);memcpy(&x,&a,16);memcpy(&y,&b,16);__m128i l=_mm_clmulepi64_si128(x,y,0),m=_mm_clmulepi64_si128(x,y,1)^_mm_clmulepi64_si128(x,y,16),h=_mm_clmulepi64_si128(x,y,17);m^=_mm_clmulepi64_si128(h,p,1);h^=_mm_srli_si128(m,8);l^=_mm_slli_si128(m,8)^_mm_clmulepi64_si128(h,p,0);memcpy(&a,&l,16);return a;}
static void aes(const u8*k,const u8*salt,int id,u128*o,int n){u8 w[240],rc=1;memcpy(w,k,32);for(int i=32;i<240;i+=4){u8*p=w+i-4;for(int j=0;j<4;j++)w[i+j]=w[i+j-32]^(i%32==0?sb[p[(j+1)%4]]^(j?0:rc):i%32==16?sb[p[j]]:p[j]);if(i%32==0)rc*=2;}
 for(int c=0;c<n;c++){uint32_t b[4]={c,id};memcpy(b+2,salt+8,8);__m128i x=_mm_loadu_si128(b)^_mm_loadu_si128(w);for(int r=1;r<14;r++)x=_mm_aesenc_si128(x,_mm_loadu_si128(w+16*r));x=_mm_aesenclast_si128(x,_mm_loadu_si128(w+224));memcpy(o+c,&x,16);}}
static u128 ld(const u8*p,int n){u128 a=0;memcpy(&a,p,n/2);memcpy((u8*)&a+8,p+n/2,n/2);return a;}static u128 cut(u128 a){u64 m=(1ULL<<4*hb)-1;return a&((u128)m<<64|m);}
int lcv_commit(const u8*b,u8*st,const void*pre,int l,void*c,int n){u8 t[1200];if(l>1000)return 1;memcpy(t,pre,l);parw(t+l);memcpy(t+l+32,b+32,32);
#ifdef ZKT // rank tests only: coins are fixed
 memset(t+l+32,0,64);
#endif
 v_kept+=32;fsv_q(st,t,l+64,rho,R+hs-1);fsv_kept(st,b+64,32,c,n);return 0;}
static void reb(u128*o,const u128*e,int t){u128 r[128];for(int i=0;i<t;i++){r[i]=e[i];for(int j=t;j<D;j++)r[i]^=mu_(emb(Xj(j,P[i])),o[j]);}for(int j=0;j<t;j++){o[j]=0;for(int i=0;i<t;i++)o[j]^=mu_(emb(M[j][t+i]),r[i]);}}
int lcv_open(const u8*b,u8*st,const void*W,const void*cd,const void*cl){u128 r,v,pw[128],o[192],e[128],s=0;int t=ts+th,k=D-t;
 const u8*m=b+oH;u128 p1[7]={1};v=ld(cl,16);fsv_long(st,m,6,27,&r,1);if(lc_toy==1)r=(r&31)+1;for(int i=1;i<7;i++)p1[i]=mu_(p1[i-1],r);v=mu_(v,p1[3]);for(int i=0;i<6;i++)v^=mu_(p1[i+i/3],ld(m+16*i,16));m+=96;
 fsv_long(st,m,nH-6,28,&r,1);if(lc_toy==2)r=(r&31)+1;o[0]=1;for(int i=1;i<2*R2;i++)o[i]=mu_(o[i-1],r);for(int i=0;i<2*R2-1;i++)s^=mu_(o[i],i==R2-1?v:ld(m+16*(i-(i>R2-1)),16));for(int i=0;i<R;i++)pw[i]=mu_(p1[i/R2],o[i%R2]);
 for(int i=0,n=0;i<R-3;i++)for(int c=0;c<kd;c++){v=c==i?ld(cd,16):n<NC?ld((u8*)W+16*n,16):0;n+=c!=i;s^=mu_(mu_(v,pw[R-3-i]),ld(b+oY+16*(E_+c),16));}if(s)return 1;
 u8 q[68],h[32];uint16_t x[240];memcpy(q,st,32);memcpy(q+32,b+96,36);
#ifdef ZKT
 memset(q+32,0,32);
#endif
 v_kept+=36;fsv_q(st,q,68,x,30);if((st[0]|st[1]<<8)&((1<<gb)-1))return 9;int n=0;for(int p=0;p<240&&n<t;p++){int i=n<ts?x[p]%64:64+x[p]%(nh>512?1024:512),f=i<64+nh;for(int j=0;j<n;j++)f&=P[j]!=i;if(f)P[n++]=i;}if(n<t)return 8;
 memset(kn,0,sizeof kn);u64 sa;memcpy(&sa,b,8);for(int i=0;i<t;i++){u128*c=col[i];int p=P[i];if(i<ts){aes(b+oS+32*i,b,p,c+sl,NW/2);memcpy(c,c+NW/2,16*sl);if(hb)c[NW/2-1]=cut(c[NW/2-1]);}else{const u8*z=b+oC+cB*(i-ts);memcpy(c,z,cB-hb);if(hb)c[NW/2-1]=ld(z+cB-hb,hb);}
  v_enc(c,8*NW,sa<<16|p,64,h);int g=p<64?p/8:p<576?p%64:p/8-8,l=p<64||p>575?p%8:p/64-1;memcpy(dig[p<64][0][g][l],h,32);kn[p<64][0][g][l]=1;}
 const u8*z=b+oN;static u8 top[4096];n=32;memcpy(top,b,32);for(int k=0;k<2;k++){int w=k?8:ng;for(int l=0;l<nl[k];l++){int a=ar[k][l];for(int g=0;g<w;g++)for(int i=0;i<8;i++)kn[k][l+1][g/a][i]|=kn[k][l][g][i];
   for(int g=0;g<w;g++)for(int i=0;i<8;i++)if(kn[k][l+1][g/a][i]&&!kn[k][l][g][i]){if(z>=b+tot)return 7;memcpy(dig[k][l][g][i],z,32);z+=32;}w/=a;
   for(int g=0;g<w;g++)for(int i=0;i<8;i++)if(kn[k][l+1][g][i]){u8 m[320];for(int j=0;j<a;j++)memcpy(m+32*j,dig[k][l][g*a+j][i],32);v_enc(m,32*a,0,65,dig[k][l+1][g][i]);}}
  for(int i=0;i<8*w;i++,n+=32)if(kn[k][nl[k]][i/8][i%8])memcpy(top+n,dig[k][nl[k]][i/8][i%8],32);else{if(z>=b+tot)return 7;memcpy(top+n,z,32);z+=32;}}
 for(;z<b+tot;z++)if(*z)return 6;v_enc(top,n,0,66,h);if(memcmp(h,b+32,32))return 2;
 for(int i=0;i<t;i++)for(int j=0;j<t;j++)M[i][j]=Xj(j,P[i]),M[i][t+j]=i==j;
 for(int c=0;c<t;c++){int p=c;while(!M[p][c])p++;for(int j=0;j<2*t;j++){uint16_t u=M[p][j];M[p][j]=M[c][j];M[c][j]=u;}uint16_t u=EX[65535-LG[M[c][c]]];for(int j=0;j<2*t;j++)M[c][j]=f16(M[c][j],u);for(int i=0;i<t;i++)if(i!=c&&(u=M[i][c]))for(int j=0;j<2*t;j++)M[i][j]^=f16(M[c][j],u);}
 for(int i=0;i<t;i++)for(int j=sl;j<NW/2;j++)col[i][j-sl]=app(FW,col[i][j]);static u8 U[32768];if(lcv_dump){FILE*f=fopen(lcv_dump,"ab");if(!f)perror(lcv_dump),exit(1);for(int i=0;i<t;i++){fwrite(P+i,4,1,f);fwrite(col[i],16,32,f);}fclose(f);}
 for(int u=0;u<hs;u++){int w=u<hf?16:hb;for(int i=0;i<t;i++){e[i]=col[i][R+u];for(int j=0;j<R;j++)e[i]^=mu_(rho[u+j],col[i][j]);if(w<16)e[i]=app(FW,cut(app(BW,e[i])));}
  for(int j=0;j<k;j++)o[t+j]=app(FW,ld(b+oU+16*k*u+w*j,w));reb(o,e,t);for(int j=0;j<D;j++){v=app(BW,o[j]);memcpy(U+16*D*u+w*j,&v,w/2);memcpy(U+16*D*u+w*j+w/2,(u8*)&v+8,w/2);}}
 v_long(U,D*hB/16,30,h);if(memcmp(h,b+64,32))return 3;
 for(int i=0;i<t;i++){e[i]=0;for(int j=0;j<R;j++)e[i]^=mu_(pw[j],col[i][j]);}memcpy(o+t,b+oY,16*k);reb(o,e,t);v_long(o,D,29,h);return memcmp(h,b+96,32)?4:0;}
// test helper: interpolates all rows from D distinct opened columns
int lcv_solve(const char*fn,u128*out){FILE*f=fopen(fn,"rb");if(!f)return 0;static int p[192];static u128 v[193][32];static uint16_t A[192][192];int n=0,q;while(n<D&&fread(&q,4,1,f)==1&&fread(v[n],16,32,f)==32){int d=0;for(int j=0;j<n;j++)d|=p[j]==q;if(!d)p[n++]=q;}if(n<D)return n;
 for(int i=0;i<D;i++)for(int j=0;j<D;j++)A[i][j]=Xj(j,p[i]);for(int c=0;c<D;c++){int k=c;while(!A[k][c])k++;for(int j=0;j<D;j++){uint16_t u=A[k][j];A[k][j]=A[c][j];A[c][j]=u;}memcpy(v[192],v[k],512);memcpy(v[k],v[c],512);memcpy(v[c],v[192],512);uint16_t u=EX[65535-LG[A[c][c]]];for(int j=0;j<D;j++)A[c][j]=f16(A[c][j],u);for(int j=0;j<32;j++)v[c][j]=mu_(v[c][j],emb(u));
  for(int i=0;i<D;i++)if(i!=c&&(u=A[i][c])){for(int j=0;j<D;j++)A[i][j]^=f16(A[c][j],u);u128 e=emb(u);for(int j=0;j<32;j++)v[i][j]^=mu_(v[c][j],e);}}
 for(int i=0,m=0;i<R-3;i++)for(int c=0;c<kd;c++)if(c!=i)out[m++]=v[mu+c][i+2];return n;}
