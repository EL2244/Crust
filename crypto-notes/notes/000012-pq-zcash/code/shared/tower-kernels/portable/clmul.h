// clmul.h: rounds 2 and 3 with PCLMUL, in GF(2)[x]/(x^128+x^7+x^2+x+1); t2p, p2t change basis
#ifdef _OPENMP
#define TL_ thread_local
#else
#define TL_
#endif
static const u64 PSI[2][128][2]={@PSI@}; static K TP_[2][16][256];
template<int d> AI K cvt(K a){alignas(16) u8 b[16]; _mm_store_si128((K*)b,a); K r=TP_[d][0][b[0]],s=TP_[d][1][b[1]]; UN for(int i=2;i<16;i+=2)r^=TP_[d][i][b[i]],s^=TP_[d][i+1][b[i+1]]; return r^s;}
#define t2p cvt<0>
#define p2t cvt<1>
#define CL _mm_clmulepi64_si128
#define C87 _mm_set_epi64x(0,0x87)
AI K hq(const K*a){return _mm_loadl_epi64((const K*)((const u64*)a+1))^*a;}
AI K red(K l,K m,K h){m^=CL(h,C87,1); m=_mm_shuffle_epi32(m,0x4e); return l^CL(m^h,C87,0)^_mm_blend_epi32(m,K0,3);}
AI K pm3(K a,K as,K b,K bs){K l=CL(a,b,0),h=CL(a,b,17); return red(l,CL(as,bs,0)^l^h,h);}
AI K pm(K a,K b){return red(CL(a,b,0),CL(a,b,1)^CL(a,b,16),CL(a,b,17));}
struct PC{K c,d;}; AI PC pc(K c){return{c,pm(c,_mm_set_epi64x(1,0))};}
AI K pcm(K a,const PC&t){K m=CL(a,t.c,16)^CL(a,t.d,17); return CL(a,t.c,0)^CL(a,t.d,1)^_mm_slli_si128(m,8)^CL(m,C87,1);}
NI K pdt(const K*a,const K*b,int n){K l=K0,m=K0,h=K0; for(int i=0;i<n;i+=2){l^=CL(a[i],b[i],0)^CL(a[i+1],b[i+1],0); h^=CL(a[i],b[i],17)^CL(a[i+1],b[i+1],17); m^=CL(hq(a+i),hq(b+i),0)^CL(hq(a+i+1),hq(b+i+1),0);} return red(l,m^l^h,h);}
static void kv2p(const KV*v,K*o){kv2aos(v,o); for(int i=0;i<64;i++)o[i]=t2p(o[i]);} static void p2kv(const K*a,KV*o){K t[64]; for(int i=0;i<64;i++)t[i]=p2t(a[i]); aos2kv(t,o);}
static PC TWP[256]; typedef K Ln[64]; typedef __m256i Y2;
#define YL(p) _mm256_loadu_si256((const Y2*)(p))
#define YS_(p,v) _mm256_storeu_si256((Y2*)(p),v)
static void q_init(){for(int d=0;d<2;d++)for(int p=0;p<16;p++)for(int k=0;k<8;k++)for(int i=0;i<(1<<k);i++)TP_[d][p][i+(1<<k)]=TP_[d][p][i]^*(K*)PSI[d][8*p+k]; for(int i=0;i<256;i++)TWP[i]=pc(t2p(kfromb(WB[i])));}
// theta; lane l of the result is stored rotated and moved (rho, pi)
NI void plin(const Ln*RS A,const K*rc,Ln*RS B){alignas(32) K C[5][66],D[66]; for(int x=0;x<5;x++){for(int z=0;z<64;z+=2){Y2 t=YL(A[x]+z)^YL(A[x+5]+z)^YL(A[x+10]+z)^YL(A[x+15]+z)^YL(A[x+20]+z); if(!x)t^=YL(rc+z); YS_(C[x]+2+z,t);} C[x][1]=C[x][65];}
 for(int x=0;x<5;x++){const K*a=C[(x+4)%5]+2,*b=C[(x+1)%5]+1; for(int z=0;z<64;z+=2)YS_(D+z,YL(a+z)^YL(b+z)); for(int y=0;y<5;y++){int r=RHO[x+5*y],z=0; const K*s=A[x+5*y]; K*d=B[PIx(x,y)]+r; if(!(x|y)){for(;z<64;z+=2)YS_(d+z,YL(s+z)^YL(D+z)^YL(rc+z)); continue;}
   for(;z+1<64-r;z+=2)YS_(d+z,YL(s+z)^YL(D+z)); if(r&1)d[z]=s[z]^D[z],z++,d[z-64]=s[z]^D[z],z++; for(d-=64;z<64;z+=2)YS_(d+z,YL(s+z)^YL(D+z));}}}
NI void pchi(const Ln*RS B,Ln*RS A,int n){for(int r=0;r<n;r+=5)for(int z=0;z<64;z++){K b[5],s[5]; UN for(int i=0;i<5;i++)b[i]=B[r+i][z],s[i]=hq(B[r+i]+z); UN for(int i=0;i<5;i++)A[r+i][z]=b[i]^b[(i+2)%5]^pm3(b[(i+1)%5],s[(i+1)%5],b[(i+2)%5],s[(i+2)%5]);}}
NI void pchv(const Ln*RS y,const Ln*RS c,Ln*RS X){for(int l=0;l<25;l++){const K*a=y[N1(l)],*b=c[N2(l)],*u=y[l]; for(int z=0;z<64;z+=2)UN for(int j=0;j<2;j++)X[l][z+j]=u[z+j]^b[z+j]^pm3(a[z+j],hq(a+z+j),b[z+j],hq(b+z+j));}}
// symbols are only used in dot products with gamma, so lanes are dotted first and packed as scalars
struct Sq{Ln a[25],b[25],c[26],r[3]; K x[96][64*NL+8];}; static TL_ Sq*SQ; static Ln GP,GH,WL[4][25],RCP[2][4][128][3]; static K GU[8],GS1,JP[4][8];
#define TQ_ if(!SQ)SQ=(Sq*)big(sizeof(Sq));
#define MAC(a,as,z) l^=CL(a,GP[z],0),h^=CL(a,GP[z],17),m^=CL(as,GH[z],0);
AI K sw(K a){return a^_mm_srli_si128(a,8);}
NI K gdt(const K*a){K l=K0,m=K0,h=K0; for(int z=0;z<64;z+=2){MAC(a[z],hq(a+z),z) MAC(a[z+1],hq(a+z+1),z+1)} return red(l,m^l^h,h);}
static void pgam(const C2*c){GS1=K0; for(int z=0;z<64;z++)GP[z]=t2p(c->gao[z]),GH[z]=sw(GP[z]),GS1^=GP[z];}
static void pwl(){static Ln T[25],E[5]; for(int s=0;s<4;s++){memset(E,0,sizeof E); for(int x=0;x<5;x++)for(int y=0;y<5;y++){int l=PIx(x,y); PC k=pc(pm(JP[s][l>>3],GU[l&7])); for(int z=0;z<64;z++)E[x][z]^=T[x+5*y][z]=pcm(GP[(z+RHO[x+5*y])&63],k);} for(int l=0;l<25;l++)for(int z=0;z<64;z++)WL[s][l][z]=T[l][z]^E[(l+1)%5][z]^E[(l+4)%5][(z+1)&63];}}
// <W, chi(B)>
NI K wchi(const Ln*RS B,const Ln*RS W){K l=K0,m=K0,h=K0; alignas(16) K t[4];
#define P3(a,b) {l^=CL(*(a),*(b),0);h^=CL(*(a),*(b),17);m^=CL(hq(a),hq(b),0);}
#define Q2(a,b,c,d) ({K x=CL(*(a),*(b),0)^CL(*(c),*(d),0),y=CL(*(a),*(b),17)^CL(*(c),*(d),17); red(x,CL(hq(a),hq(b),0)^CL(hq(c),hq(d),0)^x^y,y);})
 for(int r=0;r<25;r+=5)for(int z=0;z<64;z++){const K*b=B[r]+z,*w=W[r]+z; // terms w_i (b_i + b_(i+2) + b_(i+1) b_(i+2))
  K u=Q2(w,b+128,w+256,b),v=Q2(w+64,b+128,w+128,b+256),e=pm3(w[192],hq(w+192),b[256],hq(b+256)); K f=w[128]^w[0],g=w[256]^w[128];
  u^=w[64]^w[256]; v^=w[192]^w[64]; e^=w[0]^w[192]; l^=CL(u,b[64],0)^CL(v,b[192],0)^CL(e,b[0],0)^CL(f,b[128],0)^CL(g,b[256],0); h^=CL(u,b[64],17)^CL(v,b[192],17)^CL(e,b[0],17)^CL(f,b[128],17)^CL(g,b[256],17);
  t[0]=u;t[1]=v;t[2]=e; asm volatile(""::"r"(t):"memory"); m^=CL(hq(t),hq(b+64),0)^CL(hq(t+1),hq(b+192),0)^CL(hq(t+2),hq(b),0)^CL(hq(w+128)^hq(w),hq(b+128),0)^CL(hq(w+256)^hq(w+128),hq(b+256),0);} return red(l,m^l^h,h);}
// chi^-1 row by row; d: lane dots, or the lanes themselves
template<int D> NI void pbk(const Ln*RS y,Ln*RS X,K*d){alignas(64) K c[5][66]; for(int r=0;r<25;r+=5){for(int z=0;z<64;z++){K b[5],s[5]; UN for(int i=0;i<5;i++)b[i]=y[r+i][z],s[i]=hq(y[r+i]+z); UN for(int i=0;i<5;i++)c[i][z]=b[i]^b[(i+2)%5]^pm3(b[(i+1)%5],s[(i+1)%5],b[(i+2)%5],s[(i+2)%5]);}
  for(int i=0;i<5;i++){const K*a=y[r+(i+1)%5],*b=c[(i+2)%5],*u=y[r+i]; K*o=D?X[0]:X[r+i]; for(int z=0;z<64;z+=2)UN for(int j=z;j<z+2;j++)o[j]=u[j]^b[j]^pm3(a[j],hq(a+j),b[j],hq(b+j)); if(d)d[r+i]=gdt(o);}}}
NI void plinv(const Ln*RS B,Ln*RS A){alignas(32) K P[5][64],C[2][5][128]; for(int x=0;x<5;x++){for(int y=0;y<5;y++){int r=RHO[x+5*y]; const K*s=B[PIx(x,y)]; memcpy(A[x+5*y],s+r,16*(64-r)); memcpy(A[x+5*y]+64-r,s,16*r);} for(int z=0;z<64;z+=2)YS_(P[x]+z,YL(A[x]+z)^YL(A[x+5]+z)^YL(A[x+10]+z)^YL(A[x+15]+z)^YL(A[x+20]+z));}
 for(int x=0;x<5;x++)for(int z=0;z<64;z+=2)YS_(C[0][x]+64+z,YL(P[x]+z)^YL(P[(x+2)%5]+z)^YL(P[(x+3)%5]+z));
 for(int i=0;i<6;i++){auto c=C[i&1],d=C[~i&1]; int k=1<<i; for(int x=0;x<5;x++)memcpy(c[x]+64-k,c[x]+128-k,16*k); for(int x=0;x<5;x++){const K*a=c[x]+64,*b=c[(x+80-k)%5]+64,*e=c[(x+k)%5]+64-k; for(int z=0;z<64;z+=2)YS_(d[x]+64+z,YL(a+z)^YL(b+z)^YL(e+z));}}
 for(int x=0;x<5;x++)for(int z=0;z<64;z+=2)YS_(P[x]+z,YL(P[x]+z)^YL(C[0][x]+64+z)); memcpy(SQ->c,P,sizeof P);}
AI K pks(const K*d,int lo,int hi,int o=0){K l=K0,m=K0,h=K0; for(int i=lo;i<hi;i++){K g=GU[(i-o)&7]; l^=CL(d[i],g,0);h^=CL(d[i],g,17);m^=CL(d[i],g,1)^CL(d[i],g,16);} return red(l,m,h);}
AI void pk4s(const K*d,K*y){UN for(int g=0;g<3;g++)y[g]=pks(d,8*g,8*g+8); y[3]=d[24];}
static const Ln ZL_={};
// y[symbol] = <gamma, symbol>; s >= 0: y[0] is the whole LF group of phase s
static void symP(const Ln*x,const Ln*rc,int m,int s,K*y){Ln*A=SQ->a,*B=SQ->b; K d[25]; if(m&15){if(m&mIN)pbk<0>(x,A,m&mX?d:0); else pbk<1>(x,A,d); if(m&mX)pk4s(d,y+yX);
  if(m&mIN){plinv(A,B); K e[5]; for(int i=0;i<5;i++)e[i]=gdt(SQ->c[i]); for(int l=0;l<25;l++)d[l]=gdt(B[l])^e[l%5]; pk4s(d,y+yIa); if(m&12){K a=x[25][63],b=x[25][62]; y[yMX]=pm(a,y[yIa]^y[yIb]); y[yM2]=pm(b,y[yIa]^pks(d,4,12,4)); y[yQ]=pm(pm(a,b),GS1);}}}
 if(m&112){plin(x,rc[0],B); pchi(B,A,25); plin(A,rc[1],B); int w=s>=0&&m&mLF&&!(m&mO),n=m&mO||m&mLF&&!w?25:m&mO8?10:0; if(w)y[0]=wchi(B,WL[s])^pdt(WL[s][0],rc[2],64); pchi(B,A,n);
  if(n){for(int z=0;z<64;z++)A[0][z]^=rc[2][z]; if(m&(mO|mO8)){static const int o[8]={0,2,4,8,16,17,24,25}; int k=m&mO?7:m&256?1:3; for(int l=0;l<o[k];l++)d[l]=gdt(A[l]); for(int g=0;g<k;g++)y[yOa+g]=pks(d,o[g],o[g+1]);} if(m&mLF&&!w){if(s>=0)y[0]=pdt(A[0],WL[s][0],1600); else{plin(A,ZL_,B); for(int l=0;l<25;l++)d[l]=gdt(B[l]); pk4s(d,y);}}}}
 if(m&mAN){for(int u=0;u<8;u++){for(int z=0;z<64;z++)A[0][z]=pm3(x[u][z],hq(x[u]+z),x[8+u][z],hq(x[8+u]+z)); d[u]=gdt(A[0]);} y[yAN]=pks(d,0,8);}}
AI void bf4(K*x,long s,K*o,long t,const PC&a,const PC&b,const PC&c,int n){for(int i=0;i<n;i++){K p=x[i]^pcm(x[2*s+i],a),q=x[s+i]^pcm(x[3*s+i],a),u=p^x[2*s+i],v=q^x[3*s+i]; p^=pcm(q,b); u^=pcm(v,c); o[i]=p;o[t+i]=p^q;o[2*t+i]=u;o[3*t+i]=u^v;}}
NI void pext(const K*RS w,K*RS o,int e0,int e1){constexpr int N=64*NL,C=16; alignas(64) K c[32][C],t[32][C],u[2][16][C]; for(int e=e0;e<e1;e+=C){for(int i=0;i<32;i+=2){const K*x=w+N*i+e; PC v=TWP[i]; for(int j=0;j<C;j++){K b=x[j]^x[N+j]; c[i+1][j]=b; c[i][j]=i?x[j]^pcm(b,v):x[j];} UN for(int j=0;j<C;j+=4)PFT(x+C+j),PFT(x+N+C+j);}
  for(int k=1;k<5;k++)for(int s=0;s<32;s+=2<<k){K*x=c[s],*y=c[s+(1<<k)]; PC v=TWP[s>>k]; if(s)for(int j=0;j<(C<<k);j+=2)UN for(int i=j;i<j+2;i++){K b=y[i]^x[i]; y[i]=b; x[i]^=pcm(b,v);} else for(int j=0;j<(C<<k);j+=2)YS_(y+j,YL(y+j)^YL(x+j));}
  for(int h=0;h<2;h++){PC v=TWP[2+2*h]; for(int j=0;j<16*C;j+=2)u[h][0][j]=pcm(c[16][j],v),u[h][0][j+1]=pcm(c[16][j+1],v);}
  for(int cs=1;cs<4;cs++){for(int j=0;j<16*C;j+=2){Y2 a=YL(c[0]+j); if(cs&1)a^=YL(u[0][0]+j); if(cs&2)a^=YL(u[1][0]+j); YS_(t[0]+j,a); YS_(t[16]+j,a^YL(c[16]+j));}
   for(int s=0;s<32;s+=16){int x=32*cs+s; bf4(t[s],4*C,t[s],4*C,TWP[x>>3],TWP[x>>2],TWP[(x>>2)+2],4*C);} for(int s=0;s<32;s+=4){int x=32*cs+s; bf4(t[s],C,o+(N+8)*(x-32)+e,N+8,TWP[x>>1],TWP[x],TWP[x+2],C);}}}}
NI void fold1(const KV*La){static K T[8][256]; Ln a; kv2p(La,a); for(int j=0;j<8;j++)for(int k=0;k<8;k++)for(int i=0;i<(1<<k);i++)T[j][i+(1<<k)]=T[j][i]^a[8*j+k];
 PF for(int n=0;n<NC;n++){for(long i=n*32L*NL;i<(n+1)*32L*NL;i++){const u64*s=(u64*)(PL+8*i); K*d=(K*)(W1+i); for(int z=0;z<8;z++){u64 x[8]; UN for(int j=0;j<8;j++)x[j]=s[8*j+z]; UN for(int b=0;b<8;b++){K r=T[0][x[0]>>8*b&255]; UN for(int j=1;j<8;j++)r^=T[j][x[j]>>8*b&255]; _mm_stream_si128(d+8*z+b,r);}}} _mm_sfence();}}
static void pfold2(const K*Lb){K a[32],b[32]; for(int i=0;i<32;i++)a[i]=t2p(Lb[i]),b[i]=sw(a[i]); PF for(int n=0;n<NC;n++)for(int q=0;q<NL;q++){Ln o; const K*w=(K*)(W1+(long)n*32*NL+q); for(int z=0;z<64;z++){K l=K0,m=K0,h=K0; for(int i=0;i<32;i++){const K*x=w+64*NL*i+z; l^=CL(*x,a[i],0);h^=CL(*x,a[i],17);m^=CL(hq(x),b[i],0);} o[z]=red(l,m^l^h,h);} p2kv(o,W2[n]+q);}}
static void clmul_init(){q_init(); for(int u=0;u<8;u++)GU[u]=t2p(kap(0,u)); for(int s=0;s<4;s++){for(int y=0;y<8;y++)JP[s][y]=t2p(jk(s,y)); for(int p=0;p<128;p++)for(int j=0;j<3;j++)for(int z=0;z<64;z++)RCP[0][s][p][j][z]=TP_[0][0][((u8*)&RC2[s][p][j])[z]],RCP[1][s][0][j][z]=TP_[0][0][RC[12+3*s+j]>>z&1];}}
static K point(const C2*c,const KQ*x,const KV*k,const K*w,long ws){TQ_ Ln*a=(Ln*)SQ->x[0]; for(int l=0;l<NL;l++)kv2p((KV*)(x+l),a[l]); for(int j=0;j<3;j++)kv2p(k+j,SQ->r[j]); K y[NSY],r=K0; symP(a,SQ->r,255,-1,y); for(int i=0;i<NSY;i++)r^=pm(y[i],t2p(w[i*ws])); return p2t(r);}
