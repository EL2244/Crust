// layer kernel: helpers, trace, head (include primitives.h first)
#define LZ _mm512_setzero_si512()
#define UN _Pragma("unroll")
#define TL(a,b,c,i) _mm512_ternarylogic_epi64(a,b,c,i)
#define UL _mm512_unpacklo_epi64
#define UH _mm512_unpackhi_epi64
#define S4 _mm512_shuffle_i64x2
#define LU(p) _mm512_loadu_si512(p)
#define SU(p,a) _mm512_storeu_si512(p,a)
typedef __m128i LX;
#define XC(a,b,i) _mm_clmulepi64_si128(a,b,i)
INL u128 ly_rd(LX l,LX m,LX h){LX p=_mm_set1_epi64x(0x87);m^=XC(h,p,1)^_mm_bslli_si128(h,8);l^=XC(m,p,1)^_mm_bslli_si128(m,8);return (u128)l;}
INL u128 ly_mu(u128 a,u128 b){LX x=(LX)a,y=(LX)b;return ly_rd(XC(x,y,0),XC(x,y,1)^XC(x,y,16),XC(x,y,17));}
INL u128 ly_sq(u128 a){LX x=(LX)a;return ly_rd(XC(x,x,0),_mm_setzero_si128(),XC(x,x,17));}
INL Z ly_x64v(Z a){return X(CL(a,B64(0x87),1),_mm512_bslli_epi128(a,8));}
INL Z ly_bk(u128 a){return _mm512_broadcast_i32x4((LX)a);}
INL u128 ly_hx(Z a){__m256i h=_mm512_castsi512_si256(a)^_mm512_extracti64x4_epi64(a,1);return (u128)(_mm256_castsi256_si128(h)^_mm256_extracti128_si256(h,1));}
static const int ly_RO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define LPI(w) ((w)/5+5*((2*((w)%5)+3*((w)/5))%5))
static int ly_R,ly_G,ly_lg,ly_J,ly_k,ly_kl,ly_np;static Z*ly_B,*ly_KS,ly_T[1340],ly_PM,ly_PA[2],ly_NH[32],ly_FR[3][32];static u128 ly_w,ly_sx;static short ly_ix[640],ly_c0[320];static int ly_nc;static u64 ly_tm[10],ly_t0;
#define LYL(i) {u64 t_=__rdtsc();ly_tm[i]+=t_-ly_t0;ly_t0=t_;}
INL void ly_tr4(Z*a){Z p=S4(a[0],a[1],0x44),q=S4(a[0],a[1],0xee),r=S4(a[2],a[3],0x44),s=S4(a[2],a[3],0xee);a[0]=S4(p,r,0x88);a[1]=S4(p,r,0xdd);a[2]=S4(q,s,0x88);a[3]=S4(q,s,0xdd);}
INL void ly_trq(const Z*x,Z*m){Z t[8];UN for(int g=0;g<4;g++){t[g]=UL(x[2*g],x[2*g+1]);t[4+g]=UH(x[2*g],x[2*g+1]);}ly_tr4(t);ly_tr4(t+4);UN for(int a=0;a<4;a++)m[2*a]=t[a],m[2*a+1]=t[4+a];}
// matrices from columns L[8nB]
static void ly_mkc(Z*N,const u128*L,int nB){for(int b=0;b<nB;b++)for(int o=0;o<2;o++)N[2*b+o]=AF(B64(0x0102040810204080ULL),_mm512_permutex2var_epi8(LU(L+8*b),ly_PA[o],LU(L+8*b+4)));}
// matrices from 128 rows
static void ly_mkr(Z*N,const u128*L){for(int h=0;h<2;h++)for(int o=0;o<2;o++){Z x[8],m[8];UN for(int q=0;q<8;q++)x[q]=_mm512_permutex2var_epi8(LU(L+64*h+8*q),ly_PA[o],LU(L+64*h+8*q+4));ly_trq(x,m);UN for(int q=0;q<8;q++)N[2*(8*o+q)+h]=m[q];}}
// x: byte-transposed words in memory
INL void ly_ap(const Z*x,const Z*N,const int nw,Z*o){const u64*p=(const u64*)x;Z l=LZ,h=LZ;UN for(int b=0;b<8*nw;b+=2){Z u=B64(p[b]),v=B64(p[b+1]);l=X3(l,AF(u,N[2*b]),AF(v,N[2*b+2]));h=X3(h,AF(u,N[2*b+1]),AF(v,N[2*b+3]));}o[0]=l;o[1]=h;}
#define PMT(a) _mm512_permutexvar_epi8(ly_PM,a)
INL u128 ly_fr(u128 a,const Z*N){Z l=LZ,h=LZ,x=ly_bk(a);UN for(int b=0;b<16;b+=2){Z u=_mm512_shuffle_epi8(x,_mm512_set1_epi8(b)),v=_mm512_shuffle_epi8(x,_mm512_set1_epi8(b+1));l=X3(l,AF(u,N[2*b]),AF(v,N[2*b+2]));h=X3(h,AF(u,N[2*b+1]),AF(v,N[2*b+3]));}return (u128)_mm_unpacklo_epi64(_mm512_cvtepi64_epi8(l),_mm512_cvtepi64_epi8(h));}
static u128 ly_inv(u128 a){u128 b=a;for(int k=1;k<8;k=2*k+1){u128 c=b;for(int i=0;i<k;i++)c=ly_sq(c);b=ly_mu(ly_sq(ly_mu(c,b)),a);}for(int i=0;i<3;i++)b=ly_mu(ly_sq(ly_mu(ly_fr(b,ly_FR[i]),b)),a);return ly_sq(b);}
INL u128 ly_sqrt(u128 a){const u64 E=0x5555555555555555ULL;u64 l=a,h=a>>64;return (_pext_u64(l,E)|_pext_u64(h,E)<<32)^ly_mu(_pext_u64(l,~E)|_pext_u64(h,~E)<<32,ly_sx);}
static void ly_eq(u128*e,const u128*t,int n){e[0]=1;for(int i=0;i<n;i++)for(int j=0;j<1<<i;j++){u128 x=ly_mu(e[j],t[i]);e[j+(1<<i)]=x;e[j]^=x;}}
// o=l+d*r, 8 elements split lo/hi
INL void ly_fm(Z l0,Z l1,Z d0,Z d1,Z*o,Z r0,Z r1){Z x=X(d0,UL(r1,r1)),y=X(d1,UL(r0,r0)),u=X(d0,UH(r1,r1)),v=X(d1,UH(r0,r0)),f=CL(d0,d1,0),g=CL(d0,d1,17),k0=CL(r0,r1,0),k1=CL(r0,r1,17);
 Z a=X3(CL(x,y,0),f,k0),b=X3(CL(x,y,17),g,k0),c=X3(CL(u,v,0),f,k1),e=X3(CL(u,v,17),g,k1),t=UH(c,e);
 o[0]=X(X3(l0,UL(a,b),t),X3(_mm512_add_epi64(t,t),_mm512_slli_epi64(t,2),_mm512_slli_epi64(t,7)));o[1]=X3(X3(l1,UH(a,b),UL(c,e)),_mm512_srli_epi64(t,62),_mm512_srli_epi64(t,57));}
#define LYB(d,g,y) (ly_B+(((long)(g)*5+(y))*ly_k)*5)
static Z ly_rc[24];static int ly_cur;
typedef u64 LV __attribute__((vector_size(64)));
INL Z ly_rol(Z a,const int r){return r&63?(Z)((LV)a<<(r&63)|(LV)a>>(64-(r&63))):a;}
static __attribute__((noinline)) void ly_back(Z*a,Z rc){const int k=ly_k;for(int i=0;i<k;i++,a+=5){if(i==ly_kl)break;if(ly_G>1){UN for(int w=0;w<25;w++)__builtin_prefetch(a+10+w/5*5*k+w%5,1);}Z s[25],c[5],p[5],q[5];UN for(int w=0;w<25;w++)s[w]=ly_rol(a[LPI(w)/5*5*k+LPI(w)%5],64-ly_RO[w]);
 UN for(int x=0;x<5;x++)p[x]=c[x]=X3(X3(s[x],s[x+5],s[x+10]),s[x+15],s[x+20]);UN for(int j=0;j<8;j++)if(j!=6){const int m=(1<<j)%5;UN for(int x=0;x<5;x++)q[x]=X3(p[x],p[(x+5-m)%5],ly_rol(p[(x+m)%5],1<<j));UN for(int x=0;x<5;x++)p[x]=q[x];}
 s[0]=X(s[0],rc);UN for(int y=0;y<25;y+=5){Z b[5],e[5];UN for(int x=0;x<5;x++)e[x]=b[x]=X3(s[y+x],c[x],p[x]);UN for(int j=0;j<6;j++){const int x=3*j%5;e[x]=TL(b[x],e[(x+1)%5],e[(x+2)%5],0xD2);}UN for(int x=0;x<5;x++)a[y*k+x]=e[x];}}}
INL void ly_rn(const Z*s,Z*o,Z rc,Z*a,int k,const int st){Z c[5],r[5];UN for(int x=0;x<5;x++)c[x]=X3(X3(s[x],s[x+5],s[x+10]),s[x+15],s[x+20]),r[x]=ly_rol(c[x],1);
 UN for(int y=0;y<5;y++){Z b[5];UN for(int x=0;x<5;x++){const int w=(x+3*y)%5+5*x;b[x]=ly_rol(X3(s[w],c[(w+4)%5],r[(w+1)%5]),ly_RO[w]);if(st)a[y*5*k+x]=b[x];}UN for(int x=0;x<5;x++)o[5*y+x]=TL(b[x],b[(x+1)%5],b[(x+2)%5],0xD2);}o[0]=X(o[0],rc);}
static void ly_trace(const u64*in,long st,const u64(*rc)[8],u64*out){const int k=ly_k;memcpy(ly_rc,rc,64*ly_J);ly_cur=ly_J-1;if(ly_kl<k)for(int j=0;j<8*ly_G;j++)memset(out+((long)j*k+ly_kl)*25,0,200*(k-ly_kl));for(int g=0;g<ly_G;g++)for(int i=0;i<ly_kl;i++){Z s[25],x[8];const u64*p=in+((long)g*8*k+i)*st;u64*q=out+((long)g*8*k+i)*25,AL e[8];for(int j=0;j<8;j++)UN for(int h=0;h<4;h++)__builtin_prefetch(p+(j*k+1)*st+8*h),__builtin_prefetch(q+j*k*25+8*h,1);
 UN for(int h=0;h<3;h++){UN for(int j=0;j<8;j++)x[j]=LU(p+j*k*st+8*h);ly_trq(x,s+8*h);}for(int j=0;j<8;j++)e[j]=p[j*k*st+24];s[24]=*(Z*)e;
 {Z f[25],*a=LYB(0,g,0)+5*i;int d=0;if(~ly_J&1){ly_rn(s,f,ly_rc[d++],0,k,0);UN for(int w=0;w<25;w++)s[w]=f[w];}for(;d<ly_J-1;d+=2){ly_rn(s,f,ly_rc[d],0,k,0);ly_rn(f,s,ly_rc[d+1],0,k,0);}ly_rn(s,f,ly_rc[d],a,k,1);UN for(int w=0;w<25;w++)s[w]=f[w];}
 UN for(int h=0;h<3;h++){ly_trq(s+8*h,x);UN for(int j=0;j<8;j++)SU(q+j*k*25+8*h,x[j]);}*(Z*)e=s[24];for(int j=0;j<8;j++)q[j*k*25+24]=e[j];}}
#define C1(a) ({Z a_=(a);CL(a_,a_,1);})
#define LWN(l,h,e,d0,d1,x) l=X3(l,C1(X(d0,W[2*x])),C1(X(d1,W[2*x+2])));h=X3(h,C1(X(d0,W[2*x+1])),C1(X(d1,W[2*x+3])));e=X3(e,C1(d0),C1(d1));asm volatile("":"+v"(l),"+v"(h),"+v"(e));
#define LAC(t,D) {asm volatile("":"+r"(W));{Z x=*pp,*o=(Z*)pp+po;o[0]=X(x,pp[2*pd]);o[100]=X(x,pp[pd]);}Z d=D(4),e=C1(d),p=C1(X(d,W[8])),q=C1(X(d,W[9])),d0=D(0),d1=D(1);LWN(p,q,e,d0,d1,0)d0=D(2);d1=D(3);LWN(p,q,e,d0,d1,2)(t)[0]=X3(p,e,(t)[0]);(t)[1]=X3(q,e,(t)[1]);}
#define DR(x) (f?TL(a[x],a[(x+1)%5],a[(x+2)%5],0xD2):a[(x+1)%5]&a[(x+2)%5])
#define D0(x) TL(u[x]=b[(x+1)%5]&b[(x+2)%5],a[(x+1)%5],a[(x+2)%5],0x78)
#define D1(x) TL(TL(u[x],a[(x+1)%5],b[(x+2)%5],0x78),b[(x+1)%5],a[(x+2)%5],0x78)
INL void ly_pr(const Z*a,const Z*W,Z*t,const int f,const Z*pp,long pd,long po){LAC(t,DR)}
INL void ly_pc(const Z*a,const Z*b,const Z*W,Z*t,const Z*pp,long pd,long po){Z u[5];LAC(t,D0)pp++;LAC(t+2,D1)}
static const Z*ly_pp;static long ly_pd,ly_po;
#define LW(n) const Z*W=Wp,*pp=ly_pp;long pd=ly_pd,po=ly_po;ly_pp+=n;
#define L5 UN for(int x=0;x<5;x++)
INL void ly_lr(const Z*s,const Z*Wp,Z*t,const int f){LW(15) for(int c=0;c<3;c++,s+=15,t+=10,pp+=5){Z a[5],b[5];UN for(int p=0;p<3;p++){L5 a[x]=s[5*p+x];ly_pr(a,W,t+2*p,f,pp+p,pd,po);}L5 a[x]=X(s[x],s[10+x]),b[x]=X(s[x],s[5+x]);ly_pc(a,b,W,t+6,pp+3,pd,po);}}
static __attribute__((noinline)) void ly_lr0(const Z*s,const Z*W,Z*t){ly_lr(s,W,t,0);}static __attribute__((noinline)) void ly_lr1(const Z*s,const Z*W,Z*t){ly_lr(s,W,t,1);}
#define LEX(p) if(f){const Z*y=s0+p,*z=u0+p;Z d0=X(y[0],y[15]),d1=X(z[0],z[15]),v=X3(y[0],y[30],d1),w=X3(z[15],z[30],d0);e[p]=v;e[30+p]=w;e[15+p]=X(v,d0);e[45+p]=X(w,d1);}
INL void ly_li(const Z*s,const Z*u,const Z*Wp,Z*t,int n,const int f,Z*e){LW(10*n) const Z*s0=s,*u0=u;for(;n--;s+=15,u+=15,t+=20,pp+=10,s0+=5,u0+=5,e+=5){Z a[5],b[5];UN for(int p=0;p<3;p++){LEX(p)L5 a[x]=s[5*p+x],b[x]=u[5*p+x];ly_pc(a,b,W,t+4*p,pp+2*p,pd,po);}
  LEX(3)L5 a[x]=X3(X(a[x],s[x]),u[x],u[5+x]),b[x]=X3(X(b[x],u[5+x]),s[x],s[5+x]);ly_pc(a,b,W,t+12,pp+6,pd,po);LEX(4)L5 a[x]=X3(a[x],s[x],s[5+x]),b[x]=X3(b[x],u[x],u[5+x]);ly_pc(a,b,W,t+16,pp+8,pd,po);}}
static __attribute__((noinline)) void ly_lc(const Z*s,const Z*u,const Z*W,Z*t,int n){ly_li(s,u,W,t,n,0,0);}
static Z ly_E[60],ly_F[3][200];static const int ly_n3[4]={5,15,45,135};
static __attribute__((noinline)) void ly_gc(const Z*s,const Z*u,const Z*W,Z*t){ly_li(s,u,W,t,3,1,ly_E);ly_lc(ly_E,ly_E+30,W,t+60,2);}
static int ly_red(int p,int n,const Z*wc,Z*xb){ for(;p+8<=n;p+=8){Z*T=ly_T+2*p,s[4],o[2];UN for(int i=0;i<4;i++){Z*q=T+(i&1)*8+i/2;Z x=X(_mm512_inserti64x4(q[0],((__m256i*)q)[4],1),_mm512_inserti64x4(q[2],((__m256i*)q)[1],0)),y=X(_mm512_inserti64x4(q[4],((__m256i*)q)[12],1),_mm512_inserti64x4(q[6],((__m256i*)q)[9],0));s[i]=X3(S4(x,y,0x88),S4(x,y,0xdd),wc[i/2]);q[0]=q[2]=q[4]=q[6]=LZ;}
  Z*x=xb+p/8*3;x[0]=PMT(UL(s[0],s[1]));x[1]=PMT(X(UH(s[0],s[1]),UL(s[2],s[3])));x[2]=PMT(UH(s[2],s[3]));}return p;}
static int ly_ny=5;
static void ly_head(const Z*B,const Z*W,const Z*wc,Z*xb){int pr=0,sk=ly_R==3&&ly_kl<64&&ly_kl>54;static Z U[30];const int R=ly_R,rs=5*ly_k;const Z*s=B;long dn=0,pd=15;
 for(int c=0,f=0;c<(R==3?16:12);c++)for(int y=0;y<ly_ny;y++,f^=1){int p=c/4,q=c%4,n=y<ly_ny-1?c:c+1,np=n/4,nq=n%4;const Z*w=W+10*y,*sn=B+rs*((y+1)%ly_ny)+(np<R?135*np:0)+(nq<3?45*nq:0);Z*t=ly_T+250*p+(p<3?50:100)*q,*a=ly_F[f],*b=a+100,*e=ly_F[2];
  if((p<R||q<3)&&!(sk&&c>8&&c<12))for(int i=dn;i<(pd==15?15:45);i++)a[i]=X(s[i],s[2*pd+i]),b[i]=X(s[i],s[pd+i]);ly_pp=sn;ly_po=ly_F[!f]-sn;ly_pd=pd=np<R?nq<3?15:45:R==3||nq<3?135:90;
  if(c==11&&sk);else if(p<R&&q<3){if(27*p+9*q<ly_kl){ly_lr1(s,w,t),ly_lc(a,b,w,t+30,1);if(c==8&&sk){ly_lr0(s,w,U);if(xb&&y==ly_ny-1){for(int h=0;h<2;h++){Z k=_mm512_maskz_mov_epi64(3,wc[h]),*o=t+150+h;for(int i=0;i<8;i++){Z*x=(i<3?U+10*i+6:t+18+4*i)+h,*u=o+(i<3?20*i+12:48+4*i),*v=o+(i<3?20*i+16:i<6?68+4*i:120-4*i);u[0]=v[0]=x[2];u[2]=X3(x[0],x[2],k);v[2]=x[0];}for(int i=0;i<9;i++)o[i/3*20+i%3*4]=k,o[i/3*20+i%3*4+2]=U[i/3*10+i%3*2+h];}memset(U,0,1920);}}}else if(xb&&!y)for(int i=0;i<50;i++)t[i]=_mm512_maskz_mov_epi64(3,wc[i&1]);}else if(p<R||R==3&&q<3)ly_gc(a,b,w,t);
  else if(R==2){if(q<3){for(int i=0;i<15;i++)e[i]=X(b[i],b[30+i]),e[15+i]=X(b[i],b[15+i]);ly_lr0(b,w,t);ly_lc(e,e+15,w,t+30,1);}else{for(int i=0;i<45;i++){Z x=X(s[i],s[135+i]);a[i]=X3(x,s[90+i],s[225+i]);b[i]=X3(x,s[45+i],s[180+i]);}ly_gc(a,b,w,t);}}
  else{for(int i=0;i<45;i++,s++){Z a0=X(s[0],s[270]),b1=X(s[45],s[180]),d0=X3(a0,s[45],s[315]),d1=X3(b1,s[0],s[135]),x=X3(X(a0,d1),s[90],s[360]),z=X3(X(b1,d0),s[90],s[225]);a[i]=x;b[i]=z;a[45+i]=X(x,d0);b[45+i]=X(z,d1);}ly_gc(a,b,w,t);ly_gc(a+45,b+45,w,t+100);}
  dn=ly_pp-sn;s=sn;if(xb&&y==ly_ny-1)pr=ly_red(pr,np<3+(R==3)?125*np+(np<3?25:50)*nq:ly_np+7,wc,xb);}}
static const int ly_s5[4]={1,5,25,128};static int ly_n;
static void ly_ic(int l,int p,int q){if(l<0){ly_c0[ly_nc++]=ly_n;ly_ix[ly_n++]=p;ly_ix[ly_n++]=q;return;}for(int a=0;a<5;a++)ly_ic(l-1,p+a*ly_s5[l],q+(a<3?a:7-a)*ly_s5[l]);}
static void ly_ir(int l,int p){if(l<0){ly_ix[ly_n++]=p;return;}for(int a=0;a<3;a++)ly_ir(l-1,p+a*ly_s5[l]);if(l<3||ly_R==3)ly_ic(l-1,p+3*ly_s5[l],p+4*ly_s5[l]);}
