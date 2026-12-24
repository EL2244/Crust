// outer builder. Hidden messages and openings become Keccak calls of the outer table; all checks on them are linear with public weights.
#include "params.h"
#include "outer.h"
#ifdef BYT // level 3: byte entries, read in GF(256)
#define NE 336L
#elif defined SBP // short block proof: 20 maps that fold a keel symbol out of a leaf, at 64, and the first 128 bytes of a call, at 84
#define NE 212L
#else
#define NE 64L
#endif
#ifdef L3J
void ob3_init(int,int,int,int),ob3_reset(int),ob3_prove(Tr*); int ob3_verify(Tr*); extern int ob3_calls[2]; extern double ob3_tm[8]; extern size_t ob3_sz[8]; void pp_info(),pp3_info();
#endif
#define CL _mm512_clmulepi64_epi128
#define ZV _mm512_setzero_si512()
#define BF _mm512_broadcast_i32x4
#ifdef SBP
#define MX 32768
#else
#define MX 16384
#endif
int LJ,LK,NSB,NNB; static int ns,nn,J; static V*OI,*OO; static u32 mask[64]; double ob_tm[8]; int ob_calls[2]; size_t ob_sz[8];
typedef struct{int c0,nl,D,pub; u64 dg[8];}Msg; static Msg ms[MX/8]; static int nm;
typedef struct{int cs,cd,ld,ch;}Lk; static Lk lk_[2*MX]; static int nlk; static int ov[MX/2],nov;
typedef struct{int id,off,n,cl; F*w;}Tm; static Tm tm_[MX/8]; static int ntm,ncl; static F ys[1024],*pool; static long np_;
typedef struct{int id,cl; F w;}Lf; static Lf lf[1024]; static int nlf; static F YY[6][1600];
typedef struct{int c,m,cl; F w;}Ex; static Ex ex_[8192]; static int nex; static F YK_[10][1088]; // weight w on map m of call c
static F*A,*B; enum{NW=52,NP=12};
#define LN_(T,c,l) ((u64*)(T+((c)>>3)*25+(l)))[(c)&7]
void ob_init(int lj,int lk,int nsb,int nnb){f_init(); LJ=lj;LK=lk;NSB=nsb;NNB=nnb;J=1<<lj; OI=big(200L*J);OO=big(200L*J); pool=big(16L<<18); A=big(16*NE*J);B=big(16*NE*J);
 for(int b=0;b<1<<(lj-lk);b++)mask[b]=b<nsb?0x1ffffff:b<nsb+nnb?0xffff:0; pl_init(lj,((nsb+nnb<<lk)+255)&~255); pp_init(lj,lk,mask);
#ifdef L3J
 ob3_init(L3J,L3K,L3S,L3N); pp_info(); pp3_info();
#endif
}
void ob_reset(int ver){
#ifdef L3J
 ob3_reset(ver);
#endif
ns=nn=nm=nlk=nov=ntm=ncl=nlf=nex=0;np_=0; if(!ver){memset(OI,0,200L*J); for(int c=NSB<<LK;c<(NSB+NNB)<<LK;c++)LN_(OI,c,16)=PADN;}}
void ob_hash(const u64*m,int nl,int D,u64*o,int c){u64 s[25]={0}; for(int i=0;i<=nl;i+=17){for(int l=0;l<17;l++)s[l]^=i+l<nl?m[i+l]:i+l==nl?PADW(D):0; if(i+17>nl)s[16]^=1ULL<<63; if(c>=0){for(int l=0;l<25;l++)LN_(OI,c,l)=s[l]; c++;} kp(s,HR);} memcpy(o,s,64);}
int ob_msg(const u64*m,int nl,int D,u64*dg){Msg*q=ms+nm; q->c0=ns;q->nl=nl;q->D=D;q->pub=0; ns+=nl/17+1; if(ns>NSB<<LK){printf("sponge blocks full\n");abort();} if(m){ob_hash(m,nl,D,q->dg,q->c0); if(dg)memcpy(dg,q->dg,64);} return nm++;}
void ob_pub(int id,const u64*dg){ms[id].pub=1; memcpy(ms[id].dg,dg,8*DG);}
int ob_bh; // bits ground after a hidden word
int ob_hide(Tr*t,const void*m,int nl){u64 d[8]; int id=ob_msg(t->ver?0:m,nl,D_MSG,d); tr_sendb(t,d,8*DG); ob_pub(id,d); if(t->mn<ob_bh)t->mn=ob_bh; return id;}
int ob_last(int id){return ms[id].c0+ms[id].nl/17;}
int ob_node(const u64*l,const u64*r,int cs,int side,u64*o){int c; if(nn<NNB<<LK)c=(NSB<<LK)+nn++; else{c=ov[nov++]=ns++; if(ns>NSB<<LK){printf("full\n");abort();}} if(l){u64 s[25]={0}; memcpy(s,l,64);memcpy(s+8,r,64); s[16]=PADN; for(int i=0;i<25;i++)LN_(OI,c,i)=s[i]; kp(s,HR); memcpy(o,s,64);} lk_[nlk++]=(Lk){cs,c,8*side,-1}; return c;}
void ob_link(int cs,int id,int off){lk_[nlk++]=(Lk){cs,id,off,1};}
void ob_term(int id,int off,const F*w,int n){tm_[ntm++]=(Tm){id,off,n,ncl,pool+np_}; memcpy(pool+np_,w,16*n); np_+=n; if(np_>1<<18)abort();}
void ob_byte(int id,const F*w,int n){ob_term(id,-1,w,n);}
void ob_leaf(int id,F w){lf[nlf++]=(Lf){id,ncl,w};} void ob_prof(const F*Y){memset(YY,0,sizeof YY); for(int i=0;i<100;i++)memcpy(YY[i/17]+64*(i%17),Y+64*i,1024);}
void ob_close(F y){ys[ncl++]=y;}
#ifdef SBP
// class a of a level-0 leaf lies in lanes 24a..24a+15 and 96..99, so in these calls k of its sponge
static const u8 KK[10]={0,1,2,2,3,4,5,5,5,5},KA[10]={0,1,1,2,2,3,0,1,2,3};
void ob_kprof(const F*Y){memset(YK_,0,sizeof YK_); for(int m=0;m<10;m++)for(int i=17*KK[m];i<17*KK[m]+17&&i<100;i++)memcpy(YK_[m]+64*(i%17),Y+6400*KA[m]+64*i,1024);}
void ob_kleaf(int id,const F*w){for(int m=0;m<10;m++){int c=ms[id].c0+KK[m]; ex_[nex++]=(Ex){c,64+m,ncl,w[KA[m]]}; if(m)ex_[nex++]=(Ex){c-1,74+m,ncl,w[KA[m]]};}}
void ob_tag(int id,int j){ex_[nex++]=(Ex){ms[id].c0,84+j,ncl,F1};}
void ob_join(int c,int d,int lane){lk_[nlk++]=(Lk){c,d,lane,-1};} // the second child of node d
const V*ob_table(){return OI;} int ob_first(int id){return ms[id].c0;}
#endif
// A[c][0..24]=weights on In lanes, [25..49] on Out lanes, [52+k] leaf profile k on In, [58+k] on Out
AI void am(const Msg*q,int i,F w){int c=q->c0+i/17,l=i%17; A[NE*c+l]=fx(A[NE*c+l],w); if(i>16)A[NE*(c-1)+25+l]=fx(A[NE*(c-1)+25+l],w);}
AI F l64(u64 x){return _mm_set_epi64x(0,x);}
int ob_off; // tests: 1, 2 and 4 remove the own constraints, the link constraints and the equations
static void off(F*x){if(ob_off&1)memset(x,0,400); if(ob_off&2)memset(x+25,0,128); if(ob_off&4)memset(x+40,0,16*ncl);}
static F weights(Tr*t){static F kc[MX+2048]; tr_xof(t,0,kc,J+40+ncl); off(kc+J); F*la=kc+J,*lb=la+25,*kl=la+40,v=F0,X=_mm_set_epi64x(1,0); memset(A,0,16*NE*J);
 for(int i=0;i<ncl;i++)v=fx(v,fm(kl[i],ys[i]));
 for(int i=0;i<nm;i++){Msg*q=ms+i; int e=q->nl/17; for(int k=0;k<=e;k++){int c=q->c0+k; for(int l=17;l<25;l++){F w=fm(kc[c],la[l]); A[NE*c+l]=w; if(k)A[NE*(c-1)+25+l]=w;}}
  int c=q->c0+e; for(int j=q->nl;j<17*e+17;j++){F w=fm(kc[c],la[j%17]); am(q,j,w); v=fx(v,fm(w,l64((j==q->nl?PADW(q->D):0)^(j%17==16?1ULL<<63:0))));}
  if(q->pub)for(int l=0;l<DG;l++){F w=fm(kc[c],lb[l]); A[NE*c+25+l]=fx(A[NE*c+25+l],w); v=fx(v,fm(w,l64(q->dg[l])));}}
 for(int i=0;i<nov;i++)for(int l=16;l<25;l++){F w=A[NE*ov[i]+l]=fm(kc[ov[i]],la[l]); if(l==16)v=fx(v,fm(w,l64(PADN)));}
 for(int i=0;i<nlk;i++){Lk*k=lk_+i; for(int l=0;l<8;l++){F w=fm(kc[k->cs],lb[l]); A[NE*k->cs+25+l]=fx(A[NE*k->cs+25+l],w); if(k->ch<0)A[NE*k->cd+k->ld+l]=fx(A[NE*k->cd+k->ld+l],w); else am(ms+k->cd,k->ld+l,w);}}
 for(int i=0;i<ntm;i++){Tm*m=tm_+i; F a=kl[m->cl],b=fm(a,X); if(m->off<0)for(int j=0;j<m->n;j++){F w=fm(a,m->w[j]),*p=A+NE*(ms[m->id].c0+j/136)+64+j%136; *p=fx(*p,w); if(j>135)p[136-NE]=fx(p[136-NE],w);} else for(int j=0;j<m->n;j++){am(ms+m->id,2*(m->off+j),fm(a,m->w[j])); am(ms+m->id,2*(m->off+j)+1,fm(b,m->w[j]));}}
 for(int i=0;i<nlf;i++){F w=fm(kl[lf[i].cl],lf[i].w); int c=ms[lf[i].id].c0; for(int k=0;k<6;k++){A[NE*(c+k)+52+k]=w; if(k)A[NE*(c+k-1)+58+k]=w;}}
 for(int i=0;i<nex;i++){F*p=A+NE*ex_[i].c+ex_[i].m; *p=fx(*p,fm(kl[ex_[i].cl],ex_[i].w));} ob_calls[0]=ns;ob_calls[1]=nn; return v;}
static void eqt(const F*r,int n,F*o){o[0]=F1; for(int t=0;t<n;t++)for(long i=(1L<<t)-1;i>=0;i--){F x=fm(o[i],r[t]); o[2*i]=fx(o[i],x); o[2*i+1]=x;}}
static void mkU(const F*a,F*Ui,F*Uo){static F xz[72]; for(int z=0;z<72;z++)xz[z]=z<64?l64(1ULL<<z):IO[1<<z%8]; for(int h=0;h<2;h++){F*U=h?Uo:Ui; for(int l=0;l<25;l++)for(int z=0;z<64;z+=4){V x=vm(BF(a[25*h+l]),VL(xz+z)); if(l<17&&NE>300)x=vx(x,vm(BF(a[64+136*h+8*l+z/8]),VL(xz+64+z%8))); else if(l<17)for(int k=h;k<6;k++)x=vx(x,vm(BF(a[52+6*h+k]),VL(YY[k]+64*l+z)));
  if(NE==212&&l<17){for(int m=h;m<10;m++)x=vx(x,vm(BF(a[64+10*h+m]),VL(YK_[m]+64*l+z))); if(!h&&l<16)x=vx(x,vm(BF(a[84+8*l+z/8]),VL(xz+64+z%8)));} VS(U+64*l+z,x);}}}
static F cst(const F*r,const F*U){F e[64],s=F0,u=F0; eqt(r,LJ-LK,e); for(int b=NSB;b<NSB+NNB;b++)s=fx(s,e[b]); for(int z=0;z<64;z++)if(PADN>>z&1)u=fx(u,U[1024+z]); return fm(s,u);}
#define MAC(c,x,y) {V x_=x,y_=y; (c)[0]=vx((c)[0],CL(x_,y_,0)); (c)[1]=vx((c)[1],CL(x_,y_,0x11)); (c)[2]=vx3((c)[2],CL(x_,y_,1),CL(x_,y_,0x10));}
AI V rd3(const V*c){return vred(vx(c[0],_mm512_bslli_epi128(c[2],8)),vx(c[1],_mm512_bsrli_epi128(c[2],8)));}
static F Ui[1600],Uo[1600],r1[16],r2[16];
void ob_prove(Tr*t){double t0=now(); size_t s0=t->n; ob_sz[0]=s0; pl_out(OI,OO); pp_commit(t,OI); ob_sz[1]=t->n-s0; s0=t->n; double t1=now(); weights(t);
 static V M[16][272]; for(int k=0;k<(NE==212?16:6);k++)pc_mkm(M[k],k<6?YY[k]:YK_[k-6],17);
 for(int g=0;g<J/8;g++){F*b=B+8*NE*g; for(int h=0;h<2;h++){V*p=(h?OO:OI)+25*g; for(int l=0;l<25;l++)for(int i=0;i<8;i++)b[NE*i+25*h+l]=l64(((u64*)(p+l))[i]); if(NE>300)for(int j=0;j<1088;j++)b[NE*(j/8%8)+64+136*h+j/64*8+j%8]=IO[((u8*)p)[j]]; else for(int k=h;k<6;k++){V o[2]; pc_lin17(p,M[k],o); for(int i=0;i<8;i++)b[NE*i+52+6*h+k]=((F*)o)[i];}
  if(NE==212){for(int k=h;k<10;k++){V o[2]; pc_lin17(p,M[6+k],o); for(int i=0;i<8;i++)b[NE*i+64+10*h+k]=((F*)o)[i];} if(!h)for(int j=0;j<1024;j++)b[NE*(j/8%8)+84+j/64*8+j%8]=IO[((u8*)p)[j]];}}}
 for(int i=LJ-1;i>=0;i--){V c0[3]={ZV,ZV,ZV},c2[3]={ZV,ZV,ZV}; V*a=(V*)A,*b=(V*)B; for(long j=0;j<1L<<i;j++)for(int k=0;k<NE/4;k++){V x=a[NE/2*j+k],y=b[NE/2*j+k]; MAC(c0,x,y) MAC(c2,vx(x,a[NE/2*j+NE/4+k]),vx(y,b[NE/2*j+NE/4+k]))}
  F m[2]={vh(rd3(c0)),vh(rd3(c2))}; tr_send(t,m,2); F r=r1[i]=tr_ch(t,0); V R=BF(r); for(long j=0;j<1L<<i;j++)for(int k=0;k<NE/4;k++){V x=a[NE/2*j+k],y=b[NE/2*j+k]; a[NE/4*j+k]=vx(x,vm(R,vx(x,a[NE/2*j+NE/4+k]))); b[NE/4*j+k]=vx(y,vm(R,vx(y,b[NE/2*j+NE/4+k])));}}
 F vi=F0,vo=F0; for(int i=0;i<NE;i++){F x=fm(A[i],B[i]); if(i<25||(i>51&&i<58)||(NE==212?(i>63&&i<74)||i>83:i>63&&i<200))vi=fx(vi,x); else vo=fx(vo,x);} tr_send(t,&vo,1); mkU(A,Ui,Uo); memcpy(r2,r1,256); ob_sz[2]=t->n-s0; s0=t->n; double t2=now();
 pl_prove(t,OI,r2,Uo,&vo); ob_sz[3]=t->n-s0; s0=t->n; double t3=now(); F mu=tr_ch(t,0); for(int i=0;i<1600;i++)Uo[i]=fm(Uo[i],mu); F v=fx(fx(vi,fm(mu,vo)),fx(cst(r1,Ui),cst(r2,Uo))); pp_open(t,OI,r1,Ui,r2,Uo,v); ob_sz[4]=t->n-s0;
 ob_tm[0]=t1-t0;ob_tm[1]=t2-t1;ob_tm[2]=t3-t2;ob_tm[3]=now()-t3;
#ifdef L3J
 ob3_prove(t); printf("[third proof: calls %d+%d, bytes %zu %zu %zu %zu] | ms %.1f %.1f %.1f %.1f\n",ob3_calls[0],ob3_calls[1],ob3_sz[1],ob3_sz[2],ob3_sz[3],ob3_sz[4],ob3_tm[0],ob3_tm[1],ob3_tm[2],ob3_tm[3]);
#endif
}
// V: no table. a[] = sum_c eq(r1,c) A[c][.] accumulated row by row
typedef struct{F l,h,m;}U3; AI void u3(U3*c,F a,F b){c->l=fx(c->l,_mm_clmulepi64_si128(a,b,0));c->h=fx(c->h,_mm_clmulepi64_si128(a,b,0x11));c->m=_mm_ternarylogic_epi64(c->m,_mm_clmulepi64_si128(a,b,1),_mm_clmulepi64_si128(a,b,0x10),0x96);} AI F r3(const U3*c){return fred(fx(c->l,_mm_slli_si128(c->m,8)),fx(c->h,_mm_srli_si128(c->m,8)));}
static U3 ua[2][NE]; static F e[MX]; AI void av(const Msg*q,int i,F w){int c=q->c0+i/17,l=i%17; u3(ua[0]+l,w,e[c]); if(i>16)u3(ua[0]+25+l,w,e[c-1]);}
int ob_verify(Tr*t){double t0=now(); if(!pp_vcommit(t))return 0; static F kc[MX+2048]; tr_xof(t,0,kc,J+40+ncl); off(kc+J); F*la=kc+J,*lb=la+25,*kl=la+40,v=F0,pr=F1,pb=F0,m[2],vo,a[NE]; for(int i=LJ-1;i>=0;i--){tr_send(t,m,2); F r=r1[i]=tr_ch(t,0); v=fx(m[0],fm(r,fx(fx(v,m[1]),fm(r,m[1])))); pr=fm(pr,r);}
 e[0]=F1; for(int i=0;i<LJ;i++){F r=r1[LJ-1-i]; if(i<2)for(int j=0;j<1<<i;j++)e[j]=fx(e[j],e[j+(1<<i)]=fm(e[j],r)); else for(int j=0;j<1<<i;j+=4){V x=VL(e+j),y=vm(x,BF(r)); VS(e+j,vx(x,y)); VS(e+j+(1<<i),y);}}
 U3 s[6]; memset(s,0,sizeof s); memset(ua,0,sizeof ua); for(int i=0;i<ncl;i++)pb=fx(pb,fm(kl[i],ys[i]));
 for(int i=0;i<nm;i++){Msg*q=ms+i; int n=q->nl/17,c=q->c0+n; for(int k=q->c0;k<=c;k++){u3(s,kc[k],e[k]); if(k>q->c0)u3(s+1,kc[k],e[k-1]);}
  for(int j=q->nl;j<17*n+17;j++){F w=fm(kc[c],la[j%17]); av(q,j,w); pb=fx(pb,fm(w,l64((j==q->nl?PADW(q->D):0)^(j%17==16?1ULL<<63:0))));}
  if(q->pub)for(int l=0;l<DG;l++){F w=fm(kc[c],lb[l]); u3(ua[0]+25+l,w,e[c]); pb=fx(pb,fm(w,l64(q->dg[l])));}}
 {F z=F0; for(int i=0;i<nov;i++)u3(s+2,kc[ov[i]],e[ov[i]]),z=fx(z,kc[ov[i]]); pb=fx(pb,fm(fm(z,la[16]),l64(PADN)));}
 for(int i=0;i<nlk;i++){Lk*k=lk_+i; u3(s+3,kc[k->cs],e[k->cs]); if(k->ch<0)u3(s+4+k->ld/8,kc[k->cs],e[k->cd]); else for(int l=0;l<8;l++)av(ms+k->cd,k->ld+l,fm(kc[k->cs],lb[l]));}
 for(int i=0;i<ntm;i++){Tm*q=tm_+i; int c0=ms[q->id].c0,j=2*q->off,n=j+2*q->n; if(j<0){for(int c=0;136*c<q->n;c++){F x=fm(kl[q->cl],e[c0+c]),y=c?fm(kl[q->cl],e[c0+c-1]):F0; for(j=0;j<136&&136*c+j<q->n;j++)u3(ua[0]+64+j,x,q->w[136*c+j]),u3(ua[0]+200+j,y,q->w[136*c+j]);} continue;} const F*w=q->w-q->off; while(j<n){int c=j/17,h=17*c+17<n?17*c+17:n; F x=fm(kl[q->cl],e[c0+c]),y=c?fm(kl[q->cl],e[c0+c-1]):F0; for(;j<h;j++){U3*u=ua[j&1]+j-17*c; u3(u,x,w[j/2]); u3(u+25,y,w[j/2]);}}}
 for(int i=0;i<nlf;i++){F w=fm(kl[lf[i].cl],lf[i].w); int c=ms[lf[i].id].c0; for(int k=0;k<6;k++){u3(ua[0]+52+k,w,e[c+k]); if(k)u3(ua[0]+58+k,w,e[c+k-1]);}}
 for(int i=0;i<nex;i++)u3(ua[0]+ex_[i].m,fm(kl[ex_[i].cl],ex_[i].w),e[ex_[i].c]);
 F z[6]; for(int i=0;i<6;i++)z[i]=r3(s+i); for(int l=0;l<NE;l++)a[l]=fx(r3(ua[0]+l),fm(r3(ua[1]+l),_mm_set_epi64x(1,0)));
 for(int l=0;l<25;l++){if(l>15)a[l]=fx(a[l],fm(la[l],l>16?fx(z[0],z[2]):z[2])); else a[l]=fx(a[l],fm(lb[l%8],z[4+l/8])); if(l>16)a[25+l]=fx(a[25+l],fm(la[l],z[1])); if(l<8)a[25+l]=fx(a[25+l],fm(lb[l],z[3]));} v=fx(v,fm(pr,pb));
 tr_send(t,&vo,1); v=fx(v,vo); mkU((F*)a,Ui,Uo); memcpy(r2,r1,256); double t1=now(); if(!pl_verify(t,r2,Uo,&vo))return 0; double t2=now(); F mu=tr_ch(t,0); for(int i=0;i<1600;i++)Uo[i]=fm(Uo[i],mu); v=fx(fx(v,fm(mu,vo)),fx(cst(r1,Ui),cst(r2,Uo))); int ok=pp_verify(t,r1,Ui,r2,Uo,v); ob_tm[4]=t1-t0;ob_tm[5]=t2-t1;ob_tm[6]=now()-t2;
#ifdef L3J
 ok=ok&&ob3_verify(t);
#endif
 return ok&&!t->bad;}
