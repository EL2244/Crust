// Aggregator and validator: admission, the sumcheck over wallets, and the hand-over to the Keccak layers. Messages and openings are in the clear.
// SR and HR are 12 (TurboSHAKE's permutation, the last 12 rounds of Keccak-f) or 24 (SHAKE's).
// The variables abl (a mask of checks switched off) and cheat (a lying aggregator) are set only by the tests.
#include "params.h"
#include "field8.h"
#include <x86intrin.h>
#include <sys/resource.h>
#define NBL NBK(LL)
#define C_N (TQ*NBL)
#define C_R (C_N+TQ*DEP)
#define C_2 (C_R+NBK(L1))
#define C_3 (C_2+NBK(L2))
#define C_4 (C_3+NBK(L3))
#define NCP (64*CH)
#define WQ (WIRE/8)
#define WQP ((WQ+7)/8*8+8)
// linear entries
#define A_I WW
#define A_Q (A_I+DD)
#define A_P (A_Q+K1+1)
#define A_D (A_P+TQ*DEP*AR)
#define A_1 (A_D+1)
#define N1 (A_1+1)
#define CHL ((NCALL+63)/64)
#ifndef CHO
#define CHO CHL // tiles whose outputs are needed
#endif
#define NP_ (TQ*DEP)
void lf_xh(const u8*x,u8*o);
static int NE,NX_,nS,nC,hB,hH,hC,hU,hA,hP,NH,vZ,vL,vM,vE,vY,vQ,vB,NW,qi[2048]; static u16 (*XT)[128];
#define NVAL (KC*16+100+2*KC)
static int LN,n,ng,NG,NQ,NU,TS,abl; // groups 0..99 chi, 100 pad, then glue
static int oB,oT,oP,oS,oa,ob; static E*TB; static V*TW,*IN,*OUT; static Coins*CO; static F XP[128],SB[16],*Sin,*Sout,*Uin,*Uout;
static int gco[2048],gst[2048],gq[2049],nst,uv[8192],*fo,*fi,nf; static u128 sts[512]; static F uc[8192]; static E*uE,cjE[K1],omE[K1],sbE[16],pdE[128],rcE[SR][4]; static u8 u1[8192];
typedef struct{F lam[TQ],rho[128],l1[3],l2[NL],nu[TQ*DEP*2],e0,e1[K1],e2[128],e3[100],e4[128],e5,e6,e7[512],e8[NS2],l3[NL],e9[128],e10[NP_],r0[16]; V Mc[TQ][16],Mb[32][16],Mp[32],My[33][16]; E t2[2*NL],t3[2*NL];}SC;
#define NSC (TQ+128+3+NL+TQ*DEP*2+MR*(K1+1015+NS2+NL+NP_))
static void sc_mk(SC*s){F c[128]; if(abl&1)memset(s->rho,0,2048); if(abl&2)memset(s->l1,0,48); if(abl&4)memset(s->l2,0,16*NL); if(abl&8)memset(s->nu,0,sizeof s->nu);
 for(int q=0;q<TQ;q++){for(int i=0;i<64;i++)c[i]=i<16?fm(s->lam[q],CB[i]):c[i-16]; mk_acc(s->Mc[q],c);}
 for(int u=0;u<16;u++){for(int i=0;i<128;i++)c[i]=fm(s->rho[i],CB[u]); mk_acc(s->Mb[2*u],c); mk_acc(s->Mb[2*u+1],c+64);} mk_ap(s->Mp,s->rho);
 if(abl&128)memset(&s->e0,0,(u8*)s->r0-(u8*)&s->e0); for(int i=0;i<2*NL;i++)s->t2[i]=i<NL?eb(s->l2[i]):ex(s->t2[i-NL],s->t2[i-NL+YK]),s->t3[i]=i<NL?eb(s->l3[i]):ex(s->t3[i-NL],s->t3[i-NL+YK]);
 if(MR){for(int I=0;I<128;I++)if(I>=DD||!(I&(I-1)))s->e9[I]=F0; for(int k=1,m=0;k<7;k++)for(int l=0;4*l<1<<k;l++){for(int i=0;i<64;i++)c[i]=4*l+i/16<1<<k?fm(s->e9[4*l+i/16+(1<<k)],CB[i%16]):F0; mk_acc(s->My[m++],c);}}}
static int term(int v,F c){for(int i=0;i<NU;i++)if(uv[i]==v&&fe(uc[i],c))return i; uv[NU]=v;uc[NU]=c;u1[NU]=fe(c,F1);return NU++;}
static void addl(Lin*l){for(int i=0;i<l->n;i++)fi[fo[nf+1]++]=term(l->t[i].v,l->t[i].c);}
static void nd_init(int ln){LN=ln;n=1<<ln;ng=n/8; f_init();st_init();lf_init();sb_init(ln);pc_init(ln); u8 p[64]; for(int i=0;i<64;i++)p[i]=i%8*8+i/8; PM=VL(p);
 for(int i=0;i<128;i++)XP[i]=uf((u128)1<<i),pdE[i]=eb(fm(XP[i/16],CB[i%16])); for(int u=0;u<16;u++)sbE[u]=eb(SB[u]=fsn(CB[u],127)); for(int j=0;j<K1;j++)cjE[j]=eb(lf_cj[j]),omE[j]=eb(WF[j]);
 for(int r=0;r<SR;r++)for(int i=0;i<4;i++)rcE[r][i]=eb(WF[RC[24-SR+r]>>16*i&65535]);
 fo=calloc(8192,4);fi=calloc(1<<18,4); NG=101; // forms per group: c-form, then (a,b) of each product
 for(int r=0;r<st_nrow;){int e=r; while(e<st_nrow&&st_row[e].steps==st_row[r].steps&&st_row[e].coin==st_row[r].coin)e++; int k=0; while(k<nst&&sts[k]!=st_row[r].steps)k++; if(k==nst)sts[nst++]=st_row[r].steps;
  gst[NG]=k;gco[NG]=st_row[r].coin;gq[NG]=NQ; fo[nf+1]=fo[nf]; for(int i=r;i<e;i++)addl(&st_row[i].c); nf++; for(int i=r;i<e;i++)if(st_row[i].a.n&&st_row[i].b.n){fo[nf+1]=fo[nf];addl(&st_row[i].a);nf++;fo[nf+1]=fo[nf];addl(&st_row[i].b);nf++;NQ++;} NG++; r=e;} gq[NG]=NQ;
 uE=big(128*NU+128); for(int i=0;i<NU;i++)uE[i]=eb(uc[i]); for(int i=0;i<128;i++){if(st_pi[0][i]>=0||st_pi[1][i]>=0)nS=i+1; for(int k=0;k<nst;k++)if(sts[k]>>i&1)nS=i+1;} for(int g=101;g<NG;g++)if(gco[g]>=nC)nC=gco[g]+1;
 hB=K1+1;hH=hB+nS;hC=hH+100;hU=hC+nC;hP=hU+2;hA=hP; for(int g=101;g<NG;g++)qi[g]=gq[g+1]>gq[g]?hA++:-1; NH=hA+NL*NS2; vZ=NH;vL=vZ+3;vM=vL+K1;vE=vM+128;vY=vE+128;vQ=vY+6*TQ;vB=vQ+6*TQ;NW=vB+3*NP_; if(MR&&2*NH+32*TQ+2>25*(NCP-NCALL))abort();
 NX_=MR?4+nst+NL+6*TQ+NP_:0; NE=N1+NX_; oB=NE;oS=2*NE;oa=oS+1600;ob=oa+NQ;oT=ob+NQ;oP=oT+NG;TS=oP+NG;
 size_t s=(size_t)NCP*25600; Uin=big(s);Uout=big(s);CO=big(sizeof(Coins)*n);}
static void nd_palloc(){size_t s=(size_t)NCP*25600; Sin=big(s);Sout=big(s); TB=big((size_t)ng*TS*128); TW=big((size_t)ng*WQP*64); IN=big((size_t)ng*NCP*1600+65536); OUT=big((size_t)ng*NCP*1600+65536);
 if(MR){XT=big(MM_*256); F col[128],iv[128]; static LM q; for(int i=0;i<128;i++)col[i]=fm(CB[i%16],XP[i/16]); if(!lm_inv(col,iv))abort(); lm_make(&q,iv); for(int p=0;p<MM_;p++){F x[128]; x[0]=F1; for(int k=0;k<7;k++)for(int i=0;i<1<<k;i++)x[i+(1<<k)]=fm(x[i],WF[p>>k]); for(int i=0;i<128;i++)XT[p][i]=lm_ap(&q,x[i])[0];}}
 V A[25]={0}; kp8(A,HR); for(int g=0;g<ng;g++)for(int c=NCALL;c<NCP;c++)memcpy(OUT+((size_t)g*NCP+c)*25,A,1600);}
// native values of 8 clients: H[0..K1)=L_j, H[K1]=Z_A, H[hB..]=L^B, H[hA..]=a^s, z, tau, Z_B, selector bits; T[NG], cst (times gam)
static E in_[512],iA,iB,RCi[4];
static void natv(const Coins*co,E gam,E*H,E*T,E*cst){static E LB[128],tp[128],R[SR]; E*L=H,*a=H+hA,z,tau; for(int i=0;i<8;i++){ep(&z,i,co[i].z);ep(&tau,i,co[i].tau);for(int l=0;l<NL;l++)ep(a+l,i,co[i].a[l]);}
 E one=eb(F1),p0=one,p1=one,p2=one,p3=one; const int h=K1/4; // four chains of prefix products (K1 is a multiple of 4)
 for(int j=0;j<h;j++){L[j]=p0;L[h+j]=p1;L[2*h+j]=p2;L[3*h+j]=p3; p0=em(p0,ex(z,omE[j]));p1=em(p1,ex(z,omE[h+j]));p2=em(p2,ex(z,omE[2*h+j]));p3=em(p3,ex(z,omE[3*h+j]));}
 E x=em(p0,p1),y=em(p2,p3),ZA=H[K1]=em(x,y),s0=em(p1,y),s1=em(p0,y),s2=em(x,p3),s3=em(x,p2);
 for(int j=h-1;j>=0;j--){L[j]=em(em(L[j],cjE[j]),s0);L[h+j]=em(em(L[h+j],cjE[h+j]),s1);L[2*h+j]=em(em(L[2*h+j],cjE[2*h+j]),s2);L[3*h+j]=em(em(L[3*h+j],cjE[3*h+j]),s3); s0=em(s0,ex(z,omE[j]));s1=em(s1,ex(z,omE[h+j]));s2=em(s2,ex(z,omE[2*h+j]));s3=em(s3,ex(z,omE[3*h+j]));}
 E sk_[8]; sk_[0]=z; for(int k=0;k<7;k++)sk_[k+1]=ex(em(sk_[k],sk_[k]),sk_[k]);
 LB[0]=one; for(int k=6;k>=0;k--)for(int i=(64>>k)-1;i>=0;i--){E t=em(LB[i],ex(sk_[k],eb(WF[(BOFF>>k)+2*i]))); LB[2*i]=ex(t,LB[i]); LB[2*i+1]=t;} memcpy(H+hB,LB,128*nS); // L_s=prod_k (s_k(z+w_s)+1)
 H[vZ]=z;H[vZ+1]=tau;H[vZ+2]=sk_[7]; E ZB=ex(sk_[7],eb(WF[BOFF>>7])),iv=em(einv(em(ZA,ZB)),gam); iA=em(iv,ZB);iB=em(iv,ZA);
 tp[0]=one;tp[1]=tau; for(int i=2;i<100;i++)tp[i]=em(tp[i/2],tp[i-i/2]); for(int i=0;i<100;i++)T[i]=em(tp[i],iA); T[100]=gam; for(int i=0;i<nC;i++)tp[i]=em(tp[i],iB);
 for(int k=0;k<nst;k++){E t=E0; for(int w=0;w<2;w++)for(u64 m=sts[k]>>64*w;m;m&=m-1)t=ex(t,LB[64*w+__builtin_ctzll(m)]); in_[k]=t;} for(int g=101;g<NG;g++)T[g]=em(in_[gst[g]],tp[gco[g]]);
 for(int r=0;r<SR;r++){E t=L[r]; for(int c=1;c<NC;c++)t=ex(t,L[c*SR+r]); R[r]=t;} {Ac d=A0; for(int i=0;i<4;i++){Ac c=A0; for(int r=0;r<SR;r++)mac(&c,R[r],rcE[r][i]); mac(&d,RCi[i]=red(c),T[i]);} *cst=red(d);}
 for(int s=1;s<NS2;s++){E w[2*NL]; for(int m=2*NL-2;m>=0;m--){Ac c=A0; for(int k=m<NL?0:m-NL+1;k<NL&&k<=m;k++)mac(&c,a[k],a[(s-1)*NL+m-k]); w[m]=red(c);} for(int m=2*NL-2;m>=NL;m--)w[m-NL]=ex(w[m-NL],w[m]),w[m-NL+YK]=ex(w[m-NL+YK],w[m]); memcpy(a+s*NL,w,128*NL);}}
static void phiv(const SC*s,E*H){for(int j=0;j<K1;j++)H[vL+j]=ap(H[j],s->Mp); E x=H[K1]; for(int c=0;c<128;c++,x=et(x))H[vM+c]=ap(x,s->Mp);}
// word weights and Q weights: K-linear in H
static void asmb(const E*H,const SC*s,E*A){for(int l=0;l<NL;l++){E t=s->t2[l]; for(int v=0;v<8;v++,t=et(t))A[WT+8*l+v]=t;}
 for(int i=0;i<NS;i++){Ac c=A0; for(int k=0;k<NL;k++)mac(&c,H[hA+i/NL*NL+k],s->t2[k+i%NL]); E t=red(c); U_ for(int v=0;v<8;v++,t=et(t))A[8*i+v]=t;}
 E l0=eb(s->l1[0]); for(int j=0;j<K1;j++){A[j]=ex(A[j],H[vL+j]); int k=j%SR==SR-1?WO+j/SR:j+1; A[k]=ex(A[k],em(H[j],l0));} for(int c=0;c<128;c++)A[WM+c]=ex(A[WM+c],H[vM+c]);
 for(int k=0;k<3;k++){E l=eb(s->l1[k]),x=em(k?ex(H[vZ+2],eb(WF[BOFF>>7])):H[K1],l); for(int v=0;v<8;v++,x=et(x))A[WM+128+8*k+v]=ex(A[WM+128+8*k+v],x); if(k)for(int i=0;i<nS;i++){int j=st_pi[k-1][i]; if(j>=0)A[j]=ex(A[j],em(H[hB+i],l));}}
 memcpy(A+A_Q,H,128*(K1+1));}
static E HH[4*K1+2048];
static void weights(const Coins*co,E gam,int g1,const SC*s,E*A,E*T){natv(co,gam,HH,T,A+A_1); phiv(s,HH); asmb(HH,s,A); if(!g1){for(int j=0;j<WW;j++)A[j]=em(A[j],gam); for(int j=A_Q;j<A_P;j++)A[j]=em(A[j],gam);}
 static E lo[TQ][8],hi[TQ][16]; for(int q=0;q<TQ;q++){E f[7]; u32 d[8]; for(int i=0;i<8;i++){d[i]=co[i].pos[q]; for(int k=0;k<7;k++)ep(f+k,i,WF[d[i]>>k]); d[i]-=q*SZ;}
  lo[q][0]=em(gam,eb(s->lam[q])); hi[q][0]=eb(F1); for(int k=0;k<3;k++)for(int i=0;i<1<<k;i++)lo[q][i+(1<<k)]=em(lo[q][i],f[k]); for(int k=0;k<4;k++){hi[q][1<<k]=f[3+k]; for(int i=1;i<1<<k;i++)hi[q][i+(1<<k)]=em(hi[q][i],f[3+k]);}
  for(int l=0;l<DEP;l++){u8 m[AR]={0}; for(int i=0;i<8;i++)m[d[i]%AR]|=1<<i,d[i]/=AR; for(int k=0;k<AR;k++)A[A_P+AR*(q*DEP+l)+k]=(E){_mm512_maskz_mov_epi64(m[k],gam.l),_mm512_maskz_mov_epi64(m[k],gam.h)};}}
 for(int I=0;I<DD;I++){Ac c=A0; for(int q=0;q<TQ;q++)mac(&c,lo[q][I&7],hi[q][I>>3]); A[A_I+I]=red(c);} A[A_D]=gam;
 if(abl&16){for(int g=0;g<NG;g++)T[g]=E0; for(int e=A_Q;e<A_P;e++)A[e]=E0; A[A_1]=E0;}}
// stubless mode (MR): remaining entries of A and the hint-by-hint products xa*xb, all affine in the views H and in P
static E cdot(const E*x,const F*c,int k){Ac a=A0; for(int i=0;i<k;i++)mac(&a,x[i],eb(c[i])); return red(a);}
static void extra(const E*H,const E*P,const SC*s,E*A,E*xb){E one=eb(F1),*xa=A+N1; asmb(H,s,A); memcpy(A+A_I,H+vE,128*DD); A[A_D]=one;A[A_1]=E0;
 for(int k=0;k<NP_;k++){E p=H[vB+k],q=H[vB+NP_+k],r=H[vB+2*NP_+k],*a=A+A_P+4*k; a[0]=ex(ex3(p,q,r),one);a[1]=ex(p,r);a[2]=ex(q,r);a[3]=r; *xa++=em(p,eb(s->e10[k])); *xb++=q;}
 *xa++=H[vZ]; *xb++=ex(cdot(H,s->e1,K1),cdot(H+hB,s->e2,nS)); *xa++=H[vZ+1]; *xb++=ex(cdot(H+hH+1,s->e3,99),cdot(H+hC+1,s->e4,nC-1));
 *xa++=em(H[hU],eb(s->e5)); *xb++=H[K1]; *xa++=em(H[hU+1],eb(s->e6)); *xb++=ex(H[vZ+2],eb(WF[BOFF>>7]));
 for(int k=0;k<nst;k++){E t=E0; for(int w=0;w<2;w++)for(u64 m=sts[k]>>64*w;m;m&=m-1)t=ex(t,H[hB+64*w+__builtin_ctzll(m)]); xa[k]=t;xb[k]=E0;} for(int g=101;g<NG;g++)xb[gst[g]]=ex(xb[gst[g]],em(qi[g]<0?P[g]:H[qi[g]],eb(s->e4[gco[g]]))); xa+=nst;xb+=nst;
 E w[NL]; for(int k=0;k<NL;k++){Ac c=A0; for(int i=0;i<NS2-1;i++)mac(&c,H[hA+NL*i+k],eb(s->e8[i])); w[k]=red(c);} for(int k=0;k<NL;k++){Ac c=A0; for(int i=0;i<NL;i++)mac(&c,w[i],s->t3[i+k]); *xa++=H[hA+k]; *xb++=red(c);}
 memcpy(xa,H+vY,128*6*TQ); memcpy(xb,H+vQ,128*6*TQ);}
static F linR(const F*H,const E*P,const SC*s){F v=fx(eg(P+100,0),fx(H[hU],H[hU+1])),t=F1,zb=fx(H[vZ+2],WF[BOFF>>7]);
#define AD(c,x) v=fx(v,fm(c,x))
 for(int j=0;j<K1;j++){AD(s->e1[j],fx(fm(WF[j],H[j]),fm(lf_cj[j],H[K1]))); t=fx(t,H[j]); for(int i=0;i<4;i++)AD(fm(s->e3[i],H[j]),eg(&rcE[j%SR][i],0));} AD(s->e0,t);
 for(int i=0;i<nS;i++)AD(s->e2[i],fx(fm(WF[BOFF+i],H[hB+i]),zb)); for(int i=0;i<100;i++)AD(s->e3[i],fx(H[hH+i],eg(P+i,0))); for(int i=0;i<nC;i++)AD(s->e4[i],H[hC+i]); AD(s->e5,H[hH]);AD(s->e6,H[hC]);
 for(int g=101;g<NG;g++)if(qi[g]>=0)AD(s->e7[qi[g]-hP],fx(H[qi[g]],eg(P+g,0))); for(int i=0;i<NS2-1;i++)for(int k=0;k<NL;k++)AD(fm(s->e8[i],s->l3[k]),H[hA+NL*(i+1)+k]);
 for(int I=0;I<DD;I++)AD(s->e9[I],H[vE+I]); for(int k=0;k<NP_;k++)AD(s->e10[k],H[vB+2*NP_+k]); return v;}
#define WE(o) ((const E*)(tw+(o)/8))
// column and message entries (depend on the node's coins)
static void cfold(const V*p0,const int st,int nl,const SC*s,E*B){for(int j=0;j<nl;j++){V a[16]; const V*p=p0+j; U_ for(int o=0;o<16;o++)a[o]=ZE; int q=0;
  for(;q+1<TQ;q+=2){V x=PB(p[q*st]),y=PB(p[(q+1)*st]); U_ for(int o=0;o<16;o++)a[o]=vx3(a[o],AF(x,s->Mc[q][o]),AF(y,s->Mc[q+1][o]));} if(q<TQ){V x=PB(p[q*st]); U_ for(int o=0;o<16;o++)a[o]=vx(a[o],AF(x,s->Mc[q][o]));}
  t8(a);t8(a+8); U_ for(int k=0;k<4;k++)B[4*j+k]=(E){PB(vx(a[2*k],a[2*k+1])),PB(vx(a[8+2*k],a[9+2*k]))};}}
#define HX(a) (E){PB(vx3(vx3(a[0],a[1],a[2]),vx3(a[3],a[4],a[5]),vx(a[6],a[7]))),PB(vx3(vx3(a[8],a[9],a[10]),vx3(a[11],a[12],a[13]),vx(a[14],a[15])))}
static void bside(const V*tw,const SC*s,E*B){cfold(tw+(O_L+32)/8,LL/8,WW/4,s,B);
 E l[NL+3]; for(int i=0;i<NL+3;i++)l[i]=eb(s->l1[i]);
 for(int I=0;I<DD;I++){V a[16]; const V*p=tw+(O_4+PX)/8+32*I; U_ for(int o=0;o<16;o++)a[o]=ZE; for(int k=0;k<32;k+=2){V x=PB(p[k]),y=PB(p[k+1]); U_ for(int o=0;o<16;o++)a[o]=vx3(a[o],AF(x,s->Mb[k][o]),AF(y,s->Mb[k+1][o]));}
  t8(a);t8(a+8); Ac c=A0; for(int k=0;k<3;k++)mac(&c,l[k],WE(O_4+PX)[(16+k)*DD+I]); for(int k=0;k<NL;k++)mac(&c,l[3+k],WE(O_2+PX)[k*DD+I]);
  B[A_I+I]=ex(red(c),(E){PB(vx3(vx3(a[0],a[1],a[2]),vx3(a[3],a[4],a[5]),vx(a[6],a[7]))),PB(vx3(vx3(a[8],a[9],a[10]),vx3(a[11],a[12],a[13]),vx(a[14],a[15])))});}}
// quadratic side: b cells (108x16), y, p1, p2, x -> P[NG], S[1600], ga, gb
static void qside(const E*b,const E*y,const E*p1,const E*p2,const E*x,E*P,E*S,E*ga,E*gb){static E c[320],u[8192];
 for(int i=0;i<320;i++)c[i]=ex3(ex3(b[i],b[i+320],b[i+640]),b[i+960],b[i+1280]);
 for(int X=0;X<5;X++)for(int z=0;z<64;z++){E d=ex(c[(X+4)%5*64+z],c[(X+1)%5*64+((z-1)&63)]); U_ for(int Y=0;Y<5;Y++){int k=(z+RHO[X+5*Y])&63; S[64*PIx(X,Y)+k]=em(ex(b[64*(X+5*Y)+z],d),sbE[k&15]);}}
 for(int i=0;i<100;i++){int w=i/4,o=i%4*16; const E*s0=S+64*w+o,*s1=S+64*(w/5*5+(w+1)%5)+o,*s2=S+64*(w/5*5+(w+2)%5)+o; Ac a=A0; for(int k=0;k<16;k++)mac(&a,s0[k],sbE[k]),mac(&a,ex(s1[k],sbE[k]),s2[k]); P[i]=ex(red(a),y[i]);}
 Ac a=A0; for(int k=0;k<128;k++)mac(&a,b[1600+k],pdE[k]); P[100]=red(a);
 for(int i=0;i<NU;i++){int v=uv[i]; if(v==NV-1)u[i]=uE[i]; else{E t=v<108?p1[v]:v<216?p2[v-108]:x[v-216]; u[i]=u1[i]?t:em(t,uE[i]);}}
 int f=0; for(int g=101;g<NG;g++){E t=E0; for(int i=fo[f];i<fo[f+1];i++)t=ex(t,u[fi[i]]); f++; if(gq[g+1]>gq[g]){a=A0; for(int k=gq[g];k<gq[g+1];k++){E r=E0,s=E0; for(int i=fo[f];i<fo[f+1];i++)r=ex(r,u[fi[i]]); for(int i=fo[f+1];i<fo[f+2];i++)s=ex(s,u[fi[i]]); f+=2; ga[k]=r;gb[k]=s; mac(&a,r,s);} t=ex(t,red(a));} P[g]=t;}}

static double tmr[16]; static double t0_;
#define LAP(i) {double t=now(); tmr[i]+=t-t0_; t0_=t;}
AI void sponge(const V*m,int nl,int tag,V*in,V*out,V*dg){V A[25]; U_ for(int i=0;i<25;i++)A[i]=ZE;
 for(;;m+=21,nl-=21,in+=25,out+=25){int last=nl<21; if(!last){U_ for(int i=0;i<21;i++)A[i]=vx(A[i],m[i]);} else{for(int i=0;i<nl;i++)A[i]=vx(A[i],m[i]); A[nl]=vx(A[nl],_mm512_set1_epi64(0x1f00|tag)); A[20]=vx(A[20],_mm512_set1_epi64(1ULL<<63));}
  U_ for(int i=0;i<25;i++)_mm512_stream_si512(in+i,A[i]); kp8(A,HR); U_ for(int i=0;i<25;i++)_mm512_stream_si512(out+i,A[i]); if(last)break;} U_ for(int i=0;i<4;i++)dg[i]=A[i]; if(MR&&tag>=T_ROOT)memcpy(dg,A,64*21);}
static SC pv; static E tA[N1+1024],tT[2048]; static u8*XH; static E RES[512];
// admission of 8 wires into group g; returns the mask of rejected ones
static int admit(int g,const u8**w){V*tw=TW+(size_t)g*WQP,*in=IN+(size_t)g*NCP*25,*out=OUT+(size_t)g*NCP*25; E*tb=TB+(size_t)g*TS; Coins*co=CO+8*g; int bad=0;
 for(int k=0;k<WQ;k+=8){V a[8]; U_ for(int i=0;i<8;i++)a[i]=VL(w[i]+8*k); t8(a); U_ for(int i=0;i<8;i++)tw[k+i]=a[i];}
 LAP(0) V d[21],rt[4*TQ+4],nd[4*AR],df=ZE; for(int i=0;i<8;i++)if(MR){u64 h[4]; lf_xh(w[i],(u8*)h); memcpy(XH+(8*g+i)*32,h,32); for(int k=0;k<4;k++)((u64*)(rt+k))[i]=h[k];} else if(!lf_coins(w[i],w[i]+O_S,co+i))bad|=1<<i; LAP(1) if(bad)return bad; // before the inversion that the eight share
 for(int k=1;k<5;k++){if(k==4)for(int q=0;q<TQ;q++){sponge(tw+(O_L+q*LL)/8,LL/8,T_LEAF,in+25*q*NBL,out+25*q*NBL,d); u32 p[8]; for(int i=0;i<8;i++)p[i]=co[i].pos[q]-q*SZ;
  for(int l=0;l<DEP;l++){u8 m[AR]={0},lt=0; for(int i=0;i<8;i++)m[p[i]%AR]|=1<<i,p[i]/=AR; const V*s=tw+O_P/8+4*(AR-1)*(q*DEP+l);
   for(int k=0;k<AR;k++){for(int i=0;i<4;i++)nd[4*k+i]=_mm512_mask_mov_epi64(_mm512_mask_mov_epi64(s[4*k+i],lt,s[4*k+i-4]),m[k],d[i]); lt|=m[k];} int c=C_N+q*DEP+l; sponge(nd,4*AR,T_NODE,in+25*c,out+25*c,l<DEP-1?d:rt+4*q+4*MR);}}
  int j=k&3,c=j==0?C_R:j==1?C_2:j==2?C_3:C_4; sponge(j==0?rt:tw+(j==1?O_2:j==2?O_3:O_4)/8,(j==0?L1:j==1?L2:j==2?L3:L4)/8,T_ROOT+j,in+25*c,out+25*c,d);
  if(!MR||j<3)for(int i=0;i<4;i++)df=_mm512_ternarylogic_epi64(df,d[i],tw[(MR?j==0?O_2:j==1?O_3:O_4:O_S+32*j)/8+i],0xf6);
  if(MR){if(j)df=_mm512_ternarylogic_epi64(df,d[4],_mm512_set1_epi64((1ULL<<(j==1?G2:j==2?G3:G4))-1),0xf8); for(int i=0;i<8;i++){if(j==0)for(int l=0;l<NL;l++)co[i].a[l]=eg((E*)d+l,i); if(j==1)co[i].tau=eg((E*)d,i); if(j==2)co[i].z=eg((E*)d,i);
   if(j==3)for(int q=0;q<TQ;q++){int o=2*DEP*q; co[i].pos[q]=q*SZ+(u32)((fu(eg((E*)(d+o/64),i))>>o%64)&(SZ-1));}}}}
 LAP(2) const E*m4=WE(O_4+PX); E*B=tb+oB,*P=tb+oP; qside(m4+16*TQ,m4+16*DD+TQ,m4+17*DD+TQ,m4+18*DD+TQ,WE(0),P,tb+oS,tb+oa,tb+ob); memcpy(B+A_Q,WE(O_3+PX),128*(K1+1)); B[A_1]=eb(F1); LAP(3)
 weights(co,eb(F1),1,&pv,tA,tT); bside(tw,&pv,B); Ac a=A0; for(int i=0;i<A_P;i++)mac(&a,tA[i],B[i]); for(int i=0;i<NG;i++)mac(&a,tT[i],P[i]); E r=RES[g]=ex(red(a),tA[A_1]); LAP(4)
 if(MR){E*H=HH,t=E0,tau=H[vZ+1]; for(int i=99;i>=0;i--)H[hH+i]=t=ex3(em(t,tau),P[i],i<4?RCi[i]:E0); H[hU]=em(t,iA); for(int c=0;c<nC;c++)H[hC+c]=E0; for(int k=101;k<NG;k++){H[hC+gco[k]]=ex(H[hC+gco[k]],em(in_[gst[k]],P[k])); if(qi[k]>=0)H[qi[k]]=P[k];}
  t=E0; for(int c=nC-1;c>=0;c--)H[hC+c]=t=ex(em(t,tau),H[hC+c]); H[hU+1]=em(t,iB); V*o=in+25*NCALL; memcpy(o,H,128*NH); o+=2*NH; u64 bb[2][8]={0};
  for(int q=0;q<TQ;q++){for(int k=0;k<4;k++,o+=8){U_ for(int i=0;i<8;i++)o[i]=VL(XT[co[i].pos[q]]+32*k); t8(o);} for(int i=0;i<8;i++)for(int l=0;l<DEP;l++){int k=q*DEP+l; bb[k/64][i]|=(u64)((co[i].pos[q]>>2*l&3)==3)<<k%64;}} memcpy(o,bb,128);
  for(int c=NCALL;c<64*CHO;c++){V A[25]; memcpy(A,in+25*c,1600); kp8(A,HR); memcpy(out+25*c,A,1600);} LAP(13)}
 return bad|_mm512_test_epi64_mask(_mm512_ternarylogic_epi64(df,r.l,r.h,0xfe),_mm512_set1_epi64(-1));}
AI E bitE(const V*p,int k){return (E){_mm512_and_si512(_mm512_srli_epi64(p[k/64],k%64),_mm512_set1_epi64(1)),ZE};}
static void build(int g,const F*gam,const SC*s){const V*tw=TW+(size_t)g*WQP,*in=IN+(size_t)g*NCP*25,*out=OUT+(size_t)g*NCP*25; E*tb=TB+(size_t)g*TS,*B=tb+oB,ga; for(int i=0;i<8;i++)ep(&ga,i,gam[8*g+i]);
 if(!MR)weights(CO+8*g,ga,0,s,tb,tb+oT); else{E*H=HH; const V*x=in+25*NCALL+2*NH; memcpy(H,in+25*NCALL,128*NH); memcpy(H+hA,out+25*(C_2-1),128*NL); E z=H[vZ]=*(E*)(out+25*(C_4-1)); H[vZ+1]=*(E*)(out+25*(C_3-1)); for(int k=0;k<7;k++)z=ex(em(z,z),z); H[vZ+2]=z;
  phiv(s,H); cfold(x,32,32,s,H+vE); for(int q=0;q<TQ;q++){V y[16]; for(int l=0;l<16;l++)y[l]=PB(x[32*q+l]); for(int k=1,m=0;k<7;k++){V a[16]; U_ for(int o=0;o<16;o++)a[o]=ZE; for(int l=0;4*l<1<<k;l++,m++){U_ for(int o=0;o<16;o++)a[o]=vx(a[o],AF(y[l],s->My[m][o]));} t8(a);t8(a+8); H[vY+6*q+k-1]=HX(a);
    E f; for(int i=0;i<8;i++)ep(&f,i,WF[((u16*)(x+32*q+(1<<k)/4))[4*i+(1<<k)%4]]); H[vQ+6*q+k-1]=em(f,eb(s->lam[q]));}}
  for(int k=0;k<NP_;k++)H[vB+k]=bitE(out+25*(NCALL-1),2*k),H[vB+NP_+k]=bitE(out+25*(NCALL-1),2*k+1),H[vB+2*NP_+k]=bitE(x+32*TQ,k);
  extra(H,tb+oP,s,tb,B+N1); tb[oT]=ga; tb[oT+1]=E0;}
 bside(tw,s,B); Ac d=A0; for(int k=0;k<TQ*DEP;k++){E n0=eb(s->nu[2*k]),n1=eb(s->nu[2*k+1]); const E*p=(const E*)(in+25*(C_N+k)),*o=(const E*)(out+25*(k%DEP?C_N+k-1:(k/DEP+1)*NBL-1));
  for(int j=0;j<AR;j++){Ac a=A0; mac(&a,p[2*j],n0);mac(&a,p[2*j+1],n1); B[A_P+AR*k+j]=red(a);} mac(&d,o[0],n0);mac(&d,o[1],n1);} B[A_D]=red(d);}
static SC sc; static E*PI_; // P at infinity, per pair
static void msg(const E*x,const E*y,E*pi,A3*m){A3 a=m[0],b=m[1],c=m[2]; Ac R=A0; if(MR)for(int i=0;i<NE;i++)mac(&R,ex(x[i],y[i]),ex(x[oB+i],y[oB+i])); else for(int i=0;i<N1;i++){E p=x[i],q=x[oB+i]; mc3(&a,p,q); mc3(&b,ex(p,y[i]),ex(q,y[oB+i]));}
 for(int Y=0;Y<5;Y++)for(int o=0;o<64;o+=16){static E d[5][16]; for(int X=0;X<5;X++)for(int k=0;k<16;k++){int i=oS+320*Y+64*X+o+k; d[X][k]=ex(x[i],y[i]);} for(int X=0;X<5;X++){Ac t=A0; for(int k=0;k<16;k++)mac(&t,d[(X+1)%5][k],d[(X+2)%5][k]); pi[20*Y+4*X+o/16]=red(t);}}
 if(MR){for(int g=0;g<NG;g++)if(g<100)mac(&R,pi[g],eb(sc.e3[g])); else if(g>100&&qi[g]>=0){Ac u=A0; for(int k=gq[g];k<gq[g+1];k++)mac(&u,ex(x[oa+k],y[oa+k]),ex(x[ob+k],y[ob+k])); mac(&R,red(u),eb(sc.e7[qi[g]-hP]));}
  E t=x[oT],dt=ex(t,y[oT]),p=x[oT+1]; pi[0]=red(R); mc3(&a,t,p); mc3(&b,dt,ex(p,y[oT+1])); mc3(&b,y[oT],pi[0]); mc3(&c,dt,pi[0]);} else
 for(int g=0;g<NG;g++){E t=x[oT+g],dt=ex(t,y[oT+g]),p=x[oP+g],dp=ex(p,y[oP+g]); mc3(&a,t,p); if(g>=100){if(g==100||gq[g]==gq[g+1]){mc3(&b,dt,dp); continue;} Ac u=A0; for(int k=gq[g];k<gq[g+1];k++)mac(&u,ex(x[oa+k],y[oa+k]),ex(x[ob+k],y[ob+k])); pi[g]=red(u);}
  mc3(&b,dt,dp); mc3(&b,y[oT+g],pi[g]); mc3(&c,dt,pi[g]);} m[0]=a;m[1]=b;m[2]=c;}
static void fold(E*x,const E*y,const E*pi,F r){E e=eb(r),e2=eb(fx(r,fs(r))); for(int i=0;i<(MR?oT+2:TS);i++)x[i]=ex(x[i],em(ex(x[i],y[i]),e)); if(MR)x[oT+1]=ex(x[oT+1],em(pi[0],e2)); else for(int g=0;g<NG;g++)if(g<100||(g>100&&gq[g]<gq[g+1]))x[oP+g]=ex(x[oP+g],em(pi[g],e2));}
static F cub(F t,F*m,F x){F m1=fx(t,fx(m[1],m[2])); return fx(m[0],fm(x,fx(m1,fm(x,fx(m[1],fm(x,m[2]))))));}
static int real; void pc_params(u32*); // records from real on are copies of the first
static void start(Tr*t,u8*rec){u32 h[80]={0x6263,LN,SR,HR,NC,NA,TQ,DEP,NL,G4,NCALL,NG,NQ,NU,WIRE,MR,real}; extern u8 lf_id[32]; pc_params(h+17); tr_pub(t,h,sizeof h); tr_pub(t,lf_id,32); tr_pub(t,rec,(size_t)real*O_2); for(int i=real;i<n;i++)memcpy(rec+(size_t)i*O_2,rec,O_2);}
#define BIT(c0,o) (((c0)+(o)/168)*1600+(o)%168*8)   // first bit of message byte o
static int um; static const F*ue,*urho; static F ua[2][5][100],*uo[2]; static u8 nf1[NCP]; // um: 0 dense, 1 no U, 2 U folded over calls
static void uf1(int o,int b,F w,const F*tb,int k){int id=tb==XP?0:tb==XP+64?1:tb==urho?2:tb==urho+64?3:tb==CB?4:-1; if(id>=0&&k==(id<4?64:16))ua[o][id][b/16]=fx(ua[o][id][b/16],w); else for(int i=0;i<k;i++)uo[o][b+i]=fx(uo[o][b+i],fm(w,tb[i]));}
static void ufo(F*u,F w,const F*tb,int k){if(um==1)return; if(k==128){ufo(u,w,tb,64);ufo(u+64,w,tb+64,64);return;} int o=u<Uin||u>=Uin+NCP*1600,p=u-(o?Uout:Uin),c=p/1600,b=p%1600; uf1(o,b,fm(w,ue[c]),tb,k); if(!o&&nf1[c])uf1(1,b,fm(w,ue[c-1]),tb,k);}
AI void p1(F*u,F w){if(um)ufo(u,w,XP,1); else *u=fx(*u,w);}
AI void pw(F*u,F w,const F*tb,int k){if(um){ufo(u,w,tb,k);return;} V a=_mm512_broadcast_i32x4(w); for(int i=0;i<k;i+=4)VS(u+i,vm(a,VL(tb+i)));}
AI void pa(F*u,F w,const F*tb,int k){if(um){ufo(u,w,tb,k);return;} V a=_mm512_broadcast_i32x4(w); for(int i=0;i<k;i+=4)VS(u+i,vx(VL(u+i),vm(a,VL(tb+i))));}
static void word(int c0,int i,F w){pw(Uin+BIT(c0,16*i),w,XP,64); pw(Uin+BIT(c0,16*i+8),w,XP+64,64);}
#define P2 (2*MR)
// views of stubless mode (MR): md=0 fold them out of S, md=1 add their weights times v[i] to U
static int vmd; AI void vw(F*v,int o,int off,F sc_,const F*tb,int k){if(vmd){F*u=(o?Uout:Uin)+off; if(k==1)p1(u,*v); else pa(u,fm(*v,sc_),tb,k);} else{F*u=(o?Sout:Sin)+off; *v=k==1?*u:fx(*v,fm(sc_,fdot(u,tb,k)));}}
static void views(int md,const SC*s,F*v){vmd=md; if(!md)memset(v,0,16*NW); int h=NCALL*1600,x=h+128*NH; static F t[256]; static LM q;
 for(int i=0;i<NH;i++)if(i>=hA&&i<hA+NL)vw(v+i,1,(C_2-1)*1600+128*(i-hA),F1,XP,128); else vw(v+i,0,h+128*i,F1,XP,128);
 vw(v+vZ,1,(C_4-1)*1600,F1,XP,128); vw(v+vZ+1,1,(C_3-1)*1600,F1,XP,128); for(int i=0;i<128;i++)t[i]=sk(7,XP[i]); vw(v+vZ+2,1,(C_4-1)*1600,F1,t,128);
 for(int j=0;j<K1;j++)vw(v+vL+j,0,h+128*j,F1,s->rho,128); lm_make(&q,s->rho); for(int i=0;i<256;i++)t[i]=lm_ap(&q,fm(XP[i/2],XP[(i+1)/2&127])); for(int c=0;c<128;c++)vw(v+vM+c,0,h+128*K1,F1,t+c,128);
 for(int j=0;j<TQ;j++){for(int I=0;I<128;I++)vw(v+vE+I,0,x+2048*j+16*I,s->lam[j],CB,16); for(int k=1;k<7;k++){for(int I=1;I<1<<k;I++)vw(v+vY+6*j+k-1,0,x+2048*j+16*I,s->e9[I+(1<<k)],CB,16); vw(v+vQ+6*j+k-1,0,x+2048*j+(16<<k),s->lam[j],CB,16);}}
 for(int k=0;k<NP_;k++)vw(v+vB+k,1,(NCALL-1)*1600+2*k,F1,0,1),vw(v+vB+NP_+k,1,(NCALL-1)*1600+2*k+1,F1,0,1),vw(v+vB+2*NP_+k,0,x+2048*TQ+k,F1,0,1);}
static int vix(int i){return i<16*KC?16*TQ+i:i<16*KC+100?16*DD+TQ+i-16*KC:17*DD+TQ+(i-16*KC-100)/KC*DD+(i-16*KC-100)%KC;}
// both sides: after val^, turn everything into <Uin,Sin>+<Uout,Sout>=v
static F mku(Tr*t,const SC*s,F*A,const F*T,const F*xs,const F*val,F*hv,F v){static E b[19*DD],x[NX],P[2048],S[1600],ga[2048],gb[2048]; static F al[19*DD],c[NVAL+32*NCALL+4*K1],lb[TQ][16]; memset(al,0,sizeof al);
 if(um<2){for(int i=0;i<NVAL;i++)b[vix(i)]=eb(val[i]); for(int i=0;i<NX;i++)x[i]=eb(xs[i]); qside(b+16*TQ,b+16*DD+TQ,b+17*DD+TQ,b+18*DD+TQ,x,P,S,ga,gb); if(!MR){v=fx(v,A[A_1]); for(int g=0;g<NG;g++)v=fx(v,fm(T[g],eg(P+g,0)));}
 else{if(fz(T[0]))t->bad=1; v=fx(fm(v,finv(T[0])),linR(hv,P,s)); for(int i=0;i<NW;i++)HH[i]=eb(hv[i]); extra(HH,P,s,tA,tT); for(int i=0;i<N1;i++)A[i]=eg(tA+i,0); for(int i=0;i<NX_;i++)v=fx(v,fm(eg(tA+N1+i,0),eg(tT+i,0)));}}
 int nv=NVAL+MR*NW,nc=nv+2*NCALL+21*(TQ+4)+5*TQ*DEP+10*TQ+24; if(um<2)tr_xof(t,0,c,nc); F*e=c+nv; if(abl&32)memset(e,0,16*(nc-nv)); if(abl&64)memset(c,0,16*nv); for(int i=0;i<NVAL;i++)al[vix(i)]=c[i],v=fx(v,fm(c[i],val[i]));
 for(int q=0;q<TQ;q++){for(int u=0;u<16;u++)lb[q][u]=fm(s->lam[q],CB[u]); if(um!=1)for(int j=0;j<WW;j++)if(um)pw(Uin+BIT(q*NBL,32+2*j),fm(A[j],s->lam[q]),CB,16); else pw(Uin+BIT(q*NBL,32+2*j),A[j],lb[q],16);}
 for(int k=0;k<TQ*DEP;k++)for(int j=0;j<2*AR;j++)word(C_N+k,j,fm(A[A_P+AR*k+j/2],s->nu[2*k+j%2]));
 for(int I=0;I<DD;I++){F a=A[A_I+I]; for(int l=0;l<NL;l++)word(C_2,P2+l*DD+I,fm(a,s->l2[l])); for(int k=0;k<3;k++)word(C_4,P2+(16+k)*DD+I,fx(fm(a,s->l1[k]),al[(16+k)*DD+I]));
  for(int u=0;u<16;u++){int i=16*I+u; F w=fm(a,CB[u]); word(C_4,P2+i,al[i]); pa(Uin+BIT(C_4,PX+16*i),w,s->rho,64); pa(Uin+BIT(C_4,PX+16*i+8),w,s->rho+64,64);}}
 for(int i=0;i<=K1;i++)word(C_3,P2+i,A[A_Q+i]); F*sr=e; for(int i=0;i<2*TQ;i++)word(C_R,P2+i,*e++); F*pr=e; if(MR)for(int i=0;i<8;i++){word(i<2?C_R:i<4?C_2:i<6?C_3:C_4,i&1,*e); if(i<2)v=fx(v,fm(*e,xs[NX+i])); e++;}
 for(int k=0;k<TQ*(DEP+1)+4;k++){int nd=k>=TQ&&k<TQ*(DEP+1),j=k-TQ*(DEP+1),L=k<TQ?LL:nd?32*AR:j==0?L1:j==1?L2:j==2?L3:L4,c0=k<TQ?k*NBL:nd?C_N+k-TQ:j==0?C_R:j==1?C_2:j==2?C_3:C_4,c1=c0+NBK(L)-1,tg=k<TQ?T_LEAF:nd?T_NODE:T_ROOT+j;
  for(int l=L%168/8;l<21;l++){u64 z=(l==L%168/8?0x1f00|tg:0)|(l==20?1ULL<<63:0); pw(Uin+c1*1600+64*l,*e,XP,64); v=fx(v,fm(*e++,uf(z)));}
  for(int i=c0;i<=c1;i++){pw(Uin+i*1600+1344,*e++,XP,128); pw(Uin+i*1600+1472,*e++,XP,128); nf1[i]=i>c0; if(i>c0&&!um)memcpy(Uout+(i-1)*1600,Uin+i*1600,25600);}
  if(!um)memset(Uout+c1*1600,0,25600); for(int h=0;h<2;h++){F w; if(j>=0&&MR)w=j<3?pr[2*j+2+h]:F0; else if(j>=0){w=*e++; v=fx(v,fm(w,xs[NX+2*j+h]));} else if(nd&&(k-TQ)%DEP==DEP-1)w=sr[(k-TQ)/DEP*2+h]; else w=fm(A[A_D],s->nu[2*(nd?k-TQ+1:k*DEP)+h]); pw(Uout+c1*1600+128*h,w,XP,128);}
  if(MR&&j>0){for(int i=0;i<(j==1?G2:j==2?G3:G4);i++)p1(Uout+c1*1600+256+i,fm(*e,XP[i])); e++;}}
 if(MR){views(1,s,c+NVAL); for(int i=0;i<NW;i++)v=fx(v,fm(c[NVAL+i],hv[i])); F*u=Uin+NCALL*1600+128*NH,*o=Uout+(NCALL-1)*1600; // X_0=1, X_(2^k)=omega_(pos>>k)
  for(int q=0;q<TQ;q++)for(int k=-1;k<7;k++,e++){pa(u+2048*q+(k<0?0:16<<k),*e,XP,16); v=fx(v,fm(*e,uf(k<0?1:q*SZ>>k))); for(int i=0;k>=0&&i+k<2*DEP;i++)p1(o+2*DEP*q+i+k,fm(*e,XP[i]));}}
 if(e-c>nc)abort(); return v;}
static void uz(){for(int q=0;q<TQ;q++)memset(Uin+BIT(q*NBL,0),0,4096); memset(Uin+BIT(C_2,L2-8),0,1024);memset(Uin+BIT(C_3,L3-8),0,1024);memset(Uin+BIT(C_4,L4-8),0,1024); memset(Uin+NCALL*1600,0,(NCP-NCALL)*25600);memset(Uout+NCALL*1600,0,(NCP-NCALL)*25600);}
static void xfold(const u8*rec,const F*eq,F*xs){V l[10],h[10],m[10]; for(int k=0;k<10;k++)l[k]=h[k]=m[k]=ZE; for(int i=0;i<n;i++){V e=_mm512_broadcast_i32x4(eq[i]); U_ for(int k=0;k<10-MR;k++){V x=MR&&k==8?VL(XH+32*i):VL(rec+(size_t)i*O_2+64*k); l[k]=vx(l[k],CL(x,e,0));h[k]=vx(h[k],CL(x,e,0x11));m[k]=vx3(m[k],CL(x,e,1),CL(x,e,0x10));}}
 for(int k=0;k<10;k++)VS(xs+4*k,vred(vx(l[k],_mm512_bslli_epi128(m[k],8)),vx(h[k],_mm512_bsrli_epi128(m[k],8))));}
static F hv[4*K1+2048],gam[NSC+4096],eq[4096],Ah[N1],Th[2048],val[NVAL],xs[NX+8],rcl[16]; static int cheat; static size_t sz[4];
static void coins(Tr*t){if(MR){tr_xof(t,4,(F*)&sc,NSC); if(!t->ver)eqt(sc.r0,LN,gam);} else{tr_xof(t,2,gam,NSC+n); memcpy(&sc,gam+n,16*NSC);} sc_mk(&sc);}
static size_t prove(u8*rec,u8*pf,size_t cap){Tr t; tr_init(&t,pf,cap,0); start(&t,rec); LAP(5) pc_commit(&t,IN); LAP(6) coins(&t); F v=F0,m[3]; if(!PI_)PI_=big((size_t)ng*NG*64+NG*128); static E y[8*K1+16384];
 for(int r=0;r<LN;r++){A3 a[3]; memset(a,0,sizeof a); int hf=ng>>(r+1); if(r<LN-3)for(int g=0;g<hf;g++){E*x=TB+(size_t)g*TS,*w=x+(size_t)hf*TS; if(!r){build(g,gam,&sc);build(g+hf,gam,&sc);LAP(7)} else{fold(x,x+(size_t)2*hf*TS,PI_+g*NG,rcl[r-1]);fold(w,w+(size_t)2*hf*TS,PI_+(g+hf)*NG,rcl[r-1]);} msg(x,w,PI_+g*NG,a); if(!r)LAP(8)}
  else{fold(TB,r==LN-3?TB+TS:y,PI_,rcl[r-1]); int k=1<<(LN-1-r); V ix=_mm512_add_epi64(_mm512_set_epi64(7,6,5,4,3,2,1,0),_mm512_set1_epi64(k)); for(int i=0;i<2*TS;i++){V q=((V*)TB)[i]; ((V*)y)[i]=_mm512_maskz_permutexvar_epi64((1<<k)-1,ix,q); ((V*)TB)[i]=_mm512_maskz_mov_epi64((1<<k)-1,q);} msg(TB,y,PI_,a);}
  for(int i=0;i<3;i++)m[i]=rd3(a[i]); tr_send(&t,m,3); rcl[r]=tr_ch(&t,3); v=cub(v,m,rcl[r]);}
 fold(TB,y,PI_,rcl[LN-1]); for(int i=0;i<N1;i++)Ah[i]=eg(TB+i,0); for(int g=0;g<NG;g++)Th[g]=eg(TB+oT+g,0); LAP(8)
 sb_fold(IN,OUT,rcl,Sin,Sout); LAP(9) for(int i=0;i<NVAL;i++){F a=F0; for(int h=0;h<2;h++){int b=BIT(C_4,PX+16*vix(i)+8*h); a=fx(a,fdot(Sin+b,XP+64*h,64)); if(b>=(C_4+1)*1600)a=fx(a,fdot(Sout+b-1600,XP+64*h,64));} val[i]=a;}
 if(MR)views(0,&sc,hv); if(cheat==1&&MR){Tr u=t; u.buf=malloc(1<<20); int a=abl; abl|=96; eqt(rcl,LN,eq); xfold(rec,eq,xs); uz(); F e=mku(&u,&sc,Ah,Th,xs,val,hv,v); e=fx(e,fx(fdot(Uin,Sin,NCP*1600),fdot(Uout,Sout,NCP*1600))); abl=a; if(!fz(sc.e3[0]))val[16*KC]=fx(val[16*KC],fm(e,finv(sc.e3[0])));}
 if(cheat==1&&!MR){F e=v; for(int i=0;i<N1;i++)e=fx(e,fm(Ah[i],eg(TB+oB+i,0))); for(int g=0;g<NG;g++)e=fx(e,fm(Th[g],eg(TB+oP+g,0))); if(!fz(Th[0]))val[16*KC]=fx(val[16*KC],fm(e,finv(Th[0])));} // adaptive: move the error of the sumcheck into val^
 tr_send(&t,val,NVAL); if(MR)tr_send(&t,hv,NW); eqt(rcl,LN,eq); xfold(rec,eq,xs); uz(); v=mku(&t,&sc,Ah,Th,xs,val,hv,v); sz[0]=t.n; LAP(10)
 static Wt w1,w2; extern int sb_s1; sb_s1=cheat==2; sb_prove(&t,IN,rcl,Sin,Sout,Uin,Uout,v,&w1,&w2); sz[1]=t.n; LAP(11) pc_open(&t,IN,&w1,&w2); sz[2]=t.n; LAP(12) return t.n;}
static double vt[6]; extern void(*sb_ufold)(const F*e,F*uin,F*uout);
static void hook(const F*e,F*ui,F*uu){um=2; ue=e;urho=sc.rho;uo[0]=ui;uo[1]=uu; memset(ui,0,25600);memset(uu,0,25600);memset(ua,0,sizeof ua); mku(0,&sc,Ah,Th,xs,val,hv,F0); um=0; for(int o=0;o<2;o++)for(int i=0;i<100;i++){pa(uo[o]+16*i,ua[o][4][i],CB,16); if(i%4==0)for(int d=0;d<4;d++)pa(uo[o]+16*i,ua[o][d][i],(d&2?sc.rho:XP)+64*(d&1),64);}}
static int verify(u8*rec,u8*pf,size_t len){Tr t; double a0=now(); if(real<1||real>n)return -1; tr_init(&t,pf,len,1); start(&t,rec); pc_vroot(&t); coins(&t); F v=F0,m[3]; for(int r=0;r<LN;r++){tr_send(&t,m,3); rcl[r]=tr_ch(&t,3); v=cub(v,m,rcl[r]);} if(t.bad)return -1; double a1=now();
 for(int i=0;i<n;i++)if(MR)lf_xh(rec+(size_t)i*O_2,XH+32*i); else if(!lf_coins(rec+(size_t)i*O_2,rec+(size_t)i*O_2+O_S,CO+i))return -2; double a2=now();
 eqt(rcl,LN,eq); static E A[N1],T[2048]; memset(A,0,sizeof A);memset(T,0,sizeof T); if(!MR)for(int g=0;g<ng;g++){E ga; for(int i=0;i<8;i++)ep(&ga,i,fm(eq[8*g+i],gam[8*g+i])); weights(CO+8*g,ga,0,&sc,tA,tT); for(int i=0;i<N1;i++)A[i]=ex(A[i],tA[i]); for(int i=0;i<NG;i++)T[i]=ex(T[i],tT[i]);}
 for(int i=0;i<N1;i++)Ah[i]=eh(A[i]); for(int i=0;i<NG;i++)Th[i]=eh(T[i]); if(MR){Th[0]=F1; for(int i=0;i<LN;i++)Th[0]=fm(Th[0],fx(F1,fx(sc.r0[i],rcl[i])));} xfold(rec,eq,xs); double a3=now(); tr_send(&t,val,NVAL); if(MR)tr_send(&t,hv,NW); um=1,sb_ufold=hook; v=mku(&t,&sc,Ah,Th,xs,val,hv,v); um=0; double a4=now();
 static Wt w1,w2; static F s1[1600],s2[1600]; if(t.bad||!sb_verify(&t,rcl,Uin,Uout,v,&w1,s1,&w2,s2))return -3; double a5=now(); if(!pc_verify(&t,&w1,s1,&w2,s2))return -4; double a6=now();
 vt[0]=a1-a0;vt[1]=a2-a1;vt[2]=a3-a2;vt[3]=a4-a3;vt[4]=a5-a4;vt[5]=a6-a5; return !t.bad&&t.n==len?1:-5;}

static u64 rs=88172645463325252ULL; static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x2545F4914F6CDD1DULL;}
static u8*W_,*REC,*PF; static size_t PL; static int nrej,nsub,force; static const u8*WP_[4096];
// refused proofs are dropped, and the batch is padded with copies of its first proof; force (tests only) keeps them
static void ingest(){nrej=0; t0_=now(); u8 sd[32]; for(int i=0;i<4;i++)_rdrand64_step((unsigned long long*)sd+i); int a=abl; abl=0; b3(&pv,16*NSC,sd,32); sc_mk(&pv); int next=0; real=0;
 for(int g=0;g<ng;g++){const u8**w=WP_+8*g; int open=255,pad=0; while(open){for(int i=0;i<8;i++)if(open>>i&1){if(next<nsub)w[i]=W_+(size_t)next++*WIRE; else pad|=1<<i;}
   if(pad){int j=0; for(int i=0;i<8;i++)if(!(pad>>i&1))w[j++]=w[i]; if(!j&&!g)puts("nothing to batch"),exit(8); pad=255<<j&255; for(int i=j;i<8;i++)w[i]=WP_[0];}
   open=admit(g,w); nrej+=__builtin_popcount(open&~pad); if(force)open=0;} real+=8-__builtin_popcount(pad);}
 abl=a; for(int i=0;i<real;i++)memcpy(REC+(size_t)i*O_2,WP_[i],O_2); _mm_sfence(); LAP(0)}
static void redo(int cl,int c){u64 s[25]; V*in=IN+((size_t)(cl>>3)*NCP+c)*25,*o=OUT+((size_t)(cl>>3)*NCP+c)*25; for(int i=0;i<25;i++)s[i]=((u64*)(in+i))[cl&7]; kp(s,HR); for(int i=0;i<25;i++)((u64*)(o+i))[cl&7]=s[i];}
static int cmpd(const void*a,const void*b){double x=*(double*)a,y=*(double*)b; return x<y?-1:x>y;}
static double wall(){struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec*1e3+t.tv_nsec*1e-6;}
// SUB=m reads m submissions, and SPOIL=k flips a bit in the last path of every k-th
// node p LN wires reps [out] | node v LN out | node t LN wires k | node c LN wires bad mask... (one bad message forced in, the checks in mask removed)
int main(int c,char**v){int md=v[1][0]; double su=wall(); nd_init(atoi(v[2])); XH=big(32*n+64); REC=big((size_t)n*O_2+64); PF=big(16<<20); char fn[256];
 if(md=='v'){sprintf(fn,"%s.rec",v[3]); FILE*f=fopen(fn,"rb"); real=fread(REC,O_2,n,f); if(ftell(f)!=(long)real*O_2||fgetc(f)!=EOF)real=0; // more than n records, or part of one
  sprintf(fn,"%s.pi",v[3]); f=fopen(fn,"rb"); PL=fread(PF,1,16<<20,f); double b=1e9,bt[6]; int r; for(int k=0;k<7;k++){double a=now(); r=verify(REC,PF,PL); a=now()-a; if(a<b)b=a,memcpy(bt,vt,48);}
  printf("VERIFY n=%d ok=%d x %d B stub %d B pi %zu B (%.0f per msg) | %.2f ms = %.1f us/msg: absorb %.2f coins %.2f weights %.2f U %.2f layers %.2f pcs %.2f ms\n",n,r,O_S,O_2-O_S,PL,(double)PL/n,b,b*1e3/n,bt[0],bt[1],bt[2],bt[3],bt[4],bt[5]); return r!=1;}
 nsub=getenv("SUB")?atoi(getenv("SUB")):n; nd_palloc(); su=wall()-su; W_=big((size_t)nsub*WIRE+4096); FILE*f=fopen(v[3],"rb"); if(fread(W_,WIRE,nsub,f)!=nsub){puts("short file");return 9;}
 if(getenv("SPOIL"))for(int i=0;i<nsub;i+=atoi(getenv("SPOIL")))W_[(size_t)(i+1)*WIRE-1]^=1;
 if(md=='p'){int reps=atoi(v[4]); double tot[64],b=1e18,bt[16]; for(int k=0;k<reps;k++){memset(tmr,0,sizeof tmr); double a=wall(); ingest(); PL=prove(REC,PF,16<<20); tot[k]=wall()-a; if(tot[k]<b)b=tot[k],memcpy(bt,tmr,sizeof tmr);} qsort(tot,reps,8,cmpd);
  printf("PROVE MR=%d n=%d SR=%d HR=%d NC=%d calls %d/%d wire %d B rejected %d groups %d prods %d terms %d/%d | ms/msg best %.3f median %.3f | us/msg:",MR,n,SR,HR,NC,NCALL,NCP,WIRE,nrej,NG,NQ,NU,fo[nf],b/n,tot[reps/2]/n);
  const char*nm[14]={"read","coins","hash","quad","adm","absorb","commit","tables","roundsA","fold","U","layers","open","hints"}; for(int i=0;i<14;i++)printf(" %s %.1f",nm[i],bt[i]*1e3/n); struct rusage ru; getrusage(RUSAGE_SELF,&ru); printf(" | pi %zu = A %zu + B %zu + pcs %zu | start-up %.2f s, memory %.2f GB\n",PL,sz[0],sz[1]-sz[0],sz[2]-sz[1],su/1e3,ru.ru_maxrss*1.024e-6);
  if(c>5){sprintf(fn,"%s.rec",v[5]); f=fopen(fn,"wb"); fwrite(REC,O_2,real,f); fclose(f); sprintf(fn,"%s.pi",v[5]); f=fopen(fn,"wb"); fwrite(PF,1,PL,f); fclose(f);} else printf("verify %d\n",verify(REC,PF,PL)); return 0;}
 if(md=='c'){force=1; int cl=rn()%n; f=fopen(v[4],"rb"); if(fread(W_+(size_t)cl*WIRE,WIRE,1,f)!=1)return 9; printf("%s:",v[4]); for(int k=5;k<c;k++)for(cheat=0;cheat<3+MR;cheat++){abl=atoi(v[k]); ingest(); if(cheat==3){E*u=(E*)(IN+((size_t)(cl>>3)*NCP+NCALL)*25)+hU; *u=ex(*u,RES[cl>>3]);} PL=prove(REC,PF,16<<20); printf(" [%d %d: %d %d]",abl,cheat,nrej,verify(REC,PF,PL));} puts(""); return 0;}
 int K=atoi(v[4]),acc=0,tot=0,ag=0; ingest(); PL=prove(REC,PF,16<<20); printf("honest: rejected %d verify %d\n",nrej,verify(REC,PF,PL));
 for(int k=0;k<8*K;k++){size_t i=k%4==0?rn()%sz[0]:k%4==1?sz[0]+rn()%(sz[1]-sz[0]):k%4==2?sz[1]+rn()%(sz[2]-sz[1]):rn()%600; u8 b=1<<rn()%8; PF[i]^=b; acc+=verify(REC,PF,PL)==1; PF[i]^=b;} printf("pi flips accepted %d/%d\n",acc,8*K);
 acc=0; for(int k=0;k<K;k++){size_t i=rn()%((size_t)n*O_2); REC[i]^=4; acc+=verify(REC,PF,PL)==1; REC[i]^=4;} printf("record flips accepted %d/%d; truncated %d extended %d\n",acc,K,verify(REC,PF,PL-1),verify(REC,PF,PL+1));
 acc=0; for(int k=0;k<8*K;k++){int g=rn()%ng,i=rn()%8; size_t o=(size_t)(8*g+i)*WIRE+rn()%WIRE; W_[o]^=16; int m=admit(g,WP_+8*g); acc+=!(m>>i&1); ag+=m!=1<<i; W_[o]^=16;} printf("wire flips admitted %d/%d (others disturbed %d)\n",acc,8*K,ag-acc);
 acc=0; for(int k=0;k<K;k++){int d=1+rn()%(n-1),cnt=0; static size_t o[4096]; for(int i=0;i<n;i++)if(rn()%(n-i)<d-cnt)W_[o[cnt++]=(size_t)i*WIRE+rn()%WIRE]^=2; ingest(); PL=prove(REC,PF,16<<20); acc+=real==n-d&&verify(REC,PF,PL)==1; while(cnt)W_[o[--cnt]]^=2;} printf("random subsets spoiled, dropped and padded: valid batches %d/%d\n",acc,K); force=1;
 // body changed, node re-run as honestly as possible (hashes recomputed from the changed wire, stubs kept)
 acc=0; for(int k=0;k<K;k++){size_t o=(size_t)(rn()%n)*WIRE+O_2+rn()%(WIRE-O_2); W_[o]^=16; cheat=k%3; ingest(); PL=prove(REC,PF,16<<20); acc+=verify(REC,PF,PL)==1; W_[o]^=16;} printf("changed bodies forced in, accepted %d/%d\n",acc,K);
 // one committed input bit changed (rate, padding, capacity; output recomputed or not)
 acc=0; int dead=0; for(int k=0;k<2*K;k++){ingest(); int cl=rn()%n,cc=k%8==7||(MR&&k%8==3)?NCALL+rn()%(NCP-NCALL):k%8==6?C_N+rn()%(C_2-C_N):rn()%NCALL,l=k%4==1?20+rn()%5:rn()%25; ((u64*)(IN+((size_t)(cl>>3)*NCP+cc)*25+l))[cl&7]^=1ULL<<rn()%64; if(k%8!=5)redo(cl,cc); cheat=k/8%3; PL=prove(REC,PF,16<<20); int r=verify(REC,PF,PL)==1,hk=25*(cc-NCALL)+l; if(cc>=NCALL&&!(MR&&(hk<2*hA||(hk>=2*(hA+NL)&&hk<2*NH)||(hk>=2*NH&&hk<2*NH+32*TQ&&(hk-2*NH)%32<DD/4)||hk==2*NH+32*TQ))){dead+=r; memset(IN+((size_t)(cl>>3)*NCP+cc)*25,0,1600); redo(cl,cc);} else acc+=r,tot++;} printf("input-bit changes accepted %d/%d (dead calls free: %d)\n",acc,tot,dead);
 cheat=0; ingest(); PL=prove(REC,PF,16<<20); printf("honest again %d\n",verify(REC,PF,PL));}
