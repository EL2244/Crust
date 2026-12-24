// layers_test LN reps K: layers on a random table (HIDDEN: hidden messages checked in clear); K>0 runs flips, faults and lies
// The 'min ms' line gives each stage's least time over the repetitions; the named times are those of the fastest repetition.
// fold: combining the wallets; csum: the sumcheck over calls; wit: unused;
// skip: the univariate skip; gfold: evaluation at its challenge, with the next round; tail: the later rounds; small: the rest.
#include "params.h"
#ifndef CHL
#define CHL ((NCALL+63)/64)
#endif
extern double sb_tm[12]; extern int sb_fl,sb_chl,sb_chs,sb_why; extern size_t sb_fo; extern u8 sb_fbit; extern void(*sb_hook)(V*);
static u64 rs=88172645463325252ULL; static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x2545F4914F6CDD1DULL;}
static void eqt(const F*r,int n,F*o){o[0]=F1; for(int t=0;t<n;t++)for(int i=(1<<t)-1;i>=0;i--){F x=fm(o[i],r[t]); o[2*i]=fx(o[i],x); o[2*i+1]=x;}}
#ifndef HIDDEN
static int LN; static size_t ng,NT=CH*64*1600; static V*IN,*OUT; static F*S[2],*U0[2],*U[2],rcl[24],v,s1[1600],s2[1600]; static Wt w1,w2,x1,x2; static u8*pf; static size_t np; static double vt;
#else
extern F sb_U[2][1600],sb_v[2],mock_hs; extern long mock_calls,mock_n; void mock_reset(); static F ph; static int LN; static size_t ng,NT=CH*64*1600; static V*IN,*OUT; static F*S[2],*U0[2],*U[2],rcl[24],v,s1[1600],s2[1600]; static Wt w1,w2,x1,x2; static u8*pf; static size_t np; static double vt;
#endif
static int naive(const Wt*w,const F*s){static F y[1600]; F*e=malloc(16<<(LN-3+LCP)); eqt(w->r,LN-3+LCP,e); memset(y,0,sizeof y);
#ifndef HIDDEN
 for(size_t g=0;g<ng;g++)for(int k=0;k<8;k++){int c=g%(CH*64); if(w==&x2&&c>=64*CHL)continue; F x=fm(e[((g/(CH*64))<<LCP)+(c>>6)],w->in[(c&63)*8+k]); for(int l=0;l<25;l++)for(u64 b=((u64*)(IN+g*25+l))[k];b;b&=b-1)y[64*l+__builtin_ctzll(b)]=fx(y[64*l+__builtin_ctzll(b)],x);} free(e); return !memcmp(y,s,25600);}
static void prove(F dv){Tr t; tr_init(&t,pf,1<<20,0); sb_fold(IN,OUT,rcl,S[0],S[1]); v=fx(dv,fx(fdot(S[0],U0[0],NT),fdot(S[1],U0[1],CHL*64*1600))); for(int k=0;k<2;k++)memcpy(U[k],U0[k],16*NT); sb_prove(&t,IN,rcl,S[0],S[1],U[0],U[1],v,&w1,&w2); np=t.n;}
static int ver(int full){Tr t; tr_init(&t,pf,np,1); double t0=now(); sb_why=99; int r=sb_verify(&t,rcl,U0[0],U0[1],v,&x1,s1,&x2,s2); vt=now()-t0; if(!r)return 0; if(t.n!=np)return 0; if(full&&!(naive(&x1,s1)&&naive(&x2,s2)))return -1; return 1;}
#else
 for(size_t g=0;g<ng;g++)for(int k=0;k<8;k++){int c=g%(CH*64); if(w==&x2&&c>=64*CHL)continue; F x=fm(e[((g/(CH*64))<<LCP)+(c>>6)],w->in[(c&63)*8+k]); for(int l=0;l<25;l++)for(u64 b=((u64*)(IN+g*25+l))[k];b;b&=b-1)y[64*l+__builtin_ctzll(b)]=fx(y[64*l+__builtin_ctzll(b)],x);} free(e); return fe(fdot(y,sb_U[w==&x2],1600),sb_v[w==&x2]);}
static void prove(F dv){Tr t; mock_reset(); tr_init(&t,pf,1<<20,0); sb_fold(IN,OUT,rcl,S[0],S[1]); v=fx(dv,fx(fdot(S[0],U0[0],NT),fdot(S[1],U0[1],CHL*64*1600))); for(int k=0;k<2;k++)memcpy(U[k],U0[k],16*NT); sb_prove(&t,IN,rcl,S[0],S[1],U[0],U[1],v,&w1,&w2); np=t.n; ph=mock_hs;}
static int ver(int full){Tr t; mock_reset(); tr_init(&t,pf,np,1); double t0=now(); sb_why=99; int r=sb_verify(&t,rcl,U0[0],U0[1],v,&x1,s1,&x2,s2); vt=now()-t0; if(!r)return 0; if(t.n!=np)return 0; if(full&&!(naive(&x1,s1)&&naive(&x2,s2)))return -1; return 1;}
#endif
static u64 LB[25]; static size_t fg; static int fk; static void hook(V*B){for(int l=0;l<25;l++)for(int z=0;z<64;z++){u8*p=(u8*)(B+fg*25+l)+(z^7); *p=(*p&~(1<<fk))|(LB[l]>>z&1)<<fk;}}
int main(int c,char**a){LN=atoi(a[1]); int reps=atoi(a[2]),neg=atoi(a[3]); f_init(); sb_init(LN); ng=(size_t)CH*64<<(LN-3); IN=big(ng*1600+65536);OUT=big(ng*1600+65536); pf=big(1<<20);
 for(int k=0;k<2;k++){S[k]=big(16*NT);U[k]=big(16*NT);U0[k]=big(16*NT+4096); for(size_t i=0;i<2*NT;i++)((u64*)U0[k])[i]=rn();} for(size_t i=0;i<ng*200;i++)((u64*)IN)[i]=rn(); for(int i=0;i<48;i++)((u64*)rcl)[i]=rn();
 memcpy(OUT,IN,ng*1600); for(size_t g=0;g<ng;g++)kp8(OUT+25*g,HR);
 double mn[12],b[12],bt=1e9,sm=0; for(int r=0;r<reps;r++){memset(sb_tm,0,96); prove(F0); double s=0; for(int i=0;i<12;i++)s+=sb_tm[i]; sm+=s; if(s<bt){bt=s;memcpy(b,sb_tm,96);} for(int i=0;i<12;i++)if(!r||sb_tm[i]<mn[i])mn[i]=sb_tm[i];} printf("min ms:"); for(int i=0;i<12;i++)printf(" %.1f",mn[i]); puts("");
 int ok=ver(LN<=8); {double q=1e9; for(int i=0;i<5;i++){ver(0); if(vt<q)q=vt;} vt=q;} double f=1e6/(ng*8); printf("LN %d HR %d CH %d ok %d same w %d | best %.1f mean %.1f ms, ns/call %.0f: fold %.0f csum %.0f wit %.0f skip %.0f gfold %.0f tail %.0f small %.0f | %zu B, V %.2f ms\n",LN,HR,CH,ok,!memcmp(&w1,&x1,sizeof w1)&&!memcmp(&w2,&x2,sizeof w2),bt,sm/reps,bt*f,b[9]*f,b[10]*f,b[0]*f,(b[1]+b[4])*f,b[2]*f,b[3]*f,(b[5]+b[6]+b[7]+b[8])*f,np,vt);
#ifndef HIDDEN
 if(!neg)return 0; {F*e=malloc(16<<LN); eqt(rcl,LN,e); sb_fold(IN,OUT,rcl,S[0],S[1]); int bad=0; for(int k=0;k<400;k++){size_t i=rn()%(k&1?CHL*102400:NT); F y=F0; for(int cl=0;cl<1<<LN;cl++)if(((u64*)((k&1?OUT:IN)+(cl>>3)*CH*1600+i/64))[cl&7]>>(i&63)&1)y=fx(y,e[cl]); bad+=!fe(y,S[k&1][i]);} printf("fold mismatches %d/400\n",bad);}
#else
 printf("same terms %d, hidden calls %ld, bytes with 64 B digests %ld\n",fe(ph,mock_hs),mock_calls,np-mock_n); if(!neg)return 0; {F*e=malloc(16<<LN); eqt(rcl,LN,e); sb_fold(IN,OUT,rcl,S[0],S[1]); int bad=0; for(int k=0;k<400;k++){size_t i=rn()%(k&1?CHL*102400:NT); F y=F0; for(int cl=0;cl<1<<LN;cl++)if(((u64*)((k&1?OUT:IN)+(cl>>3)*CH*1600+i/64))[cl&7]>>(i&63)&1)y=fx(y,e[cl]); bad+=!fe(y,S[k&1][i]);} printf("fold mismatches %d/400\n",bad);}
#endif
 int acc=0,n=0; prove(F0); for(int k=0;k<neg*8;k++){size_t i=rn()%np; u8 m=1<<rn()%8; pf[i]^=m; acc+=ver(1)==1;n++; pf[i]^=m;} printf("proof flips %d/%d\n",acc,n);
 acc=n=0; for(int k=0;k<neg;k++){size_t i; do i=rn()%(ng*200); while(i/200%(CH*64)>=CHL*64); u64 m=1ULL<<(rn()&63); ((u64*)OUT)[i]^=m; prove(F0); acc+=ver(1)==1;n++; ((u64*)OUT)[i]^=m;} printf("false Out bits %d/%d\n",acc,n);
 acc=n=0; int ex=0; for(int k=0;k<neg;k++){sb_fl=rn()%HR; do fg=rn()%ng; while(fg%(CH*64)>=CHL*64); fk=rn()&7; int la=rn()%25,z=rn()&63; u64 A[25],O[25]; for(int l=0;l<25;l++)A[l]=((u64*)(IN+fg*25+l))[fk],O[l]=((u64*)(OUT+fg*25+l))[fk];
  for(int r=0;r<HR;r++){u64 C[5]; for(int x=0;x<5;x++)C[x]=A[x]^A[x+5]^A[x+10]^A[x+15]^A[x+20]; for(int x=0;x<5;x++)for(int y=0;y<5;y++)LB[PIx(x,y)]=rol(A[x+5*y]^C[(x+4)%5]^rol(C[(x+1)%5],1),RHO[x+5*y]); if(r==sb_fl)LB[la]^=1ULL<<z; for(int i=0;i<25;i++)A[i]=LB[i]^(~LB[i/5*5+(i+1)%5]&LB[i/5*5+(i+2)%5]); A[0]^=RC[24-HR+r];}
  for(int l=0;l<25;l++)((u64*)(OUT+fg*25+l))[fk]=A[l]; sb_fo=((fg/(CH*64)*CHL*64+fg%(CH*64))*25+la)*64+(z^7); sb_fbit=1<<fk; sb_hook=hook; prove(F0); int r=ver(1); acc+=r==1;n++; ex+=r==-1?sb_fl==0:sb_why==sb_fl-1; sb_hook=0; sb_fl=-1; for(int l=0;l<25;l++)((u64*)(OUT+fg*25+l))[fk]=O[l];} printf("mid-layer faults %d/%d (caught one layer below or by the input oracle: %d)\n",acc,n,ex);
 acc=n=0; for(sb_chs=1;sb_chs<7;sb_chs++)for(sb_chl=1;sb_chl<HR;sb_chl+=5){prove(F0); acc+=ver(1)==1;n++;} printf("stage lies %d/%d\n",acc,n);
#ifndef HIDDEN
 acc=n=ex=0; sb_chs=7; for(sb_chl=-2;sb_chl<HR;sb_chl++){prove(F1); int r=ver(1); acc+=r==1;n++; ex+=sb_chl==-2?r==-1:sb_why==(sb_chl<0?0:sb_chl);} printf("adaptive patching of a false v %d/%d (caught where it stops; fully patched only by the In oracle: %d)\n",acc,n,ex); sb_chs=0;sb_chl=-1; prove(F0); printf("honest %d\n",ver(1));}
#else
 acc=n=ex=0; sb_chs=7; for(sb_chl=-2;sb_chl<HR;sb_chl++){prove(F1); int r=ver(1); acc+=r==1;n++; ex+=sb_chl==-2?r==-1:sb_why==(sb_chl<0?0:sb_chl);} printf("adaptive patching of a false v %d/%d (caught where it stops; fully patched only by the In oracle: %d)\n",acc,n,ex); sb_chs=0;sb_chl=-1; {extern int end_lie; acc=n=0; for(end_lie=0;end_lie<126;end_lie+=end_lie<119?7:1){prove(F0); acc+=ver(1)==1;n++;} end_lie=-1; printf("ending lies %d/%d\n",acc,n);} prove(F0); printf("honest %d\n",ver(1));}
#endif
