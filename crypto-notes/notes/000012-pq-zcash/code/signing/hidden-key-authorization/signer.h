/* signer, two-run gate, the validator's check and the residue */
#include "primitives.h"
typedef struct{u32 iv0[8];u32 c[TAU][LB/4];E R,a1,a0m;u8 dl[16];u32 c1,c2;u32 path[TAU][8][NDW];u32 com[TAU][8];}Sig;
#define SIGB (32+NC-PAD*TAU+(TAU-1)*LB+48+TAU+2+2+TAU*(32*NDW+32))
static E M[2*NC+32+XR]; /* rows: NC of s, NC of t, 16 of m, 16 of mu, XR key bytes; byte j = lane j */
static u32 W[9][LB/4]; static u32 lf[16*LC],cb[16]; static ch C; static E co[(NB+3)&~3];
static void leaf(const u32*iv,const u32*sd,int j,int x,const u32*hc){
 if(hc)cp(cb+8*(x&1),hc,32);else{u32 b[16];zr(b,64);cp(b,sd,4*NDW);for(int k=0;k<LC;k++)cmp(iv,b,j<<16|x<<4|k,2,lf+16*k);
  for(int i=0;i<8;i++)cb[8*(x&1)+i]=lf[i];if(PAD)lf[8+118]&=255;if(!SKX(j,x))xw(W[8],lf+8,LB/4);}
 if(x&1)cmp(C.st,cb,C.n++,1,C.st);
 if(x<255)xw(W[__builtin_ctz(x+1)],W[8],LB/4);}
static void node(const u32*iv,const u32*sd,int j,int id,u32*o){u32 b[16],t[16];for(int i=0;i<16;i++)b[i]=i<NDW?sd[i]:0;cmp(iv,b,j<<16|id,3,t);for(int i=0;i<2*NDW;i++)o[i]=t[i];}
static void walk(const u32*iv,const u32*sd,int j,int id,int lv,const Sig*v){
 if(lv==8){leaf(iv,sd,j,id&255,sd?0:v->com[j]);return;}
 u32 o[2*NDW];if(sd){node(iv,sd,j,id,o);if(!SKH(j,lv))walk(iv,o,j,2*id,lv+1,0);walk(iv,o+NDW,j,2*id+1,lv+1,0);}
 else{int b=v->dl[j]>>(7-lv)&1;walk(iv,b?v->path[j][lv]:0,j,2*id,lv+1,v);walk(iv,b?0:v->path[j][lv],j,2*id+1,lv+1,v);}}
static void merge(int j){u8*s=(u8*)lf,*tl=s+NC;for(int i=7;i>=0;i--){u8*U=(u8*)W[i];lin(U,0,s,tl,0,0);
#define H(r,x) M[r].b[j]=xt(M[r].b[j])^(x)
 for(int r=0;r<NC;r++)H(r,s[r]);for(int r=0;r<NC-NL;r++)H(NC+r,U[KB+r]);for(int r=0;r<NL;r++)H(2*NC-NL+r,tl[r]);for(int r=0;r<32;r++)H(2*NC+r,U[NC+r]);for(int r=0;r<XR;r++)H(2*NC+32+r,U[16+r]);}}
static E Gh(const u8*U){E r,b;cp(&r,U+NC+16,16);for(int k=0;k<NB;k++){zr(&b,16);cp(&b,U+16*k,k<NB-1?16:NC%16);r=ea(r,em(co[k],b));}return r;}
static E Gl(int j){u8*U=(u8*)lf;for(int r=0;r<16;r++)U[r]=M[KS+r].b[j];for(int r=0;r<XR;r++)U[16+r]=M[2*NC+32+r].b[j];for(int r=0;r<NC-NL;r++)U[KB+r]=M[NC+r].b[j];for(int r=0;r<32;r++)U[NC+r]=M[2*NC+r].b[j];return Gh(U);}
static E pku(void){E r={{0,0,0,0}};for(int p=15;p>=0;p--){mz(&r);r=ea(r,M[2*NC+p]);}return r;}
static void start(const u32*iv,const u32*msg){zr(M,sizeof M);zr(&C,sizeof C);cp(cb,iv,32);cp(cb+8,msg,32);absorb(&C,cb,64);}
static u32 PAR[16],FW[8];static void mkpar(void){u32 b[16]={KB,NC-PAD,TAU,8,NDW,8,16,BC,M1,M2,2,1};cmp(IV,b,0,12,PAR);}
static u32 IVV[16];static void mkiv(const u32*i,const u32*m){u32 b[16];cp(b,m,32);cp(b+8,i,32);mkpar();cmp(PAR,b,0,10,IVV);}
static u32 Uw[LB/4];static u8 sv[NC+NL];static u32 RHO[12]; /* device randomness, 32 B, then zeros */
/* dummy: keyless run on the zero witness. skip: start value of the last counter (tests only) */
static void sign(const u32*seed,const u8*key,const u8*pid,E gam,const u32*msg,Sig*g,int dummy,u32 skip){
 u32 b[16],k[16],o[16];u8*U=(u8*)Uw,y[32];if(dummy){zr(U,LB);zr(y,32);}else{cp(U,key,KB);lin(U,1,sv,sv+NC,pid,y);}cp(b,msg,32);kap((u8*)(b+8),pid,y);cmp(seed,b,0,4,k);cp(b,&gam,16);cp(b+4,RHO,48);cmp(k,b,1,4,k);mkpar();cp(b,PAR,32);cp(b+8,FW,32);cmp(k,b,2,4,k);cp(g->iv0,IV0(k+8),32);mkiv(g->iv0,msg);
 start(IVV,msg);zr(b,64);
 for(int j=0;j<TAU;j++){zr(W,sizeof W);cmp(k,b,j,5,o);walk(IVV,o,j,1,0,0);for(int i=7;i>=0;i--)xw(W[i],W[i+1],LB/4);
  if(!j)cp(U+NC,W[8]+NC/4,32);xw(W[8],Uw,LB/4);cp(g->c[j],W[8],LB);if(HASHC)absorb(&C,W[8],LB);merge(j);}
 g->c1=grind(&C,M1,6,o,0,0);cp(C.st,o,32);xof(o,7,co,(NB+3)/4);g->R=Gh(U);absorb(&C,&g->R,16);
 E*P=(E*)W;for(int j=0;j<TAU;j++)P[j]=Gl(j);absorb(&C,P,16*TAU);xof(o,8,co,(NG+3)/4);
 E a0=ea(pku(),gam),a1;cp(&a1,U+NC,16);if(dummy){xof(k,11,b,1);cp(&a0,b,16);cp(&a1,b+4,16);}else
 for(int q=0;q<NG;q++){E x={{0,0,0,0}},z=x;for(int p=15;p>=0;p--){int r=16*q+p;mz(&x);mz(&z);if(!USED(r))continue;u8 t=r<NC-NL?U[KB+r]:sv[r+NL];
   x=ea(x,em(M[r],M[NC+r]));z=ea(z,ea(sm(M[r],t),sm(M[NC+r],sv[r])));}a0=ea(a0,em(x,co[q]));a1=ea(a1,em(z,co[q]));}
 g->a1=a1;g->a0m=a0;absorb(&C,&g->a1,32);g->c2=grind(&C,M2,9,o,0,skip);cp(g->dl,o,TAU);g->dl[15]=0;
 for(int j=0;j<TAU;j++){zr(b,64);cmp(k,b,j,5,o);int id=1;for(int l=0;l<8;l++){int d=g->dl[j]>>(7-l)&1;node(IVV,o,j,id,b);cp(g->path[j][l],b+NDW*(1-d),4*NDW);cp(o,b+NDW*d,4*NDW);id=2*id+d;}
  zr(b,64);cp(b,o,4*NDW);cmp(IVV,b,j<<16|(id&255)<<4,2,o);cp(g->com[j],o,32);}}
int RUN;
/* two runs on one buffer; the core is released only if both digests agree */
static int sign_twice(const u32*seed,const u8*key,const u8*pid,E gam,const u32*msg,Sig*g){u32 d[2][8],x=0;
 for(RUN=0;RUN<2;RUN++){sign(seed,key,pid,gam,msg,g,0,0);zr(&C,sizeof C);C.st[0]=13;absorb(&C,g,sizeof*g);cp(d[RUN],C.st,32);}
 for(int i=0;i<8;i++)x|=d[0][i]^d[1][i];if(x)zr(g,sizeof*g);return !x;}
static u32 Q0[9][LB/4];
static int verify(const u32*msg,const Sig*g,E*Z0,E*cf){u32 o[16];mkiv(g->iv0,msg);start(IVV,msg);for(int i=NC/4;i<NC/4+8;i++)if(g->c[0][i])return 0;for(int j=0;j<TAU;j++)if(PAD&&g->c[j][118]>>8)return 0;if(g->dl[15]||g->c1>>16||g->c2>>C2BITS)return 0;
 for(int j=0;j<TAU;j++){zr(W,sizeof W);walk(IVV,0,j,1,0,g);for(int i=7;i>=0;i--)xw(W[i],W[i+1],LB/4);xw(W[8],g->c[j],LB/4);
  for(int i=0;i<8;i++)if(g->dl[j]>>i&1)xw(W[i],W[8],LB/4);if(HASHC)absorb(&C,g->c[j],LB);if(!j)cp(Q0,W,sizeof W);merge(j);}
 if(grind(&C,M1,6,o,1,g->c1))return 0;cp(C.st,o,32);xof(o,7,co,(NB+3)/4);TAP1(o);absorb(&C,&g->R,16);
 E*P=(E*)W;for(int j=0;j<TAU;j++)P[j]=ea(Gl(j),sm(g->R,g->dl[j]));TAP2(P);absorb(&C,P,16*TAU);xof(o,8,co,(NG+3)/4);
 absorb(&C,&g->a1,32);TAP3();if(grind(&C,M2,9,o,1,g->c2)&&CHECKFS)return 0;for(int j=0;j<TAU;j++)if(CHECKFS&&((u8*)o)[j]!=g->dl[j])return 0;
 E D;cp(&D,g->dl,16);E D2=em(D,D),Z=ea(pku(),em(g->a1,D));u8 U[LB],s[NC+NL];zr(U,LB);lin(U,1,s,s+NC,0,0);
 for(int r=0;r<NC;r++)M[r]=ea(M[r],sm(D,s[r]));for(int r=0;r<NL;r++)M[2*NC-NL+r]=ea(M[2*NC-NL+r],sm(D,s[NC+r]));
 for(int q=0;q<NG;q++){E x={{0,0,0,0}};for(int p=15;p>=0;p--){int r=16*q+p;mz(&x);if(USED(r))x=ea(x,ea(D2,em(M[r],M[NC+r])));}Z=ea(Z,em(x,co[q]));}
 for(int i=0;i<32;i++){int r=KROW(i);E x=em(em(D,co[r>>4]),M[KOTH(i)]);for(int p=0;p<(r&15);p++)mz(&x);cf[i]=x;}
 *Z0=Z;return 1;}
static E resid(const Sig*g,E Z0,const E*cf,const u8*ka,E gam){E r=ea(ea(Z0,gam),g->a0m);for(int i=0;i<32;i++)r=ea(r,sm(cf[i],ka[i]));return r;}
