// stages.h: the prover in nine stages; between stages a node keeps St only (KEEP 4: all stays in place, one node at a time; 1: the planes; 2: the leaves' weights; 0: neither)
#ifndef CHEAT // the hook of lying.cpp
#define CHEAT(...)
#endif
static int KEEP=4,WIDE; /* WIDE (with KEEP 3, CW0 from malloc, CWS bytes): coefficients and the first two chunks stay too */ static size_t PLS,CWS; static int(*REOPEN)(const Rec*,int,const void*,Body**);
struct alignas(64) St{Nd r; LRec lr[4]; const Rec*ch0[4]; const void*ob[4]; Body cb[4]; NBody B; u64 sp[25]; u8 d[128]; V*pl,*up,*f,*c0; KV*wv,*fs,*vc; struct{K Y,wd[384],xw[192],xc; u64 TU[80];}s[4]; int ok;};
static void*ga(size_t n){return aligned_alloc(64,n+63&~63);}
static int cwz(Ty*y){return 1088*((LT*)y)->t*(((LT*)y)->cb+1);} // as LT::alloc
static size_t wsz(NT&T,int i){return (136*T.w[i].B+1087)&~63;}
static int begin(NT&T,St*s,Body*const*cb,NBody*X){Nd*r=&s->r; r->cut=0; if(!head(T,r))return 0; s->ok=1; memset(s->sp,0,200); s->B=*X; s->B.fill=0; memset(s->B.xs,0,sizeof X->xs); s->fs=(KV*)ga(90*1024*T.f); s->up=MTp(3); witness(T,r->ch,cb); if(KEEP>3)return 1; NOB=64;
 for(int i=0;i<8;i++)s->B.w[i]=(u8*)memset(ga(wsz(T,i)),0,wsz(T,i)); s->wv=(KV*)ga(26624*T.f); s->up=(V*)ga(16*T.n); for(int c=0;c<T.f;c++){Ty*y=r->ch[c]->ty; s->ch0[c]=r->ch[c]; memcpy((void*)(s->wv+26*c),WV[c],26624); s->cb[c].In=(u64(*)[25])memcpy(ga(200*y->nc),y->nc?cb[c]->In:0,200*y->nc);
  if(y->cls==2){LRec*l=s->lr+c; *l=*(LRec*)r->ch[c]; r->ch[c]=l; if(KEEP&2){int n=cwz(y); l->w=(LW*)memcpy(ga(sizeof(LW)),((LBody*)cb[c])->w,sizeof(LW)); l->cw=(KV*)memcpy(ga(n),((LBody*)cb[c])->cw,n); if(((LT*)y)->ex_)l->aw=memcpy(ga(sizeof(AW)),((PBody*)cb[c])->y,sizeof(AW));}}} if(KEEP&1)s->pl=(V*)ga(PLS); if(WIDE)s->f=(V*)ga(PLS),s->c0=(V*)ga(CWS); return 1;}
static int prv(NT&T,int i){return T.c6&&i==7?4:i-1;} // six rounds skip 5 and 6
// stage i makes message i + 1 and its digest in s->d; stage 8 opens
static void stage(NT&T,St*s,int i){Nd*r=&s->r; NBody*B=&s->B; int f=T.f,k4=KEEP>3; auto ch=r->ch; K g[384]; const Body*cb[4]={s->cb,s->cb+1,s->cb+2,s->cb+3}; if(i)s->ok&=ask(T,r,prv(T,i),!GM_);
 if(!k4&&i){if(i<5||i>6){for(int c=0;c<f;c++)memcpy((void*)WV[c],s->wv+26*c,26624); if(KEEP&1)std::swap(i<5?PL:F,s->pl); if(!(KEEP&1)||i==2){WRE=1+(KEEP&1); witness(T,ch,cb); WRE=0;} if(i==1&&!WIDE||i>6&&!(KEEP&1))tof(T); if(i==1||i==7)if(WIDE)std::swap(CW0,s->c0); else commit(T,0);}
  if(i>1&&prv(T,i)<5)expand(r); if((i==2||i==3)&&!(KEEP&2))for(int c=0;c<f;c++)if(ch[c]->ty->cls==2){Body*x; REOPEN(ch[c],c,s->ob[c],&x);} if(i==5||i==6)memcpy((void*)VC,s->vc,26624*f);}
 if(i==0){tof(T); commit(T,B); if(!k4)memcpy(s->up,MTp(3),16*T.n);}
 if(i==1){pinz(T,r,ZP); if(T.ps==4)comb<4>(T,0,T.rho,(u16*)B->w[1],T.ng); else comb<2>(T,0,T.rho,(u16*)B->w[1],T.ng);}
 if(i==2||i==3&&!k4){if(k4)expand(r); kv2aos(&CC.wb,g); for(int l=0;l<26;l++)sex(g[32+l],ULs+l);}
 if(i==2){for(int k=0;k<f;k++){SP[k].run(&CC,ch[k],T.G); p1(T,&CC,SP[k],k,0,(K*)B->w[2]+316*k);} memcpy((K*)B->w[2]+316*f,QV,1024); r->y[0]=dotw(QV,&r->a1,64); if(T.bt)((K*)B->w[2])[316*f+64]=r->y[0];}
 if(i==3){kv2aos(&r->LA,g); for(int a=0;a<64;a++)sex(g[a],LE+a); for(int k=0;k<f;k++){SinkP&S=SP[k]; if(!k4){S.run(&CC,ch[k],T.G); for(int a=0;a<(T.G+3)/4*64;a++)aos2kv(S.TS[a],(KV*)S.TS[a]); auto&o=s->s[k]; o.Y=S.Y; o.xc=S.xc[0]; memcpy(o.wd,S.wd,6144); memcpy(o.xw,S.xw_,3072); memcpy(o.TU,S.TU,640);} FS=s->fs+90*k; fold1(T,r,&CC,S,0,AL[k]); p2(T,r,&CC,k,(K*)B->w[3]+T.N2*k);} if(T.NQ)itft(Q2,T.NQ,0); memcpy((K*)B->w[3]+T.N2*f,Q2,16*T.NQ);}
 if(i==4){if(!k4){FR=1; for(int k=0;k<f;k++){SinkP&S=SP[k]; auto&o=s->s[k]; S.Y=o.Y; S.xc[0]=o.xc; memcpy(S.wd,o.wd,6144); memcpy(S.xw_,o.xw,3072); memcpy(S.TU,o.TU,640); FS=s->fs+90*k; fold1(T,r,&CC,S,0,AL[k]); refold(T,r,k);} FR=0;}
  for(int h=0;h<3;h++)kv2aos(r->LB+h,g+64*h); for(int a=0;a<T.m2;a++)sex(g[a],LE+a); ufold(T,r,&CC); for(int k=0;k<f;k++)hword(T,r,k,(K*)B->w[4]+(2*T.ms-1)*k); if(T.c6)vput(VC[0],T.vp(B,0)); if(!k4){s->vc=s->fs; memcpy((void*)s->vc,VC,26624*f); memcpy((void*)(s->vc+26*f),AC_,5120*f);}}
 if(prv(T,i)==4){static KV v[26]; K a[16],b[8],u[16]; if(!k4)ufold(T,r,&CC),memcpy(AC_,s->vc+26*f,5120*f); tpow(r->t,g); SV.pre(g,T.ms); uvec(T,r,g); {KV x[5]; load(SV.TP,320,x); for(int k=0;k<f;k++)r->a[k]=dotw(AC_[k],x,320);} ucs(T,r); memcpy(s->s->wd,US_c,1024);
  if(T.c6)uat(T,K0,r->u13),free(s->fs); else{for(int e=0;e<4*f-3;e++){vat(T,kfromb(WB[e]),v); a[e]=kx(symt(v,g),dotk(v,r->Uv[0],26)); if(e<2*f-1)uat(T,kfromb(WB[e]),u),b[e]=pkd(v,u);} itft(a,4*f-3,0); itft(b,2*f-1,0); memcpy(B->w[5],a,16*(4*f-3)); memcpy((K*)B->w[5]+4*f-3,b,16*(2*f-1));}}
 if(i==6){static KV v[26]; memcpy(US_c,s->s->wd,1024); uat(T,r->r3,r->u13); vat(T,r->r3,v); vput(v,T.vp(B,0)); free(s->fs);}
 if(i==7){multm(T,r,ZP); comb<1>(T,4,128*T.mu,(u16*)B->w[7],T.mu*NZ);}
 CHEAT(lie(T,r,B,i);) if(i==8){reopen(T,r,B,s->up); named(T,r);} else{absorb(T,s->sp,B,i,s->d);}
 if(k4)return; if(WIDE&&i<2)std::swap(CW0,s->c0); if(WIDE&&!i)std::swap(F,s->f); if(KEEP&1&&(i<5||i>6)){if(i==4){if(WIDE)std::swap(F,s->f); else tof(T); std::swap(PL,F);} std::swap(i<5?PL:F,s->pl);}
 for(int c=0;c<f;c++){Ty*y=ch[c]->ty; if(i==(KEEP&1?2:8))free(s->cb[c].In); if(i==3&&y->cls==2&&KEEP&2)free(s->lr[c].w),free(s->lr[c].cw); if(i==3&&y->cls==2&&KEEP&2&&((LT*)y)->ex_)free(s->lr[c].aw); if(i==8)ch[c]=s->ch0[c];}}
static void finish(NT&T,St*s){if(KEEP>3)return; for(int i=0;i<8;i++)free(s->B.w[i]); free(s->wv); free(s->up); if(KEEP&1)free(s->pl); if(WIDE)free(s->f),free(s->c0);}
static void place(NT&T,St*s,int i,int j,int lg,u8(*t)[64]){memset(s->r.d[i],0,128); memcpy(s->r.d[i],t[1],64); s->r.pd[i]=lg; s->r.pj[i]=j; for(int e=0;e<lg;e++)memcpy(s->B.xs[T.dp*T.ri[i]+e],t[((1<<lg)+j>>e)^1],64);}
