// abi.h: parameter digest, statements, prover keys, wire forms and the C ABI
static size_t ser(std::vector<u32>&o){auto p=[&](std::initializer_list<u64> l){for(u64 x:l)o.push_back(x),o.push_back(x>>32);}; for(char c:SRC)p({(u8)c}); p({(u64)DELF,KS,BETA,NB,KK,ZL|(u64)(SL^16|ZS<<8|XS<<9|SC<<13)<<32,TQ|STS<<8|X32<<9,MT3,WD|(u64)TWD<<8,NSY|1ULL<<60|1ULL<<63|(u64)!!DN_<<62|(u64)NS_<<61|(u64)(SG_*FK)<<32|(u64)(SV_-16|ZF<<4|3*RTE<<5)<<48|(FA?FA<<8|1<<11|NW_<<12|TN_<<20|(u64)FL_<<40:0),OM|1ULL<<32|(u64)SGT<<33|KND<<38,CI.ne}); for(int g:GB)p({(u64)g}); for(auto&r:CI.cls)for(u8 c:r)p({c}); for(auto*v:{&CI.lp,&CI.xp}){p({v->size()}); for(auto&a:*v){p({a.size()}); for(auto&q:a)p({q.src,q.dst,q.len,q.mode});}}
 p({CI.T.size(),CI.L.size(),CI.C.size(),CI.P.size()/(FA==1?TN_:PN_)*(FA>1?3:1),CI.E.size(),CI.R.size()}); for(auto&t:CI.T)p({t.cl,t.i,t.s,t.y,t.to,t.pl,t.sh}); for(auto&t:CI.L)p({t.cl,t.i,t.s,t.to,t.pl,t.pat}); for(auto&t:CI.C){p({t.cl,t.to,t.pl}); for(u64 w:t.w)p({w});} for(auto&t:CI.P)if(t.f%PN_<3)p({t.h,t.a,t.i,t.s,t.to,t.pl,t.bit,t.f}); for(auto&t:CI.E)p({t.e,t.h,t.a,t.i,t.s,t.pat,t.byp}); for(auto&t:CI.R)p({t.e,t.kind,t.idx,t.kind?0:t.w[0],t.kind?0:t.w[1]}); p({CI.O.size()}); for(auto&t:CI.O)p({t.e,t.h,t.i,t.s,t.q}); for(u64 m:CI.mu)p({m}); p({RT|NI_<<8|(2|WR_)<<22|RING<<20|1<<21|SD_<<24|MS_<<26|1ULL<<32|C6<<16,NPW,MD|(u64)PN*(11|gM<<4|256<<8)<<32,SWD,TH_,NFL<<8|SALT|LK<<1|KR<<3}); for(u64 w:CI.Rs)p({w}); static Stm s; u64 z[512][2],y[512][2],n=CI.npub; p({n}); pubs(&s,z); for(u64 i=0;i<n;i++)p({z[i][0],z[i][1]}); std::vector<u64>m(16*n,~0ULL); for(int j=0;j<HDS;j++){((u8*)&s)[j]=64; pubs(&s,y); ((u8*)&s)[j]=0; for(u64 i=0;i<16*n;i++)if(((u8*)y)[i]!=((u8*)z)[i])m[i]=j;} for(u64 x:m)p({x}); return 4*o.size();}
static void params(u8*d){if(!CI.ne)abort(); static u8 t[64]; static int at=-2; if(at!=DELF){at=DELF; std::vector<u32> o; size_t n=ser(o); Xof x; gin("pm",(u8*)o.data(),n,&x); gblk(&x,0,t);} memcpy(d,t,32);}
// the statement from pid, form, roots, timing and own tables; the ABI serves only the last statement so made
static u8 HNR[32]; static Stm BND; static int bnd,rec,anc,met; static void g32(const char*r,const u8*p,size_t n,u64*o){Xof x; u8 t[64]; gin(r,p,n,&x); gblk(&x,0,t); memcpy(o,t,32);}
static int nrch(const Stm*s,u64*o){static u64 b[RL]; u8 q[72]; int bad=0; g32("nr",(u8*)s->pid,32,o); for(u64 f=0;f<s->e;f++){const u64*r=s->R[f],n=r[9]; if(n-1>=TN_)return 1; bad|=!!(r[RL-17]^f^KND<<32^(u64)FL_<<40^n<<48); for(int i=0;i<8;i++)bad|=!!r[RL-16+i]; bad|=!!memcmp(CI.Rs,r,72); memcpy(b,r+RL-17,136); memcpy(b+17,r+10,8*EN_*n); g32("rec",(u8*)b,136+8*EN_*n,b); memcpy(q,&f,4); memcpy(q+4,o,32); memcpy(q+36,b,32); g32("nr",q,68,o);} return bad;} // tests the head of each record: index, kind, height, count, 64 zero bytes
static void hl(std::vector<u8> d,u64 w,void*o,int n=32){d.resize(d.size()+7&~7); Sp h={}; h.add(d.data(),d.size()); h.pre(); h.A[16]^=w; kp(h.A); memcpy(o,h.A,n);}
#define SUBT(k,w) PAD(31,(u64)(k)<<40|(w))
// core: n 2, R 2, l 4, expiry 4, branch 32, vbal 8, fee 8 | tl 2, tp (route 1, inputs 1, ids 38, ..) | a_g | cm' of actions 1.. | length 4, lam of each part | change cm' | nf0 | nf1 iff p
static int mkstm(Stm*s,const u8*pid,const u8*f,size_t n,u32 g,const u8*rt,const u8*R,u32 nR,u32 E,u32 lag,u32 life){static_assert(RING&&NI_==2,""); memset(s,0,SH_?HDS:sizeof*s); if(n<62||!E||!life||life>32768||(u64)lag+life>E)return 1; auto le=[&](size_t o,int k){u64 x=0; if(o+k<=n)memcpy(&x,f+o,k); return x;};
 *s->sl=le(2,2); u64 N=le(0,2),c=N+1>>1,tl=le(60,2),pa=62+tl,pc=pa+32*c,pm=pc+OM*(N-1),pl=pm+36,p0=pm+36*N,pn=p0+OM,fee=le(52,8),ex=le(8,4); long vb=le(44,8); s->n=2;s->K=KS;s->l=le(4,4); s->pad=N|g<<12; s->e=(s->l>lag?s->l-lag:0)/E; s->p=((u64)s->l+life-1)/E>s->e;
 if(N<2||N>4095||g>=c||s->e!=nR||nR>KS||n!=pn+32*N*(1+s->p)||!fee||(fee|(vb<0?-(u64)vb:vb))>>51||tl&&(tl<3||tl<3+38*f[63]))return 1; for(u64 j=0;j<N;j++)if(le(pl+36*j-36,4)>>19)return 1; if(!g)s->fee=fee,s->vpos=vb>0?vb:0,s->vneg=vb<0?-(u64)vb:0; if(tl&&f[63])memcpy(s->idw,f+64,38),s->idw[7]|=1ULL<<56;
 memcpy(s->pid,pid,31); memcpy(s->rt,rt,64); if(C6)memcpy(s->zid,rt+64,32); std::vector<u8> d(64); auto ad=[&](const void*p,size_t k){d.insert(d.end(),(const u8*)p,(const u8*)p+k);}; memcpy(s->a,f+pa+32*g,32); memcpy(s->ap,f+pa+32*((g+c-1)%c),32); hl({f+pa,f+pc},SUBT(4,c),&d[0],64); hl(d,SUBT(4,1ULL<<39|g),s->al);
 for(u64 j=0,x=2*g;j<2;j++,x++){if(x<N){memcpy(s->cm[j],x?f+pc+OM*(x-1):f+p0,OM); for(u32 t=0;t<=s->p;t++)memcpy(s->nf[t][j],f+pn+32*(N*t+x),32); continue;} d.assign(64,0); ad(s->al,32);ad(&j,1);ad(pid,31); hl(d,PAD(7,0),s->cm[j],OM); for(u32 t=0;t<=s->p;t++){d.assign(64,0); memcpy(&d[32],pid,31); hl(d,PAD(11,s->e+t),&d[0],64); u64*y=s->nf[t][j]; hl(d,PAD(12,0),y); *y=(*y|1)^*y>>1&1;}} // off: clear calls
 for(u32 i=0;i<KS*!SH_;i++)if(i<nR){const u8*r=R+8L*RL*i; u64*t=s->R[i]; memcpy(t+9,r+72,8); memcpy(t+10,r+80,8*EN_*std::min<u64>(t[9],TN_)); memcpy(t+RL-17,r+8*RL-136,136); memcpy(t,CI.Rs,72);} else memcpy(s->R[i],CI.Rs,80+8*EN_);
 u8 q[32]; d.clear(); ad(&ex,8);ad(f+62,tl); hl(d,SUBT(0,1ULL<<38|tl),q); d.clear(); ad(s->pid,32);ad(f+12,32);ad(f,4);ad(&vb,8);ad(q,32);ad(f+pa,pm-pa); for(u64 j=0;j<N;j++)ad(f+pl+36*j-32,32); hl(d,PAD(16,d.size()),s->m);
 d.clear(); ad(s->pid,32);ad(f+12,32);ad(s,8);ad(&E,4);ad(&lag,4);ad(&life,4); d.resize(116); params(&d[84]); g32("id",d.data(),116,s->id); d.assign(f,f+n); ad(rt,64+32*C6); g32("nx",d.data(),d.size(),s->nx); return nrch(s,s->nr)||!sane(s);}
#ifdef TEST
#define OWN(s) rec=0;
static int tabs(const Stm*s){u64 d[4]; int b=s->e>KS||nrch(s,d)||memcmp(d,s->nr,32); for(u32 i=s->e;i<KS;i++)b|=!!memcmp(s->R[i],CI.Rs,80+8*EN_); return b;}
#define ANC(k) if((k||!pmode)&&tabs((const Stm*)s))return -3;
#define MET
#define REC
#else
#define REC if(!rec)abort();
#define MET if(!met)return -3;
#define ANC(k) s=&BND; if(!anc||pay_anchor(HNR))return -3; anc=k;
#define OWN(s) rec=0; if(!bnd||memcmp(s,&BND,sizeof BND))return -2;
#endif
// nu and ke are made here (k is an input), from ck, statement, the rest of the witness, tables and build
static void keys(const Stm*s,Wit*w,const u8*ck){static u8*b=(u8*)big(96+HDS+sizeof*w); u64 o[32]={}; for(int r=0;r<2;r++){memcpy(w->nu,o+4,32);
  memcpy(w->ke,o+8,32);
  if(r)return; memcpy(b,ck,32); memcpy(b+32,w,sizeof*w); memcpy(b+32+sizeof*w,s,HDS); params(b+32+sizeof*w+HDS); memcpy(b+64+sizeof*w+HDS,BL_,32); Xof x; gin("kk",b,96+HDS+sizeof*w,&x); if(LEAN)drop(b); for(int i=0;i<4;i++)gblk(&x,i,o+8*i);}}
static int NKP;
#include "tops.h"
extern "C"{
void pay_init(const u8*pid){static int d; if(d)return; d=1; if(pid[31])abort(); memcpy(PID_,pid,32); commit_init(); rounds_init(); u64 mu[24]; for(int j=0;j<3;j++)g2b("hm",j,pid,mu+8*j);
 circ_init(mu); tables(); zinit();}
void pay_sizes(u64*s){u64 t[8]={sizeof(Stm),sizeof(Wit),BSZ,BETA,MT3,DL,sizeof(PayW),NSY}; memcpy(s,t,64);}
void pay_offsets(u64*s){u64 t[11]={oP,oG,oP1,oP2,oP3,oV,oV0,oZ,oN,oC,CS}; memcpy(s,t,88);}
int pay_wflag(const void*s_){auto s=(const Stm*)s_; int g=s->pad>>12,c=RING?(s->pad&4095)+1>>1:1,f=2*!s->p|32*(c<2); for(int h=0;h<3;h++)f|=((g>>h^1)<<h>=c)<<2+h; return f;}
static size_t wire0(u8*,u8*,int,size_t); size_t pay_wire(u8*B,u8*w,int f){size_t D[28][2]={{oP+64*NI_,f&2?64u*NI_:0},{oP+320,2u*(f&32)},{oG-8*C6-PCB,8*C6},{oP1-4,4*!PN},{oV0-16*KD,16*KD},{oN-ZT,ZT}},a=0,n=0; for(int j=0;j<22;j++)D[6+j][0]=oH+64*j*!!SD_,D[6+j][1]=j<7*SD_&&f>>2+j%3&1?64:0; for(auto[o,z]:D){if(f&1)memcpy(B+a,w+n,o-a),memset(B+o,0,z); else memcpy(w+n,B+a,o-a); n+=o-a; a=o+z;} if((f&33)>32)memcpy(B+oP+320,B+oP+256,64); return wire0(B,w,f&1,n);}
size_t pay_hwire(u8*h,u8*w,int f){size_t e=oG-PCB,D[][2]={{160,64u*(f&2)},{352,2u*(f&32)},{e-8*C6,8*C6},{e+68,!!SD_*16u*(f&4)},{e+68+SD_/3*64,!!SD_*8u*(f&8)},{e+68+SD_/3*128,!!SD_*4u*(f&16)},{e+68+64*SD_,0}},a=0,n=0; for(auto[o,z]:D){if(f&1)memcpy(h+a,w+n,o-a),memset(h+o,0,z); else memcpy(w+n,h+a,o-a); n+=o-a; a=o+z;} if((f&33)>32)memcpy(h+352,h+288,64); return n;}
void pay_lens(const void*s,u64*o){static u8 a[BSZ+64],b[BSZ+64]; *o=pay_wire(a,b,pay_wflag(s)); o[1]=pay_hwire(a,b,pay_wflag(s));}
void pay_lean(int x){LEAN=x;}
void pay_hm(u8*o){memcpy(o,CI.mu,144);}
static size_t wire0(u8*B,u8*w,int un,size_t n=0){if(!n)n=oC,memcpy(un?B:w,un?w:B,n); for(int q=0;q<TQ;q++){if(ZS&&!CI.ne)abort(); static u16 t[CS/2]; u16*p=(u16*)(B+oC+CS*q); int c=0,m=0; auto z=[](int j){j-=C0/2; return j>=0&&j<64*NCB&&zsl(j);}; for(int j=0;j<CS/2;j++)if(!z(j))t[c++]=p[j]; n+=ncol((u8*)t,2*c,NLV_,2+un,w+n); if(un)for(int j=0;j<CS/2;j++)p[j]=z(j)?0:t[m++];} if(un)memcpy(B+oS,w+n,BSZ-oS); else memcpy(w+n,B+oS,BSZ-oS); return n+BSZ-oS;}
size_t pay_head(const void*s,const u8*stub,const u8*B,u8*h){if(pay_check(s,stub,B))return 0; memcpy(h,B,(oG-PCB)); memcpy(h+(oG-PCB),RT_,64); memcpy(h+(oG-PCB)+64,B+oN,4); memcpy(h+(oG-PCB)+68,B+oH,64*SD_); return (oG-PCB)+68+64*SD_;}
int pay_open(const void*s,const u8*stub,const u8*h){OWN(s) if(!sane((const Stm*)s))return 4; Sp t={}; t.add(h,32); t.add(((const Stm*)s)->nx,32); t.add(h+32,(oG-PCB)+32); t.pre(); u64 c[8]; u32 n; memcpy(&n,h+(oG-PCB)+64,4); SG0=((const Stm*)s)->pad>>12&7; own(&t,0,c); clm(&t,0,c,h+(oG-PCB)+68); fin(&t,0,n,c); return !!memcmp(c,stub,WD)|tie1((const Stm*)s,h+32)<<1;}
int pay_derive(const void*s,const u8*stub){OWN(s) Rec&r=RE; K m[TQ],y[TQ]; CF_=0; int ok=derive((const Stm*)s,stub,&r)&sane((const Stm*)s); for(int i=0;i<3;i++)coinr(r.c+2+i,MI[i],0); coinr(r.c+5,-1,1); n1(r.c); posn(r.c+6,xq); xmt(xq); evk(NM,NM,xq,m,y); rec=0; return !ok|CF_|inva(m);}
void pay_pc(const u8*B,u8*o){memcpy(o,B+oG-8*CTL,8*CTL);}
void pay_params(u8*d){params(d);}
void pay_build(u8*d){memcpy(d,BLD,32);} static_assert(HR==12,"rounds");
int pay_stm(void*s,const u8*pid,const u8*f,size_t n,u32 g,const u8*rt,const u8*R,u32 nR,u32 E,u32 lag,u32 life){anc=rec=met=0; bnd=!mkstm(&BND,pid,f,n,g,rt,R,nR,E,lag,life); memcpy(s,&BND,SH_?HDS:sizeof BND); return !bnd;}
int pay_anchor(const u8*nr){u64 d[4]; int b=!bnd||nrch(&BND,d)||memcmp(d,nr,32)||memcmp(BND.nr,nr,32); met=anc=!b; memmove(HNR,nr,32); return b;}
int pay_keys(const void*s,void*w,const u8*ck){int pmode=0; OWN(s) ANC(1) keys((const Stm*)s,(Wit*)w,ck); return 0;}
int pay_check(const void*s,const u8*stub,const u8*B){OWN(s) MET return check((const Stm*)s,stub,B);}
int pay_prove(const void*s,const void*w,const u8*ck,u8*stub,u8*B,int pmode){OWN(s) ANC(0)
#ifndef TEST
 if(pmode||SD_&&!SH_&&(pay_wflag(s)&28)<28)return -1;
#endif
 static Wit W; if(!pmode)memcpy(&W,w,sizeof W),keys((const Stm*)s,&W,ck),w=&W; int b=prove((const Stm*)s,(const Wit*)w,ck,stub,B,pmode); if(pmode)return b; if(!b)b=check((const Stm*)s,stub,B)<<8; if(b)memset(B,0,BSZ),memset(stub,0,7*WD); return b;}
int pay_sheaf(const u8*pid,const u8*f,size_t fn,u32 u,const u8*rt,const u8*R,u32 nR,u32 E,u32 lag,u32 life,const u8*nr,const void*w_,const u8*ck,u8*stub,u8*B){auto w=(const Wit*)w_;
#ifndef TEST
 if(!pid)return -1;
#endif
 static Stm s_; Stm&s=pid?s_:*(Stm*)R; u32 g=u<<SD_; auto mk=[&](int j){return pid?pay_stm(&s,pid,f,fn,g+j,rt,R,nR,E,lag,life)||pay_anchor(nr):(memcpy(&s,f+j*HDS,HDS),s.pad>>12!=g+j);}; if(u>2047||mk(0))return -1; int c=(s.pad&4095)+1>>1,n=std::min<int>(1<<SD_,c-g); for(int j=0;j<n;j++)for(int i=0;i<j;i++)if(!memcmp(w[i].k,w[j].k,32))return -4; std::vector<u64> k(36); memcpy(&k[0],ck,32); for(int j=0;j<n;j++)g32("cw",(u8*)(w+j),sizeof*w,&k[4+4*j]); g32("ck",(u8*)&k[0],32+32*n,&k[0]); if(!pid&&n>1)g32("ch",f,n*HDS,&k[4]),g32("cg",(u8*)&k[0],64,&k[0]); // sheaf: up to eight groups under one stub; the key reads its witnesses; ck reads the rest
 if(n<2)return pay_prove(&s,w,(u8*)&k[0],stub,B,0); size_t z=4096+n*(BSZ+64); u8*m=(u8*)mmap(0,z,3,MAP_SHARED|MAP_ANONYMOUS,-1,0); if(m==MAP_FAILED)return -5; int e=0; SH_=(Shf*)m; SH_->n=n; int pd[8]; for(int j=0;j<n;j++)if((pd[j]=fork())<0)e=SH_->bad=1; else if(!pd[j]){u8 t[448]; turn(1); int b=mk(j)||pay_prove(&s,w+j,(u8*)&k[0],j?t:m+2048,m+4096+j*(BSZ+64),0); if(b)SH_->bad=1; turn(0); _exit(b);} for(int c=n;c;usleep(1000))for(int j=0,x,r;j<n;j++)if(pd[j]&&(r=pd[j]<0?-1:waitpid(pd[j],&x,WNOHANG))){if(r<0||x)e=SH_->bad=1; pd[j]=0;c--;} SH_=0; if(e)memset(stub,0,7*WD),memset(B,0,n*BSZ); else{memcpy(stub,m+2048,7*WD); for(int j=0;j<n;j++)memcpy(B+j*BSZ,m+4096+j*(BSZ+64),BSZ);} munmap(m,z); return e;}
int pay_weights(const void*s,const u8*stub,PayW*w){OWN(s) MET li=20; lt_=now(); int ok=record((const Stm*)s,stub); static K la[NLA]; K y=target0(&CC,la); LAP("v.target") memcpy(&w->y0,&y,16); memcpy(w->la,la,sizeof la); auto o=[](const KV*a,int n,PayK*d){for(int i=0;i<n;i++)kv2aos(a+i,(K*)d+64*i);}; o(XA[0],5,w->X1);o(XA[1],3,w->X2);o(XA[2],10,w->X3); memset(w->WE,0,1024); memcpy(w->WE,WE,sizeof WE); memcpy(w->ga,CC.gao,1024); o(AL+25,1,w->AL);o(AL,25,w->AL+64);o(KE,3,w->RC[0]); memcpy(w->Psi,PS,4096); o(XH,28,w->XT); memcpy(&w->xi,&xi,16); memcpy(w->r,r_,48); memcpy(&w->th,&th,16); memcpy(w->x,xq,4*TQ); memcpy(w->lk,RE.q+160,32); LAP("v.out") rec=ok; return !ok;}
void pay_big(u16*r){REC if(!NKP)rwhole(&LA,Lb,Lc,SW,XH,xq); if(NKP); else if(PN)nwhole(xq,0); else awhole(xq); for(int q=0;q<TQ;q++)for(int k=0;k<NB;k++,r+=192)for(int j=0;j<3;j++){u16 t[64]; p2u(j<2?AQ[k][j]+2*q:RQ[q][k],t,64); for(int m=0;m<64;m++)r[3*m+j]=t[m]; if(PN&&j<2)for(int m=0;m<64;m++){K w=j?k|m/8?K0:BQ[q]:kget(WQ[q]+k/8,k%8*8+m/8); r[3*m+j]=((u16*)&w)[m&7];}}}
void pay_fold(const PayK*be,const PayK*db,const PayK*ds,PayK*o){REC K t[2]; fold((const K*)be,(const K*)db,(const K*)ds,t); memcpy(o,t,32);}
size_t pay_coins(u8*o){REC u8*p=o; auto a=[&](const void*s,int n){memcpy(p,s,n);p+=n;}; if(PN)a(NR,32*MD); else a(AU,16*MD+16);a(CC.alo,16*(480+nps));a(r_,48);a(&xi,16);a(&th,16);a(AA,ZB*CI.O.size());if(PN)a(SR,16*MD);a(xq,4*TQ); return p-o;}
void pay_mul(const PayK*a,const PayK*b,PayK*o,size_t n){for(;n>=64;n-=64,a+=64,b+=64,o+=64)kmul((K*)a,(K*)b,(K*)o,64); for(;n;n--)_mm_storeu_si128((K*)o++,sm(LDK(a++),LDK(b++)));}
}
