// abi.h: ABI
static size_t ser(std::vector<u32>&o){auto p=[&](std::initializer_list<u64> l){for(u64 x:l)o.push_back(x),o.push_back(x>>32);}; for(char c:SRC)p({(u8)c}); p({KS,BETA,NB,KK,ZL|(u64)(SL^16|ZS<<8|XS<<9|SC<<13)<<32,TQ|STS<<8|X32<<9,MT3,WD|(u64)TWD<<8,NSY|1ULL<<60|(u64)(SG_*FK)<<32|(u64)(SV_-16|ZF<<4|3*RTE<<5)<<48|(FA?FA<<8|1<<11|NW_<<12|TN_<<20|(u64)FL_<<40:0),OM,CI.ne}); for(int g:GB)p({(u64)g}); for(auto&r:CI.cls)for(u8 c:r)p({c}); for(auto*v:{&CI.lp,&CI.xp}){p({v->size()}); for(auto&a:*v){p({a.size()}); for(auto&q:a)p({q.src,q.dst,q.len,q.mode});}}
 p({CI.T.size(),CI.L.size(),CI.C.size(),CI.P.size()/(FA==1?TN_:PN_)*(FA>1?3:1),CI.E.size(),CI.R.size()}); for(auto&t:CI.T)p({t.cl,t.i,t.s,t.y,t.to,t.pl,t.sh}); for(auto&t:CI.L)p({t.cl,t.i,t.s,t.to,t.pl,t.pat}); for(auto&t:CI.C){p({t.cl,t.to,t.pl}); for(u64 w:t.w)p({w});} for(auto&t:CI.P)if(t.f%PN_<3)p({t.h,t.a,t.i,t.s,t.to,t.pl,t.bit,t.f}); for(auto&t:CI.E)p({t.e,t.h,t.a,t.i,t.s,t.pat,t.byp}); for(auto&t:CI.R)p({t.e,t.kind,t.idx,t.kind?0:t.w[0],t.kind?0:t.w[1]}); p({CI.O.size()}); for(auto&t:CI.O)p({t.e,t.h,t.i,t.s,t.q}); p({NPW,MD|(u64)PN*(10|gM<<4|(MU8>4?256:512)<<8)<<32,SWD,TH_,NFL<<8|SALT|LK<<1|KR<<3}); for(u64 w:CI.Rs)p({w}); static Stm s; u64 z[512][2],y[512][2],n=CI.npub; p({n}); pubs(&s,z); for(u64 i=0;i<n;i++)p({z[i][0],z[i][1]}); std::vector<u64>m(16*n,~0ULL); for(int j=0;j<688;j++){((u8*)&s)[j]=64; pubs(&s,y); ((u8*)&s)[j]=0; for(u64 i=0;i<16*n;i++)if(((u8*)y)[i]!=((u8*)z)[i])m[i]=j;} for(u64 x:m)p({x}); return 4*o.size();}
static void params(u8*d){if(!CI.ne)abort(); static u8 t[64]; static int at; if(!at){at=1; std::vector<u32> o; size_t n=ser(o); Xof x; gin("pm",(u8*)o.data(),n,&x); gblk(&x,0,t);} memcpy(d,t,32);}
// the statement from pid, form, roots, timing and own tables; the ABI serves only the last statement so made
static Stm BND; static int bnd,rec,anc,met; static void g32(const char*r,const u8*p,size_t n,u64*o){Xof x; u8 t[64]; gin(r,p,n,&x); gblk(&x,0,t); memcpy(o,t,32);}
// nr, chained era by era over the live part of each file's record: state, count, live tops and, for keyed files, the key's source
static void nrof(const u8*R,u32 e,u64*d){static u64 b[4+RL]; memset(d,0,32); for(u32 f=0;f<e;f++){const u64*r=(const u64*)(R+8L*RL*f); size_t n=FA?10+EN_*std::min(r[9],(u64)TN_):8; memcpy(b,d,32); memcpy(b+4,r,8*n); if(FA>1)memcpy(b+4+n,r+RL-8,64),n+=8; g32("nr",(u8*)b,32+8*n,d);}}
static int mkstm(Stm*s,const u8*pid,const u8*f,size_t n,const u8*rt,const u8*R,u32 nR,u32 E,u32 lag,u32 life){constexpr int N=sizeof s->cm/64; memset(s,0,sizeof*s); if(n<28||n>1<<17||f[0]!=N||f[1]>3||!E||!life||(u64)lag+life>E)return 1; auto le=[&](size_t o,int k){u64 x=0; if(o+k<=n)memcpy(&x,f+o,k); return x;};
 long vb=le(2,8); size_t ml=le(14,2),o=28+4*(f[1]&1),tl=0,to=0; s->n=N;s->K=KS;s->l=le(16,4);s->fee=le(20,8); s->vpos=vb>0?vb:0; s->vneg=vb<0?-(u64)vb:0; s->e=(s->l>lag?s->l-lag:0)/E; s->p=((u64)s->l+life-1)/E>s->e; if(s->e!=nR||nR>KS)return 1;
 if(f[1]&2){size_t t=le(o,2),a=le(to=o+2,1); o=to+t; tl=2+32*a+40*le(to+1+32*a,1); if(o>n||tl+32*a!=t)return 1; if(a)memcpy(s->idw,f+to+1,32);} size_t c=o,pa=c+OM*(N-1),pm=pa+32,p0=pm+ml; if(n!=p0+OM+32*N*(1+s->p))return 1;
 for(int j=0;j<N;j++)memcpy(s->cm[j],f+(j?c+OM*(j-1):p0),OM); memcpy(s->a,f+pa,32); memcpy(s->nf,f+p0+OM,32*N*(1+s->p)); memcpy(s->pid,pid,31); memcpy(s->rt,rt,64); memcpy(s->zid,rt+64,32); for(u32 i=0;i<KS;i++)memcpy(s->R[i],i<nR?R+8L*RL*i:(u8*)CI.Rs,8*RL); if(SALT)memcpy(s->sl,nR?s->R[nR-1]:s->pid,nR?64:32);
 std::vector<u8> d; auto ad=[&](const void*p,size_t k){d.insert(d.end(),(const u8*)p,(const u8*)p+k);}; u64 ex=f[1]&1?le(28,4):0; ad(s->pid,32);ad(f+10,4);ad(f,10);ad(&ex,4);ad(&tl,2);ad(f+to,tl);ad(f+c,pa-c);ad(&ml,2);ad(f+pm,ml);ad(s->a,32); size_t L=d.size(); d.resize(L+7&~7); Sp h={}; h.add(d.data(),d.size()); h.pre(); h.A[16]^=PAD(16,L); kp(h.A); memcpy(s->m,h.A,32);
 d.clear(); ad(s->pid,32);ad(f+10,4);ad(s,8);ad(&E,4);ad(&lag,4);ad(&life,4); d.resize(88); params(&d[56]); g32("id",d.data(),88,s->id); d.assign(f,f+(to?to+tl:c)); ad(f+c,n-c); ad(rt,96); g32("nx",d.data(),d.size(),s->nx); /* without the transparent signatures */ nrof((u8*)s->R,nR,s->nr); return !sane(s);}
#ifdef TEST
#define OWN(s)
#define ANC(k)
#define MET
#define REC
#else
#define REC if(!rec)abort();
#define ANC(k) if(FA&&!anc)return -3; anc=k;
#define MET if(FA&&!met)return -3;
#define OWN(s) rec=0; if(!bnd||memcmp(s,&BND,sizeof BND))return -2;
#endif
// k, nu, ke and the dummies' wr are made here, from ck, the statement's head (the tops enter through nr, which pay_anchor tests), the rest of the witness, tables and build
static void keys(const Stm*s,Wit*w,const u8*ck){static u8*b=(u8*)big(96+SH+sizeof*w); u64 o[24]={}; for(int r=0;r<2;r++){memcpy(w->k,o,32);memcpy(w->nu,o+4,32); for(int i=0;i<2;i++)for(int l=0;l<4;l++)w->in[i].wr[l]=w->in[i].re?0:o[12+4*i+l];
  memcpy(w->ke,o+8,32);
  if(r)return; memcpy(b,ck,32); memcpy(b+32,w,sizeof*w); memcpy(b+32+sizeof*w,s,SH); params(b+32+sizeof*w+SH); memcpy(b+64+sizeof*w+SH,BL_,32); Xof x; gin("kk",b,96+SH+sizeof*w,&x); for(int i=0;i<3;i++)gblk(&x,i,o+8*i);}}
static int NKP;
#include "fold.h"
extern "C"{
void pay_init(const u8*pid){static int d; if(d)return; d=1; if(pid[31])abort(); memcpy(PID_,pid,32); commit_init(); rounds_init(); circ_init(); tables(); zinit();}
void pay_sizes(u64*s){u64 t[8]={sizeof(Stm),sizeof(Wit),BSZ,BETA,MT3,DL,sizeof(payW),NSY}; memcpy(s,t,64);}
void pay_offsets(u64*s){u64 t[11]={oP,oG,oP1,oP2,oP3,oV,oV0,oZ,oN,oC,CS}; memcpy(s,t,88);}
static size_t wire0(u8*,u8*,int,size_t); size_t pay_wire(u8*B,u8*w,int f){size_t D[][2]={{oP+128,f&2?128u:0},{oG-8,8},{oP1-4,4*!PN},{oV0-16*KD,16*KD},{oN-ZT,ZT},{oC,0}},a=0,n=0; for(auto[o,z]:D){if(f&1)memcpy(B+a,w+n,o-a),memset(B+o,0,z); else memcpy(w+n,B+a,o-a); n+=o-a; a=o+z;} return wire0(B,w,f&1,n);}
static size_t wire0(u8*B,u8*w,int un,size_t n=0){if(!n)n=oC,memcpy(un?B:w,un?w:B,n); for(int q=0;q<TQ;q++){if(ZS&&!CI.ne)abort(); static u16 t[CS/2]; u16*p=(u16*)(B+oC+CS*q); int c=0,m=0; auto z=[](int j){j-=C0/2; return j>=0&&j<64*RP*BETA&&zsl(j);}; for(int j=0;j<CS/2;j++)if(!z(j))t[c++]=p[j]; n+=ncol((u8*)t,2*c,NLV_,2+un,w+n); if(un)for(int j=0;j<CS/2;j++)p[j]=z(j)?0:t[m++];} if(un)memcpy(B+oS,w+n,BSZ-oS); else memcpy(w+n,B+oS,BSZ-oS); return n+BSZ-oS;}
void pay_params(u8*d){params(d);}
void pay_build(u8*d){memcpy(d,BLD,32);} static_assert(HR==12,"rounds");
int pay_stm(void*s,const u8*pid,const u8*f,size_t n,const u8*rt,const u8*R,u32 nR,u32 E,u32 lag,u32 life){anc=met=rec=0; bnd=!mkstm(&BND,pid,f,n,rt,R,nR,E,lag,life); memcpy(s,&BND,sizeof BND); return !bnd;}
int pay_anchor(const u8*nr){u64 d[4]; nrof((u8*)BND.R,BND.e,d); int b=!bnd||memcmp(d,nr,32)||memcmp(BND.nr,nr,32); for(u32 f=0;f<BND.e*(FA>1);f++){u64 A[25]={}; memcpy(A,BND.R[f]+RL-8,64); memcpy(A+8,BND.pid,32); A[12]=f; A[16]=PAD(31,0); kp(A); b|=!!memcmp(A+16,BND.R[f],72);} met=anc=!b; return b;}
int pay_keys(const void*s,void*w,const u8*ck){OWN(s) ANC(1) keys((const Stm*)s,(Wit*)w,ck); return 0;}
int pay_check(const void*s,const u8*stub,const u8*B){OWN(s) MET return check((const Stm*)s,stub,B);}
int pay_prove(const void*s,const void*w,const u8*ck,u8*stub,u8*B,int forcing){OWN(s) ANC(0)
#ifndef TEST
 if(forcing)return -1;
#endif
 static Wit W; if(!forcing)memcpy(&W,w,sizeof W),keys((const Stm*)s,&W,ck),w=&W; int b=prove((const Stm*)s,(const Wit*)w,ck,stub,B,forcing); if(forcing)return b; if(!b)b=check((const Stm*)s,stub,B)<<8; if(b)memset(B,0,BSZ),memset(stub,0,7*WD); return b;}
int pay_weights(const void*s,const u8*stub,payW*w){OWN(s) li=20; lt_=now(); int ok=record((const Stm*)s,stub); static K la[NLA]; K y=target0(&CC,la); LAP("v.target") memcpy(&w->y0,&y,16); memcpy(w->la,la,sizeof la); auto o=[](const KV*a,int n,payK*d){for(int i=0;i<n;i++)kv2aos(a+i,(K*)d+64*i);}; o(XA[0],5,w->X1);o(XA[1],3,w->X2);o(XA[2],10,w->X3); memset(w->WE,0,1024); memcpy(w->WE,WE,sizeof WE); memcpy(w->ga,CC.gao,1024); o(AL+25,1,w->AL);o(AL,25,w->AL+64);o(KE,3,w->RC[0]); memcpy(w->Psi,PS,4096); o(XH,28,w->XT); memcpy(&w->xi,&xi,16); memcpy(w->r,r_,48); memcpy(&w->th,&th,16); memcpy(w->x,xq,4*TQ); memcpy(w->lk,RE.q+96,32); LAP("v.out") rec=ok; return !ok;}
void pay_big(u16*r){REC if(!NKP)rwhole(&LA,Lb,Lc,SW,XH,xq); if(NKP); else if(PN)nwhole(xq,0); else awhole(xq); for(int q=0;q<TQ;q++)for(int k=0;k<NB;k++,r+=192)for(int j=0;j<3;j++){u16 t[64]; p2u(j<2?AQ[k][j]+2*q:RQ[q][k],t,64); for(int m=0;m<64;m++)r[3*m+j]=t[m]; if(PN&&j<2)for(int m=0;m<64;m++){K w=j?k|m/8?K0:BQ[q]:kget(WQ[q]+k/8,k%8*8+m/8); r[3*m+j]=((u16*)&w)[m&7];}}}
void pay_fold(const payK*be,const payK*db,const payK*ds,payK*o){REC K t[2]; fold((const K*)be,(const K*)db,(const K*)ds,t); memcpy(o,t,32);}
}
