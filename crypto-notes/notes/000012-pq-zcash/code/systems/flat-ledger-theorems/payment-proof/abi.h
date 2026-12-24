// abi.h: ABI
static size_t ser(std::vector<u32>&o){auto p=[&](std::initializer_list<u64> l){for(u64 x:l)o.push_back(x),o.push_back(x>>32);}; for(char c:SRC)p({(u8)c}); p({(u64)DELF,KS,BETA,NB,KK,ZL,TQ,M3,WD,NSY,57,CI.ne}); for(int g:GB)p({(u64)g}); for(auto&r:CI.cls)for(u8 c:r)p({c}); for(auto*v:{&CI.lp,&CI.xp}){p({v->size()}); for(auto&a:*v){p({a.size()}); for(auto&q:a)p({q.src,q.dst,q.len,q.mode});}}
 p({CI.T.size(),CI.L.size(),CI.C.size(),CI.P.size(),CI.E.size(),CI.R.size()}); for(auto&t:CI.T)p({t.cl,t.i,t.s,t.y,t.to,t.pl,t.sh}); for(auto&t:CI.L)p({t.cl,t.i,t.s,t.to,t.pl,t.pat}); for(auto&t:CI.C){p({t.cl,t.to,t.pl}); for(u64 w:t.w)p({w});} for(auto&t:CI.P)p({t.h,t.a,t.i,t.s,t.to,t.pl,t.bit,t.f}); for(auto&t:CI.E)p({t.e,t.h,t.a,t.i,t.s,t.pat,t.byp}); for(auto&t:CI.R)p({t.e,t.kind,t.idx,t.kind?0:t.w[0],t.kind?0:t.w[1]}); return 4*o.size();}
static void params(u8*d){if(!CI.ne)abort(); static u8 t[64]; static int at=-2; if(at!=DELF){at=DELF; std::vector<u32> o; size_t n=ser(o); Xof x; gin("pm",(u8*)o.data(),n,&x); gblk(&x,0,t);} memcpy(d,t,32);}
// the statement from pid, form, roots, timing and own tables; the ABI serves only the last statement so made
static Stm BND; static int bnd,rec; static void g32(const char*r,const u8*p,size_t n,u64*o){Xof x; u8 t[64]; gin(r,p,n,&x); gblk(&x,0,t); memcpy(o,t,32);}
static int mkstm(Stm*s,const u8*pid,const u8*f,size_t n,const u8*rt,const u8*R,u32 nR,u32 E,u32 lag,u32 life){constexpr int N=sizeof s->cm/64; memset(s,0,sizeof*s); if(n<28||n>1<<17||f[0]!=N||f[1]>3||!E||!life||(u64)lag+life>E)return 1; auto le=[&](size_t o,int k){u64 x=0; if(o+k<=n)memcpy(&x,f+o,k); return x;};
 long vb=le(2,8); size_t ml=le(14,2),o=28+4*(f[1]&1),tl=0,to=0; s->n=N;s->K=KS;s->l=le(16,4);s->fee=le(20,8); s->vpos=vb>0?vb:0; s->vneg=vb<0?-(u64)vb:0; s->e=(s->l>lag?s->l-lag:0)/E; s->p=((u64)s->l+life-1)/E>s->e; if(s->e!=nR||nR>KS)return 1;
 if(f[1]&2){size_t t=le(o,2),a=le(to=o+2,1); o=to+t; tl=2+32*a+40*le(to+1+32*a,1); if(o>n||tl+32*a!=t)return 1; if(a)memcpy(s->idw,f+to+1,32);} size_t c=o,pa=c+57*(N-1),pm=pa+32,p0=pm+ml; if(n!=p0+57+32*N*(1+s->p))return 1;
 for(int j=0;j<N;j++)memcpy(s->cm[j],f+(j?c+57*(j-1):p0),57); memcpy(s->a,f+pa,32); memcpy(s->nf,f+p0+57,32*N*(1+s->p)); memcpy(s->pid,pid,31); memcpy(s->rt,rt,64); for(u32 i=0;i<KS;i++)memcpy(s->R[i],i<nR?R+64*i:(u8*)CI.Rs,64);
 std::vector<u8> d; auto ad=[&](const void*p,size_t k){d.insert(d.end(),(const u8*)p,(const u8*)p+k);}; u64 ex=f[1]&1?le(28,4):0; ad(s->pid,32);ad(f+10,4);ad(f,10);ad(&ex,4);ad(&tl,2);ad(f+to,tl);ad(f+c,pa-c);ad(&ml,2);ad(f+pm,ml);ad(s->a,32); size_t L=d.size(); d.resize(L+7&~7); Sp h={}; h.add(d.data(),d.size()); h.pre(); h.A[16]^=PAD(16,L); kp(h.A); memcpy(s->m,h.A,32);
 d.clear(); ad(s->pid,32);ad(f+10,4);ad(s,8); d.resize(76); params(&d[44]); g32("id",d.data(),76,s->id); d.assign(f,f+(to?to+tl:c)); ad(f+c,n-c); ad(rt,64); g32("nx",d.data(),d.size(),s->nx); /* without the transparent signatures */ static u8 cr[64*KS]; static u64 cn[4]; static u32 ce=-1; if(ce!=nR||memcmp(cr,R,64*nR))ce=nR,memcpy(cr,R,64*nR),g32("nr",cr,64*nR,cn); memcpy(s->nr,cn,32); return !sane(s);}
#ifdef TEST
#define OWN(s)
#define REC
#else
#define REC if(!rec)abort();
#define OWN(s) rec=0; if(!bnd||memcmp(s,&BND,sizeof BND))return -2;
#endif
#include "fold.h"
extern "C"{
void pay_init(){static int d; if(d)return; d=1; commit_init(); rounds_init(); circ_init(); tables();}
void pay_sizes(u64*s){u64 t[8]={sizeof(Stm),sizeof(Wit),BSZ,BETA,M3,DL,sizeof(payW),NSY}; memcpy(s,t,64);}
void pay_offsets(u64*s){u64 t[11]={oP,oG,oP1,oP2,oP3,oV,oV0,oZ,oN,oC,CS}; memcpy(s,t,88);}
void pay_params(u8*d){params(d);}
void pay_build(u8*d){memcpy(d,BLD,32);} static_assert(HR==12,"rounds");
int pay_stm(void*s,const u8*pid,const u8*f,size_t n,const u8*rt,const u8*R,u32 nR,u32 E,u32 lag,u32 life){rec=0; bnd=!mkstm(&BND,pid,f,n,rt,R,nR,E,lag,life); memcpy(s,&BND,sizeof BND); return !bnd;}
int pay_check(const void*s,const u8*stub,const u8*B){OWN(s) return check((const Stm*)s,stub,B);}
int pay_prove(const void*s,const void*w,const u8*ck,u8*stub,u8*B,int forcing){OWN(s)
#ifndef TEST
 if(forcing)return -1;
#endif
 int b=prove((const Stm*)s,(const Wit*)w,ck,stub,B,forcing); if(forcing)return b; if(!b)b=check((const Stm*)s,stub,B)<<8; if(b)memset(B,0,BSZ),memset(stub,0,6*WD); return b;}
int pay_weights(const void*s,const u8*stub,payW*w){OWN(s) li=20; lt_=now(); int ok=record((const Stm*)s,stub); static K la[1152]; K y=target0(&CC,la); LAP("v.target") memcpy(&w->y0,&y,16); memcpy(w->la,la,sizeof la); auto o=[](const KV*a,int n,payK*d){for(int i=0;i<n;i++)kv2aos(a+i,(K*)d+64*i);}; o(XA[0],5,w->X1);o(XA[1],3,w->X2);o(XA[2],X3N,w->X3); memset(w->WE,0,1024); memcpy(w->WE,WE,sizeof WE); memcpy(w->ga,CC.gao,1024); o(AL+25,1,w->AL);o(AL,25,w->AL+64);o(KE,3,w->RC[0]); memcpy(w->Psi,PS,6144); o(XH,28,w->XT); memcpy(&w->xi,&xi,16); memcpy(w->r,r_,48); memcpy(&w->th,&th,16); memset(w->x,0,sizeof w->x); memcpy(w->x,xq,sizeof xq); memcpy(w->lk,RE.q+96,32); LAP("v.out") rec=ok; return !ok;}
void pay_alpha(u16*a){REC memcpy(a,AU,sizeof AU);}
void pay_R(u16*r){REC rwhole(&LA,Lb,Lc,SW,XH,xq); for(int i=0;i<TQ*NB;i++)p2u(RQ[0][i],r+64*i,64);}
#ifdef TEST
void pay_del(int f){DELF=f;}
#endif
}
