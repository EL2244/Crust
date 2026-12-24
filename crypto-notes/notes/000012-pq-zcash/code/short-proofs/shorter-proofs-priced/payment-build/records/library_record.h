// library_record.h: a record through libpay's weights; compares points, R and W with words.c
#include "common.h"
#include "prover.h"
static long rd(const char*a,const char*e,void*o,long n){char s[400]; sprintf(s,"%s.%s",a,e); FILE*f=fopen(s,"rb"); if(!f)exit(printf("no %s\n",s)); n=fread(o,1,n,f); fclose(f); return n;}
static void ph(const payK*a,F*o,int n){R(i,n)o[i]=pw_phi(a+i);} static int df(const payK*a,const F*o,int n){int e=0; R(i,n)e|=nz(o[i]^pw_phi(a+i)); return e;}
static int rec0(const u8*st,const u8*sb,Rec*r,const Rec*own){static payW w; u64 s[8]; pay_sizes(s); int e=pay_weights(st,sb,&w); memset(r,0,sizeof*r); int be=r->beta=s[3]; r->p=((u32*)st)[3]; R(i,7)memcpy(r->d[i],sb+C_WD*i,C_WD); memcpy(r->a,st+112,32); memcpy(r->nf,st+272,r->p?128:64); R(q,TQ)r->x[q]=w.x[q]; ph(w.r,r->r,3);ph(&w.xi,&r->xi,1);ph(&w.th,&r->th,1);ph(&w.y0,&r->y0,1);ph(w.la,r->la,NPORT);ph(w.WE,r->WE,NSY);ph(w.ga,r->ga,64);ph(w.AL,r->AL,K0);ph(w.RC[0],r->RC[0],192); static Ent T[2048]; static u16 L[32*64*192]; int M=m3(be);
 static F P[9216]; pw_pub(r,P); e|=2*(df(w.X1,P+PX1,316)|df(w.X2,P+PX2,156)|df(w.X3,P+PX3,n3(M))|df(w.XT,P+PT_,1792)|df(w.Psi,P+PS_(M),dlt(M))); pw_big(own,T); pay_big(L);
 R(q,TQ)R(k,nb(be)){const u16*l=L+192*(nb(be)*q+k); Ent*t=T+64*k+q; R(j,64)e|=4*(l[3*j+2]!=t->R[j]); R(a,8){u16 y[8]; R(j,8)y[j]=l[3*(8*a+j)]; e|=8*nz(pw_phi(y)^t->W[a]);}} return e;}
