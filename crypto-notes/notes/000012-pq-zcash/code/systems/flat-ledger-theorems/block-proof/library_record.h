// library_record.h: a Rec through the weights of libpay; compares points and R with words.c
#include "common.h"
#include "prover.h"
static long rd(const char*a,const char*e,void*o,long n){char s[400]; sprintf(s,"%s.%s",a,e); FILE*f=fopen(s,"rb"); if(!f)exit(printf("no %s\n",s)); n=fread(o,1,n,f); fclose(f); return n;}
static void ph(const payK*a,F*o,int n){R(i,n)o[i]=pw_phi(a+i);} static int df(const payK*a,const F*o,int n){int e=0; R(i,n)e|=nz(o[i]^pw_phi(a+i)); return e;}
static int rec0(const u8*st,const u8*sb,Rec*r){static payW w; u64 s[8]; pay_sizes(s); int e=pay_weights(st,sb,&w); memset(r,0,sizeof*r); int be=r->beta=s[3]; r->M3=s[4]; r->p=((u32*)st)[3]; R(i,6)memcpy(r->d[i],sb+52*i,52); memcpy(r->a,st+112,32); memcpy(r->nf,st+272,r->p?128:64); R(q,TQ)r->x[q]=w.x[q]; ph(w.r,r->r,3);ph(&w.xi,&r->xi,1);ph(&w.th,&r->th,1);ph(&w.y0,&r->y0,1);ph(w.la,r->la,NPORT);ph(w.WE,r->WE,23);ph(w.ga,r->ga,64);ph(w.AL,r->AL,K0);ph(w.RC[0],r->RC[0],192); static u16 a[SD*2048],R1[32*RS],R2[32*RS]; pay_alpha(a); R(p,SD)memcpy(r->alpha[p],a+64*(be+1)*p,128*(be+1));
 static F P[9216],A[2048]; pw_pub(r,P); e|=2*(df(w.X1,P+PX1,316)|df(w.X2,P+PX2,156)|df(w.X3,P+PX3,n3(r->M3))|df(w.XT,P+PT_,1792)|df(w.Psi,P+PS_(r->M3),dlt(r->M3))); pw_big(r,A,R1); pay_R(R2); R(q,TQ)R(k,be+1)e|=4*!!memcmp(R1+RS*k+64*q,R2+64*((be+1)*q+k),128); return e;}
