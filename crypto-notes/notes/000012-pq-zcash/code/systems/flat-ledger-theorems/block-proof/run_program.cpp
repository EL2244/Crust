// run_program program file n : runs the row program on each (Rec | body), then on n flipped ones; the families of false rows must be the mask of common.h
#include "common.h"
#include "program.h"
static Prog G; static std::vector<int> fb; static F nu[TQ]; static F kf(K k){return F{(u64)k,(u64)(k>>64)};}
static F rn(){return F{(u64)random()<<32^random(),(u64)random()<<32^random()};}
static F mp(u32 m,u64 a,u64 b){K s=0; const K*p=&G.mp[128*m]; for(;a;a&=a-1)s^=p[__builtin_ctzll(a)]; for(;b;b&=b-1)s^=p[64+__builtin_ctzll(b)]; return kf(s);}
static int run(const Rec*r,const u8*B){static u8*x=(u8*)aligned_alloc(64,1<<22); static F t[16384]; static u16 y[16384]; int be=G.beta,e=0; F*P=(F*)x,*A=P+G.npub; u16*Rr=(u16*)(A+64*(be+1)),*q=Rr+RS*(be+1); pw_pub(r,P); pw_big(r,A,Rr); R(i,TQ)q[i]=r->x[i]%SWD; memcpy(q+160,B,blen(be));
 std::vector<u64> l(50*G.ncall); auto L=[&](u32 i){return i==NOL?0:l[i];}; for(auto&h:G.h){u64 a[25]={}; if(h.t==0)memcpy(a,x+h.a,h.c),l[h.d]=*a^L(h.b); if(h.t==1)l[h.d]=h.c^L(h.a)^L(h.b); if(h.t==2){R(i,25)a[i]=l[50*h.d+2*i]; kp(a); R(i,25)l[50*h.d+2*i+1]=a[i];} if(h.t==3&&x[h.a+h.c/8]>>h.c%8&1)R(i,8)std::swap(l[h.d+2*i],l[h.b+2*i]);}
 for(auto&f:G.fx)e|=nz(kf(f.c)^F{L(f.ln[0])^L(f.ln[1])^L(f.ln[4]),L(f.ln[2])^L(f.ln[3])^L(f.ln[5])})<<8;
 memset(t,0,sizeof t); R(k,TQ){y[0]=1; R(i,14)R(j,1<<i)y[j+(1<<i)]=pw_b16(y[j],pw_wb[r->x[k]>>i]); R(i,KZ)t[i]^=pw_mul(nu[k],pw_phib(y[i]));}
 std::vector<F> v(G.w.size()); R(i,v.size()){Wire&w=G.w[i]; F s=w.t==0?mp(w.map,L(w.ln[0])^L(w.ln[1]),L(w.ln[2])^L(w.ln[3])):w.t==1?kf(G.kc[w.k]):w.t==2?P[w.k]:w.t==3?A[w.k]^mp(w.map,Rr[w.src],0):t[w.k]; R(j,w.nx)s^=v[G.X[w.x0+j]]; R(j,w.nl)s^=pw_mul(kf(G.kc[G.L[w.l0+j].c]),v[G.L[w.l0+j].w]); R(j,w.np)s^=pw_mul(v[G.P[w.p0+j].u],v[G.P[w.p0+j].v]); v[i]=s;}
 F s=v[G.az.back()]; R(i,G.az.size()-1)if(i<TQ)s^=pw_mul(nu[i],v[G.az[i]]); else e|=nz(v[G.az[i]])<<fb[i]; return e|nz(s)<<5;}
int main(int c,char**a){pw_init(); G.file(a[1],0); char s[300]; sprintf(s,"%s.fam",a[1]); FILE*f=fopen(s,"r"); while(fscanf(f,"%s",s)>0)fb.push_back(!strcmp(s,"digest")?0:!strncmp(s,"check",5)?s[5]-'0':!strncmp(s,"name",4)||*s=='y'?7:8); R(i,TQ)nu[i]=rn(); if(SD>7){pw_kap=rn(); R(i,640){K&m=G.mp.end()[-1-i]; F y=pw_mul(kf(m),pw_kap); m=(K)y[1]<<64|y[0];}}
 int be=G.beta,M=m3(be),N=0,bad=0,n=atoi(a[3]),acc=0,dif=0; long st=stride(be),o[9]={0,B_PORT+320,B_G,B_P1,B_V(M),B_Z(M),B_N(M),B_C(be,0),blen(be)}; u8*b=(u8*)aligned_alloc(64,1<<21); Rec*r=(Rec*)b; u8*B=(u8*)(r+1); f=fopen(a[2],"rb"); for(;fread(b,st,1,f);N++){int x=run(r,B),y=check(r,B); bad+=!!x; dif+=x!=(y&~96|!!(y&96)<<5);}
 R(i,n){fseek(f,st*(i/8%N),0); fread(b,st,1,f); int k=i%8; B[o[k]+random()%(o[k+1]-o[k])]^=1<<random()%8; int x=run(r,B),y=check(r,B); acc+=!x; dif+=x!=(y&~96|!!(y&96)<<5);} printf("program: %d run, %d refused; flips %d accepted %d masks differ %d\n",N,bad,n,acc,dif); return acc||dif;}
