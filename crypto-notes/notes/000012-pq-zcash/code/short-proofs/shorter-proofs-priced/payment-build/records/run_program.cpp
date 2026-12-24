// run_program program file n [forge] : runs the row program on each (Rec | body), then on n flipped ones; the families of false rows must be the mask of common.h
// forge, on simulated records: bodies and lanes that break one test and meet all others; and a count of the input lanes that nothing fixes
#include "common.h"
#include "program.h"
static Prog G; static std::vector<int> fb; static F nu[128]; static F kf(K k){return F{(u64)k,(u64)(k>>64)};}
static F mp(u32 m,u64 a,u64 b){K s=0; const K*p=&G.mp[128*m]; for(;a;a&=a-1)s^=p[__builtin_ctzll(a)]; for(;b;b&=b-1)s^=p[64+__builtin_ctzll(b)]; return kf(s);}
static int turn,pt,high; static u8 last[64]; // a false witness: path pt turns the other way at these levels; a bit above the last nonce. last: output of that call
static int run(const Rec*r,const u8*B){static u8*x=(u8*)aligned_alloc(64,1<<21); static F t[YK+1024]; int be=G.beta,e=0; F*P=(F*)x; Ent*T=(Ent*)(P+G.npub); u16*q=(u16*)(T+64*nb(be)); pw_pub(r,P); pw_big(r,T); memcpy(q,r->x,128); q[pt]^=turn; long at=(u8*)(q+160)-x+B_N(m3(be))+24; u32 end=0; memcpy(q+160,B,blen(be));
 std::vector<u64> l(50*G.ncall); auto L=[&](u32 i){return i==NOL?0:l[i];}; for(auto&h:G.h){u64 a[25]={}; if(h.t==0)memcpy(a,x+h.a,h.c),l[h.d]=*a^L(h.b); if(h.t==0&&h.a==at)l[h.d]^=(u64)high<<40,end=h.d/50; if(h.t==1)l[h.d]=h.c^L(h.a)^L(h.b); if(h.t==2){R(i,25)a[i]=l[50*h.d+2*i]; kp(a); R(i,25)l[50*h.d+2*i+1]=a[i];} if(h.t==3&&x[h.a+h.c/8]>>h.c%8&1)R(i,8)std::swap(l[h.d+2*i],l[h.b+2*i]);}
 R(i,8)memcpy(last+8*i,&l[50*end+2*i+1],8);
 for(auto&f:G.fx)e|=nz(kf(f.c)^F{L(f.ln[0])^L(f.ln[1])^L(f.ln[4]),L(f.ln[2])^L(f.ln[3])^L(f.ln[5])})<<8;
 pw_msgw(r,nu,t);
 std::vector<F> v(G.w.size()); R(i,v.size()){Wire&w=G.w[i]; F s=w.t==0?mp(w.map,L(w.ln[0])^L(w.ln[1]),L(w.ln[2])^L(w.ln[3])):w.t==1?kf(G.kc[w.k]):w.t==2?P[w.k]:w.t==3?mp(w.map,T[w.k>>6].R[w.k&63],0):w.t==5?T[w.k>>3].W[w.k&7]:t[w.k]; R(j,w.nx)s^=v[G.X[w.x0+j]]; R(j,w.nl)s^=pw_mul(kf(G.kc[G.L[w.l0+j].c]),v[G.L[w.l0+j].w]); R(j,w.np)s^=pw_mul(v[G.P[w.p0+j].u],v[G.P[w.p0+j].v]); v[i]=s;}
 F s=v[G.az.back()]; R(i,G.az.size()-1)if(i<2*TQ)s^=pw_mul(nu[i<TQ?i:64+i-TQ],v[G.az[i]]); else e|=nz(v[G.az[i]])<<fb[i]; return e|nz(s)<<5;}
static void forge(FILE*f,long st){u8*b=(u8*)aligned_alloc(64,1<<21); Rec*r=(Rec*)b; u8*B=(u8*)(r+1); int be=G.beta,M=m3(be); static F P[9216]; long S=B_S(be),C=B_C(be,0);
 auto go=[&](const char*s,int n,auto g){fseek(f,st*n,0); fread(b,st,1,f); g(); printf(" %s %x/%x",s,run(r,B),check(r,B)); turn=high=0;}; printf("one test broken, masks of program / Check:"); // record 0 has p = 0, record 1 has p = 1
 go("none",0,[&]{fit(r,B);}); R(i,7)go("digest",0,[&]{r->d[i][i&1?0:C_WD-1]^=128;}); go("subroot",0,[&]{u8 d[7][64]; B[S+64*(r->x[3]>>10)+63]^=1; digests(r,B,d); R(i,7)memcpy(r->d[i],d[i],C_WD);});
 go("1",0,[&]{B[B_PORT+640]^=1; seal(r,B);}); go("2a",0,[&]{B[B_P1+80]^=1; seal(r,B);}); go("2b",0,[&]{B[B_P2+80]^=1; seal(r,B);}); go("3",0,[&]{B[B_P3+16*150]^=1; seal(r,B);});
 go("4",0,[&]{B[B_V(M)+16*K0+16]^=1; pw_pub(r,P); put(B,B_P3,150,pw_mul(kd(B,B_P3,P+PX3,n3(M))^gate(r,B,P),pw_inv(P[PX3+150]))); seal(r,B);});
 go("z",0,[&]{B[B_Z(M)]^=8; seal(r,B);}); go("omega",0,[&]{B[B_W(be)+16*(TQ-1)+5]^=1;}); go("residue",0,[&]{B[B_P1-1]^=1; seal(r,B);});
 R(i,4)go("name",1,[&]{r->nf[i/2][i%2][i&1?0:31]^=1;}); go("a",0,[&]{r->a[16]^=1;}); go("unread name",0,[&]{r->nf[1][1][0]^=1;}); go("strata",0,[&]{r->x[1]=r->x[0];}); R(i,2)go("y1",0,[&]{B[B_PORT+128+127*i]^=1; fit(r,B);});
 go("idle",0,[&]{B[C+2*SF+2]=1; fit(r,B);}); go("idle",0,[&]{long i=C+C0; while(!dropped(be,i))i++; B[i]=1; fit(r,B);});
 R(l,10)go("path",0,[&]{pt=l*(TQ-1)/9; u8 d[7][64],*s=B+S+64*(r->x[pt]>>10); r->x[pt]^=turn=1<<l; path(r,B,pt,s); r->x[pt]^=turn; digests(r,B,d); R(i,7)memcpy(r->d[i],d[i],C_WD);}); go("nonce",0,[&]{high=1; run(r,B); memcpy(r->d[6],last,C_WD);}); puts("");
 std::vector<u8> k(50*G.ncall); for(auto&h:G.h)if(h.t<2)k[h.d]=h.t?2:h.c==8?1:3; for(auto&h:G.h)if(h.t==0&&h.c<8)k[h.d]=3; for(auto&h:G.h)if(h.t==3)R(i,8)k[h.d+2*i]=3; for(auto&x:G.fx)for(int i:{0,2})if(x.ln[i]!=NOL)k[x.ln[i]]=4;
 int n[5]={},m[3]={}; R(i,25*G.ncall)n[k[2*i]]++; std::vector<u8> u(blen(be)); for(auto&h:G.h)if(!h.t)R(i,h.c)u[h.a+i-(G.rec-(blen(be)+7&-8))]++; R(i,blen(be))m[u[i]>1?2:u[i]||dropped(be,i)]++;
 printf("input lanes: %d of the body, %d under rows for paths and nonces, %d under lane rows, %d free; bytes of the body read twice %d, unread %d\n",n[1],n[3],n[4],n[0]+n[2],m[2],m[0]);}
int main(int c,char**a){pw_init(); G.file(a[1],0); char s[300]; sprintf(s,"%s.fam",a[1]); FILE*f=fopen(s,"r"); while(fscanf(f,"%s",s)>0)fb.push_back(!strcmp(s,"digest")||!strcmp(s,"subroot")?0:!strncmp(s,"check",5)?s[5]-'0':!strcmp(s,"idle")?9:!strcmp(s,"path")||!strcmp(s,"noncepad")?8:7); R(i,128)nu[i]=F{(u64)random()<<32^random(),(u64)random()<<32^random()};
 int be=G.beta,M=m3(be),N=0,bad=0,n=atoi(a[3]),acc=0,dif=0; long st=stride(be),o[11]={0,B_PORT+1056,B_G,B_P1,B_V(M),B_Z(M),B_N(M),B_C(be,0),B_S(be),B_W(be),blen(be)}; u8*b=(u8*)aligned_alloc(64,1<<21); Rec*r=(Rec*)b; u8*B=(u8*)(r+1); f=fopen(a[2],"rb"); for(;fread(b,st,1,f);N++)bad+=!!run(r,B);
 R(i,n){fseek(f,st*(i/10%N),0); fread(b,st,1,f); int k=i%10; long j; int w; do{j=o[k]+random()%(o[k+1]-o[k]); w=1; R(e,8)w&=dropped(be,j-(j<o[7]?j:j-o[7])%8+e);}while(w); B[j]^=1<<random()%8; // lanes that are dropped whole are constants of the program
  int x=run(r,B),y=check(r,B); acc+=!x; dif+=x!=(y&~96|!!(y&96)<<5);} printf("program: %d run, %d refused; flips %d accepted %d masks differ %d\n",N,bad,n,acc,dif); if(c>4)forge(f,st);}
