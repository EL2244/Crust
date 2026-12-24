// loading a leaf program; its phases 1 and 2 on eight records at a time
#include <immintrin.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#include <sys/mman.h>
#include <algorithm>
#include <queue>
#include "program.h"
#include "codec.h"
extern "C"{
#include "params.h"
}
#include "field8.h"
#define PD 10 // prefetch distance
#define PF(p) _mm_prefetch((char*)(p),_MM_HINT_T0),_mm_prefetch((char*)(p)+64,_MM_HINT_T0)
using std::vector;enum{ST=CH*1600};
#ifdef THREE_TREES
#define NSTEP DC.d[7] // entries of DC.NN, the steps whose nonce the decoder searches
#else
#define NSTEP DC.d[9]
#endif
static Prog G;static int LN,n,ng,NWI,DM,nd,adm=1,drop;static u8*RS,pd[32];static long ro[4096];static V*IN,*OUT,BI[8];static E*WV;static vector<u32>ix,ord;static vector<u8>dp;
struct Mp{V m[32];int na;u8 by[16];};static Mp*MP;static F*KCf;
struct Lv{vector<u32>u,t0,tv,tw,ops,pull,cv;long of;};static long NOP;static vector<u32>d0,dd;static E*WS;static int NSL;static vector<u8>isz;
struct C3{u64 l,h,m,p;};AI void mcb(Ac*c,E a,const C3*k){V y=_mm512_broadcast_i32x4(*(F*)k),z=_mm512_set1_epi64(k->m),x=vx(a.l,a.h);c->l0=vx(c->l0,CL(a.l,y,0));c->l1=vx(c->l1,CL(a.l,y,1));c->h0=vx(c->h0,CL(a.h,y,0x10));c->h1=vx(c->h1,CL(a.h,y,0x11));c->m0=vx(c->m0,CL(x,z,0));c->m1=vx(c->m1,CL(x,z,1));}
AI void mcb2(Ac*c,E a,const C3*k,E b){V y=_mm512_broadcast_i32x4(*(F*)k),z=_mm512_set1_epi64(k->m),x=vx(a.l,a.h),u=_mm512_broadcast_i32x4(*(F*)(k+1)),v=_mm512_set1_epi64(k[1].m),w=vx(b.l,b.h);c->l0=vx3(c->l0,CL(a.l,y,0),CL(b.l,u,0));c->l1=vx3(c->l1,CL(a.l,y,1),CL(b.l,u,1));c->h0=vx3(c->h0,CL(a.h,y,0x10),CL(b.h,u,0x10));c->h1=vx3(c->h1,CL(a.h,y,0x11),CL(b.h,u,0x11));c->m0=vx3(c->m0,CL(x,z,0),CL(w,v,0));c->m1=vx3(c->m1,CL(x,z,1),CL(w,v,1));}
AI void mac2(Ac*c,E a,E b,E d,E e){V x=vx(a.l,a.h),y=vx(b.l,b.h),z=vx(d.l,d.h),w=vx(e.l,e.h);c->l0=vx3(c->l0,CL(a.l,b.l,0),CL(d.l,e.l,0));c->l1=vx3(c->l1,CL(a.l,b.l,0x11),CL(d.l,e.l,0x11));c->h0=vx3(c->h0,CL(a.h,b.h,0),CL(d.h,e.h,0));c->h1=vx3(c->h1,CL(a.h,b.h,0x11),CL(d.h,e.h,0x11));c->m0=vx3(c->m0,CL(x,y,0),CL(z,w,0));c->m1=vx3(c->m1,CL(x,y,0x11),CL(z,w,0x11));}
AI C3 c3(F a){return (C3){(u64)a[0],(u64)a[1],(u64)(a[0]^a[1]),0};}static C3*KC3;static Lv LV[34];
static long fl_l=-1;static int fl_p=-1,fl_c,fl_b,fl_m;// test: flip bit fl_b of lane fl_l, client fl_c; mode 0 at the write (all later values follow), 1 after phase 2 (only Out follows)
AI V&ln(V*I,V*O,u32 l){V*p=l&1?O:I;return p[l/2];}AI V lz(V*I,V*O,u32 l){return l==NOL?ZE:ln(I,O,l);}
AI E apm(E a,const Mp*m){V l=ZE,h=ZE;for(int i=0;i<m->na;i++){int b=m->by[i];V x=_mm512_permutexvar_epi8(BI[b&7],b&8?a.h:a.l);l=vx(l,AF(x,m->m[2*i]));h=vx(h,AF(x,m->m[2*i+1]));}return (E){PB(l),PB(h)};}
static void load(const char*p){G.file(p,0);{FILE*f=fopen(p,"rb");fseek(f,0,2);long s=ftell(f);rewind(f);u8*b=(u8*)malloc(s);fread(b,1,s,f);fclose(f);b3(pd,32,b,s);free(b);}
 if((G.ncall+63)/64!=CHL||G.ncall+(G.nhint+11)/12>64*CH){puts("layout");exit(1);}u8 b[64];for(int i=0;i<64;i++)b[i]=i%8*8+i/8;PM=VL(b);for(int j=0;j<8;j++){for(int i=0;i<64;i++)b[i]=i%8*8+j;BI[j]=VL(b);}
 int nm=G.mp.size()/128,N=G.w.size();MP=(Mp*)big(sizeof(Mp)*(nm+1));KCf=(F*)G.kc.data();for(int m=0;m<nm;m++)for(int y=0;y<16;y++){K o=0,*c=&G.mp[128*m+8*y];for(int i=0;i<8;i++)o|=c[i];if(o){int a=MP[m].na++;MP[m].by[a]=y;for(int q=0;q<16;q++)((u64*)(MP[m].m+2*a))[q]=mbyte((F*)c,q);}}
 vector<u8>nd(N);dp.resize(N);ix.assign(N,0);for(u32 a:G.az)nd[a]=1;for(int i=N;i--;){Wire&w=G.w[i];if(w.t==3){nd[i]=nd[w.src]=1;if(w.op>1||w.k||w.map)abort();}if(nd[i]&&w.t==1){for(u32 j=0;j<w.nx;j++)nd[G.X[w.x0+j]]=1;for(u32 j=0;j<w.nl;j++)nd[G.L[w.l0+j].w]=1;for(u32 j=0;j<w.np;j++)nd[G.P[w.p0+j].u]=nd[G.P[w.p0+j].v]=1;}}
 struct T3{u32 u,v,w;};vector<T3>tm[34];long nx=0,nl=0,nv=0;
#define CK(x) if((x)>=i)abort();
 for(int i=0;i<N;i++)if(nd[i]){Wire&w=G.w[i];ix[i]=NWI++;ord.push_back(i);int d=0;if(w.t==1){nx+=w.nx;nl+=w.nl;for(u32 j=0;j<w.nx;j++){u32 x=G.X[w.x0+j];CK(x)d=std::max<int>(d,dp[x]);}for(u32 j=0;j<w.nl;j++){u32 x=G.L[w.l0+j].w;CK(x)d=std::max<int>(d,dp[x]);}
  for(u32 j=0;j<w.np;j++){PT q=G.P[w.p0+j];CK(q.u)CK(q.v)int l=1+std::max(dp[q.u],dp[q.v]);if(l>32)abort();tm[l].push_back({q.u,q.v,(u32)i});d=std::max(d,l);}}else nv+=w.map!=0;dp[i]=d;DM=std::max(DM,d);}
 for(int j=NWI;j--;)if(G.w[ord[j]].t==1)LV[dp[ord[j]]].pull.push_back(ord[j]);printf("calls %d hints %d wires %d/%d xor %ld cmul %ld mapped %ld maps %d az %ld fx %ld CH %d/%d; level:terms/entries/operands",G.ncall,G.nhint,NWI,N,nx,nl,nv,nm,G.az.size(),G.fx.size(),CHL,CH);
 for(int l=1;l<=DM;l++){auto&t=tm[l];Lv&L=LV[l];vector<vector<u32>>ad(N);vector<u32>dg(N),ow(t.size(),NOL);for(u32 j=0;j<t.size();j++){ad[t[j].u].push_back(j);if(t[j].v!=t[j].u)ad[t[j].v].push_back(j);}std::priority_queue<std::pair<int,int>>q;for(int i=0;i<N;i++)if(dg[i]=ad[i].size())q.push({dg[i],-i}),L.ops.push_back(i);
  while(q.size()){auto[d,i]=q.top();q.pop();i=-i;if(!dg[i])continue;if(d!=dg[i]){q.push({dg[i],-i});continue;}for(u32 j:ad[i])if(ow[j]==NOL){ow[j]=i;dg[t[j].u^t[j].v^i]--;}dg[i]=0;L.u.push_back(i);}
  std::sort(L.u.begin(),L.u.end());for(u32 i:L.u){L.t0.push_back(L.tv.size());for(u32 j:ad[i])if(ow[j]==i)L.tv.push_back(t[j].u^t[j].v^i),L.tw.push_back(t[j].w);}L.t0.push_back(L.tv.size());printf(" %d:%ld/%ld/%ld",l,t.size(),L.u.size(),L.ops.size());
  vector<u32>ps(N,NOL);L.ops.clear();for(u32 i:L.u)ps[i]=L.ops.size(),L.ops.push_back(i);for(u32 i:L.tv){if(ps[i]==NOL)ps[i]=L.ops.size(),L.ops.push_back(i);L.cv.push_back(ps[i]);}for(int i=0;i<40;i++)L.cv.push_back(0);L.of=NOP;NOP+=L.ops.size();}
 {vector<vector<u32>>d(N);for(int l=1;l<=DM;l++)for(u32 i=0;i<LV[l].ops.size();i++)d[LV[l].ops[i]].push_back(LV[l].of+i);for(u32 i:ord){d0.push_back(dd.size());for(u32 x:d[i])dd.push_back(x);}d0.push_back(dd.size());}
 vector<int>la(N,-1);auto us=[&](int i,auto f){Wire&w=G.w[i];if(w.t==3)f(w.src);if(w.t==1){for(u32 j=0;j<w.nx;j++)f(G.X[w.x0+j]);for(u32 j=0;j<w.nl;j++)f(G.L[w.l0+j].w);for(u32 j=0;j<w.np;j++)f(G.P[w.p0+j].u),f(G.P[w.p0+j].v);}};
 for(u32 i:ord)us(i,[&](u32 x){la[x]=i;});
#ifdef THREE_TREES
 for(u32 s=0,k=0;s<NPH;s++)for(;k<DC.PH[s][3];k++)if(u32 e=DC.EX.at(k);e!=NOL){if(e>=DC.PH[s][1]||!nd.at(e))abort();if(la[e]<(int)DC.PH[s][1])la[e]=N;} // a wire that the decoder reads keeps its slot up to the stop
#endif
 vector<u32>fr;NSL=1;for(u32 i:ord){us(i,[&](u32 x){if(la[x]==i)la[x]=-2,fr.push_back(ix[x]);});if(la[i]<0)ix[i]=0;else if(fr.size())ix[i]=fr.back(),fr.pop_back();else ix[i]=NSL++;}
 isz.assign(N,0);for(u32 j:G.az)isz[j]=1;KC3=(C3*)big(32*G.kc.size());for(u32 i=0;i<G.kc.size();i++)KC3[i]=c3(KCf[i]);WS=(E*)big(128L*NSL);printf("; slots %d stored %ld\n",NSL,NOP);}
#include "keccak8.h"
static int nost;
static __attribute__((noinline,hot)) int ph1(int g,u32 h0=0,u32 h1=NOL){V*I=IN+(size_t)g*ST,*O=OUT+(size_t)g*ST,of=VL(ro+8*g);int bad=0,fl=fl_l>=0&&!fl_m&&fl_c/8==g;
 u32 ni=0;if(h1==NOL)h1=G.h.size(),ni=NSTEP;else while(DC.NN[ni]<h0)ni+=4;for(u32 h=h0;h<h1;h++){HOp&o=G.h[h];if(ni<NSTEP&&DC.NN[ni]==h){bad|=dc_N8(I+25*o.d,O+25*o.d,DC.NN[ni+3]);_mm512_i64scatter_epi32(RS+DC.NN[ni+2],of,_mm512_cvtepi64_epi32(I[25*o.d+20]),1);ni+=4;continue;}switch(o.t){case 0:{V x=_mm512_i64gather_epi64(of,RS+o.a,1);int b=o.c&15;if(b<8)x&=_mm512_set1_epi64((1ULL<<8*b)-1);ln(I,O,o.d)=vx(x,lz(I,O,o.b));}break;
  case 1:ln(I,O,o.d)=vx3(_mm512_set1_epi64(o.c),lz(I,O,o.a),lz(I,O,o.b));break;
  case 2:{if(fl&&fl_l/50==o.d)((u64*)&ln(I,O,fl_l))[fl_c&7]^=1ULL<<fl_b;V s[25];memcpy(s,I+25*o.d,1600);kp8(s,HR);memcpy(O+25*o.d,s,1600);}break;
  case 3:{__mmask8 k=_mm512_test_epi64_mask(ln(I,O,o.a),_mm512_set1_epi64(1ULL<<o.c));V*p=I+o.d/2,*q=I+o.b/2;for(int i=0;i<4;i++){V a=p[i],b=q[i];p[i]=_mm512_mask_blend_epi64(k,a,b);q[i]=_mm512_mask_blend_epi64(k,b,a);}}break;
  case 5:ln(I,O,o.d)=_mm512_set1_epi64(o.c)^_mm512_srli_epi64(ln(I,O,o.a),o.b&63)&_mm512_set1_epi64((1<<(o.b>>8))-1);break;
  default:bad|=_mm512_cmpneq_epi64_mask(ln(I,O,o.a),_mm512_i64gather_epi64(of,RS+o.b,1));}}return bad;}
static vector<u32>cX;static vector<LT>cL;static vector<PT>cP;// operand lists on compact indices
static E hr;static __attribute__((noinline)) void hnt(const Wire&w,V*I,V*O,E*W,int fl){E r=W[ix[w.src]];if(w.op==1){__mmask8 z=_mm512_testn_epi64_mask(r.l|r.h,r.l|r.h);r.l=_mm512_mask_blend_epi64(z,r.l,_mm512_set1_epi64(1));r=einv(r);}
   if(fl&&(fl_l==w.ln[0]||fl_l==w.ln[2]))((u64*)&r)[(fl_l==w.ln[2])*8+(fl_c&7)]^=1ULL<<fl_b;ln(I,O,w.ln[0])=r.l;ln(I,O,w.ln[2])=r.h;hr=r;}
static vector<Wire>cw;// wires in order; dep=az flag, ev=stores
static __attribute__((noinline,hot)) int ph2(int g,int j0=0,int j1=-1){if(j1<0)j1=NWI;V*I=IN+(size_t)g*ST,*O=OUT+(size_t)g*ST,of=VL(ro+8*g);E*W=WS,*D=WV+(size_t)g*NOP;V z=ZE;int fl=fl_l>=0&&!fl_m&&fl_c/8==g;static vector<u32>sv;if(cw.empty()){sv.clear();for(int j=0;j<NWI;j++){Wire w=G.w[ord[j]];w.dep=isz[ord[j]];w.ev=nost?0:d0[j+1]-d0[j];cw.push_back(w);sv.push_back(ix[ord[j]]);}cw.resize(NWI+32,Wire{1});}const u32*sl=sv.data(),*q=dd.data()+d0[j0],*pX=cX.data();const LT*pL=cL.data();const PT*pP=cP.data();const Wire*cq=cw.data();
 for(int j=j0;j<j1;j++){const Wire&w=cq[j],&y=cq[j+12];if(!y.t)for(int i=0;i<4;i++)if(y.ln[i]!=NOL)_mm_prefetch((char*)&ln(I,O,y.ln[i]),_MM_HINT_T0);E r;
switch(w.t){
  case 0:r=(E){vx(lz(I,O,w.ln[0]),lz(I,O,w.ln[1])),vx(lz(I,O,w.ln[2]),lz(I,O,w.ln[3]))};if(w.map)r=apm(r,MP+w.map);break;
  case 1:{r=eb(KCf[w.k]);const u32*x=pX+w.x0;for(u32 i=0;i<w.nx;i++)PF(W+x[i+PD]),r=ex(r,W[x[i]]);if(w.nl|w.np){Ac a=A0;const LT*l=pL+w.l0;for(u32 i=0;i<w.nl;i++)PF(W+l[i+PD].w),mcb(&a,W[l[i].w],KC3+l[i].c);const PT*p=pP+w.p0;u32 i=w.np&1;if(i)PF(W+p[PD].u),PF(W+p[PD].v),mac(&a,W[p->u],W[p->v]);for(;i<w.np;i+=2)PF(W+p[i+PD].u),PF(W+p[i+PD].v),PF(W+p[i+PD+1].u),PF(W+p[i+PD+1].v),mac2(&a,W[p[i].u],W[p[i].v],W[p[i+1].u],W[p[i+1].v]);r=ex(r,red(a));}}break;
  case 2:r=(E){_mm512_i64gather_epi64(of,RS+8*w.k,1),ZE};break;
  default:hnt(w,I,O,W,fl);r.l=hr.l;r.h=hr.h;}
  V*o=(V*)(W+sl[j]);_mm512_store_si512(o,r.l);_mm512_store_si512(o+1,r.h);for(int i=w.ev;i--;q++)_mm512_stream_si512(&D[*q].l,r.l),_mm512_stream_si512(&D[*q].h,r.h);if(w.dep)z=_mm512_ternarylogic_epi64(z,r.l,r.h,0xfe);}
 _mm_sfence();return _mm512_test_epi64_mask(z,z);}

// after load: operand lists on slots, range checks, and buffers for ng groups of eight records
static void prepare(){cX=G.X;cL=G.L;cP=G.P;for(auto&x:cX)x=ix[x];for(auto&x:cL)x.w=ix[x.w];for(auto&x:cP)x.u=ix[x.u],x.v=ix[x.v];for(int i=0;i<64;i++)cX.push_back(0),cL.push_back({0,0}),cP.push_back({0,0});
 auto mk=[&](const u32*l,int k){for(int i=0;i<k;i++)if(l[i]!=NOL&&(l[i]>=2*ST||l[i]&1&&l[i]/50>=G.ncall))abort();};for(auto&f:G.fx)mk(f.ln,6);for(u32 i:ord)if(G.w[i].t%3==0)mk(G.w[i].ln,4);else if(G.w[i].t==2&&G.w[i].k>=G.npub)abort();if(G.npub!=4&&G.npub!=8)abort();
 IN=(V*)big(64L*ST*ng);OUT=(V*)big(64L*ST*ng);WV=(E*)big(nost?8192:128L*NOP*ng+8192);}

static u8*WR;static vector<u8>dn; // WR: wire forms; dn: record is decoded
static int expand(int g){long*r=ro+8*g;int m=0;if(WR)for(int i=0;i<8;i++)if(!dn[r[i]/G.rec])dn[r[i]/G.rec]=1,m|=1<<i,dc_cod(RS+r[i],WR+r[i]/G.rec*DC.wl,0);return m;}
static void outs(int g,int slot,int i,u64*o){for(int l=0;l<25;l++)o[l]=OUT[(size_t)g*ST+25*slot+l][i];}
static int upto(u32 w){return std::lower_bound(ord.begin(),ord.end(),w)-ord.begin();}
#ifdef THREE_TREES
// opens the decoder's file, before load; pin = B3(B3(program) | B3(.dec)) in hex, as for check
static void decoder(const char*p,const char*pin){u8 d[96];char s[300];void*b;long n;for(int i=0;i<2;i++){snprintf(s,300,i?"%s.dec":"%s",p);FILE*f=fopen(s,"rb");if(!f)abort();fseek(f,0,2);b=malloc(n=ftell(f));rewind(f);if(!fread(b,n,1,f))abort();fclose(f);b3(d+32*i,32,b,n);if(!i)free(b);}
 b3(d+64,32,d,64);for(int i=0;i<32;i++)sprintf(s+2*i,"%02x",d[64+i]);if(!pin||strcmp(s,pin))printf("pin %s\n",s),exit(4);dc_init(fmemopen(b,n,"rb"));free(b);}
// record i of group g -> wire; the positions come from a run of phase 1
static void encode(int g,int i,u8*w){u64 o[50];outs(g,DC.PH[1][2],i,o);outs(g,DC.PH[4][2],i,o+25);dc_cod(RS+ro[8*g+i],w,o);}
// the program on group g; it stops NPH times for the decoder, which fills in what the wires omit. Returns the refused records
static int phw(int g){int m=expand(g),b=0,j=0;if(!m)return b=ph1(g),b|ph2(g);u32 h=0,k=0;
 for(int s=0;s<NPH;s++){u32*p=DC.PH[s];int q=upto(p[1]);b|=ph1(g,h,p[0]);b|=ph2(g,j,q);h=p[0];j=q;
  for(int i=0;i<8;i++)if((m&~b)>>i&1){static F e[8192];u64 o[25];for(u32 x=k;x<p[3];x++)e[x-k]=DC.EX[x]==NOL?F0:eg(WS+ix[DC.EX[x]],i);outs(g,p[2],i,o);b|=!dc_P(s,RS+ro[8*g+i],e,o)<<i;}k=p[3];if(b==255)return b;}
 b|=ph1(g,h,G.h.size());return b|ph2(g,j);}
#else
static void decoder(const char*p,const char*){dc_init(p);}
static void encode(int g,int i,u8*w){dc_cod(RS+ro[8*g+i],w,1);}
static int phw(int g){long*r=ro+8*g;int m=expand(g),b;if(!m)return b=ph1(g),b|ph2(g);u32*d=DC.d;int jA=upto(d[2]),jB=upto(d[5]);b=ph1(g,0,d[1]);b|=ph2(g,0,jA);for(int i=0;i<8;i++)if(m>>i&1){F v=eg(WS+ix[d[0]],i);dc_A(RS+r[i],&v);}b|=ph1(g,d[1],d[4]);b|=ph2(g,jA,jB);
 for(int i=0;i<8;i++)if((m&~b)>>i&1){static F e[8192];u64 o[25];for(u32 k=0;k<DC.EX.size();k++)e[k]=DC.EX[k]==NOL?F0:eg(WS+ix[DC.EX[k]],i);outs(g,d[7],i,o);b|=!dc_B(RS+r[i],e,o)<<i;}b|=ph1(g,d[4]);return b|ph2(g,jB);}
#endif
