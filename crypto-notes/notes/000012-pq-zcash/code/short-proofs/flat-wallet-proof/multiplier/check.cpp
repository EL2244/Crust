// check.cpp: runs the verifier's program on records. check program t records reps (accepted records, time) | f records i [first step] (byte flips in record i)
extern "C"{
#include "field.h"
}
#include "program.h"
#include <map>
using std::vector;typedef uint32_t u32;static Prog G;static vector<u64>L;static vector<K>W;static vector<LM*>MP;
static u64 lane(u32 l){return l==NOL?0:L[l];}
static int hashes(const u8*r){for(HOp&o:G.h)switch(o.t){
  case 0:{u64 x=0;memcpy(&x,r+o.a,o.c&15);L[o.d]=x^lane(o.b);}break;
  case 1:L[o.d]=o.c^lane(o.a)^lane(o.b);break;
  case 2:{u64 s[25],*p=&L[50*o.d];for(int i=0;i<25;i++)s[i]=p[2*i];kp(s,24);for(int i=0;i<25;i++)p[2*i+1]=s[i];}break;
  case 3:if(L[o.a]>>o.c&1)for(int i=0;i<8;i+=2)std::swap(L[o.d+i],L[o.b+i]);break;
  case 5:L[o.d]=o.c^(L[o.a]>>(o.b&63)&(1<<(o.b>>8))-1);break;
  default:if(memcmp(&L[o.a],r+o.b,8))return 0;}return 1;}
static int rows(const u8*r){for(u32 i=0;i<G.w.size();i++){Wire&w=G.w[i];F a=F0;switch(w.t){
   case 0:a=_mm_set_epi64x(lane(w.ln[2])^lane(w.ln[3]),lane(w.ln[0])^lane(w.ln[1]));if(w.map)a=lm_ap(MP[w.map],a);break;
   case 1:a=uf(G.kc[w.k]);for(u32 j=0;j<w.nx;j++)a^=uf(W[G.X[w.x0+j]]);for(u32 j=0;j<w.nl;j++)a^=fm(uf(W[G.L[w.l0+j].w]),uf(G.kc[G.L[w.l0+j].c]));for(u32 j=0;j<w.np;j++)a^=fm(uf(W[G.P[w.p0+j].u]),uf(W[G.P[w.p0+j].v]));break;
   case 2:a=_mm_loadl_epi64((F*)(r+8*w.k));break;
   default:a=uf(W[w.src]);if(w.op)a=fz(a)?F1:finv(a);L[w.ln[0]]=a[0];L[w.ln[2]]=a[1];}W[i]=fu(a);}
 for(u32 a:G.az)if(W[a])return 0;return 1;}
static int check(const u8*r){return hashes(r)&&rows(r);}
int main(int c,char**a){f_init();G.file(a[1],0);L.resize(50*(G.ncall+(G.nhint+11)/12));W.resize(G.w.size());for(u32 m=0;m<G.mp.size()/128;m++)MP.push_back(new LM),lm_make(MP[m],(F*)&G.mp[128*m]);
 FILE*f=fopen(a[3],"rb");fseek(f,0,2);int n=(ftell(f)-48)/G.rec,k=atoi(a[4]),ok=0,t=0;fseek(f,48,0);vector<u8>R((long)n*G.rec+8);fread(&R[0],G.rec,n,f);
 if(*a[2]=='t'){double q=now();for(int i=0;i<n*k;i++)ok+=check(&R[(long)i%n*G.rec]);return printf("record %u B; accepted %d/%d; %.2f ms a record\n",G.rec,ok,n*k,(now()-q)/n/k),ok<n*k;}
 u8*r=&R[(long)k*G.rec];srand(k);for(long p=c>5?atoi(a[5]):0;p<G.rec;p+=c>6?atoi(a[6]):1,t++){int b=1<<rand()%8;r[p]^=b;if(check(r))ok++,printf("accepted: byte %ld\n",p);r[p]^=b;}printf("flips accepted %d of %d; honest again %d\n",ok,t,check(r));return!!ok;}
