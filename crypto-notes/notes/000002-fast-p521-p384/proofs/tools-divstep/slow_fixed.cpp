// Slow inputs for a fixed modulus of b bits; not trusted.  The parities of the first b steps are chosen so that the pair
// shrinks slowly; many such inputs are then run on, and dropped as soon as they fall behind.
//     g++ -O2 -march=native -fopenmp slow_fixed.cpp -lgmpxx -lgmp
//     ./a.out half  MODULUS_IN_HEX 5 0.3 300000 0.11 900 2     (rule, modulus, exponent of the potential, drop level,
//     ./a.out three MODULUS_IN_HEX 3 0.3 400000 0.75 600 2      prefixes, slack, seconds, seed)
// On 40 threads these runs try about 2^36 and 2^33 inputs; they do not repeat exactly.
// Prints the last step with |f| != 1 ("unit") and with g != 0 ("zero") for each new record.
#include <bits/stdc++.h>
#include <gmpxx.h>
#include <omp.h>
using namespace std; typedef unsigned long long u64; typedef long long i64; typedef unsigned __int128 u128; typedef __int128 i128;
struct Kind{int s,t,i,o;}; string rule; int P;
Kind pub(int a,int i){return {a?1:-1,a?1:-1,i,0};}
Kind three(int k){k%=3;return k==0?pub(0,0):k==1?pub(0,1):pub(1,1);}
Kind kind(int k){ if(rule=="half")return {-1,1,1,0}; if(rule=="three")return three(k); if(rule=="fifty")return k%50==49?pub(1,1):three(k%50); abort();}
const int D=24,N=4096; double iasp[2*D+1];
struct Pot{ vector<float> T; double lam; // T[phase][y][cell]: phi on the ray, phi(w)=(x+|z'|)T
  inline double operator()(int ph,int y,double x,double z)const{ if(y>D||y<-D)return 0; if(x<0){x=-x;z=-z;} z*=iasp[y+D]; double s=x+fabs(z); int c=(z/s+1)*(N/2); return s*T[(ph*(2*D+1)+y+D)*(N+1)+c]; }
  void build(double t,int it){ int S=(2*D+1)*(N+1); struct E{int b;double fr,ls;}; vector<array<E,2>> M((size_t)P*S);
    for(int p=0;p<P;p++){Kind k=kind(p); for(int y=-D;y<=D;y++)for(int i=0;i<=N;i++){ double u=min(1.0,2.0*(i+0.5)/N-1),x=1-fabs(u),z=u/iasp[y+D]; for(int o=0;o<2;o++){double X,Z;int Y; if(!o){X=x;Z=z/2;Y=y+k.i;} else if(y>=0){X=z;Z=(z+k.s*x)/2;Y=-y-k.o;} else {X=x;Z=(z+k.t*x)/2;Y=y+k.i;} bool dead=Y>D; if(dead)Y=D; if(X<0){X=-X;Z=-Z;} Z*=iasp[Y+D]; double s=X+fabs(Z)+1e-300,v=(Z/s+1)*(N/2)-0.5; int j=min(N-2,max(0,(int)floor(v))); M[(size_t)p*S+(y+D)*(N+1)+i][o]={(Y+D)*(N+1)+j,min(1.0,max(0.0,v-j)),dead?-1e4:log(s)}; }}}
    vector<double>A(S,0),B(S); T.assign((size_t)P*S,0); it=it/P*P; double prev=0; int ref=D*(N+1)+N/2+N/8;
    for(int j=it+P-1;j>=0;j--){int p=j%P;
      #pragma omp parallel for
      for(int a=0;a<S;a++){double l[2];for(int o=0;o<2;o++){auto&e=M[(size_t)p*S+a][o]; l[o]=t*(e.ls+A[e.b]*(1-e.fr)+A[e.b+1]*e.fr);} double m=max(l[0],l[1]); B[a]=(m+log(0.5*(exp(l[0]-m)+exp(l[1]-m))))/t;}
      A.swap(B); if(j==P*(54/ (P>3?54:1)))prev=A[ref]; if(j==0)lam=(A[ref]-prev)/(P*(54/(P>3?54:1)));
      if(j<P) for(int a=0;a<S;a++)T[(size_t)p*S+a]=A[a]; }
    double base=T[ref]; for(int p=0;p<P;p++)for(int a=0;a<S;a++)T[(size_t)p*S+a]=exp(T[(size_t)p*S+a]-base+lam*p); } }; // phi_{p+1}(Tw) ~ e^{lam} phi_p(w)
Pot A,B; int b,J=40,KR; mpz_class mod; vector<Kind> K; vector<int> PH; vector<double> thr,thc;
const int L=7; struct Root{ i64 f[L],g[L],v[L],r[L]; u128 lf,lg,lv,lr; double F,G,V,R,X,Z; int y; mpz_class g0;};
void tolimbs(const mpz_class&a,i64*o){ mpz_class m=a; mpz_class q; for(int i=0;i<L;i++){ mpz_fdiv_r_2exp(q.get_mpz_t(),m.get_mpz_t(),60); if(i==L-1)o[i]=m.get_si(); else o[i]=q.get_ui(); mpz_fdiv_q_2exp(m.get_mpz_t(),m.get_mpz_t(),60);} }
u128 low(const mpz_class&a){ mpz_class q; mpz_fdiv_r_2exp(q.get_mpz_t(),a.get_mpz_t(),128); mpz_class h=q>>64; mpz_class l=q-(h<<64); return (u128)h.get_ui()<<64|l.get_ui();}
double dv(const mpz_class&a,int sh){ long e; double d=mpz_get_d_2exp(&e,a.get_mpz_t()); return ldexp(d,e-sh);}
struct St{ u64 trials=0,deep=0; u64 hist[2000]={}; int bu=0,bz=0; };
int gbu=0,gbz=0;
pair<int,int> exactcount(mpz_class f,mpz_class g){ int y=0,lu=-1,k=0; for(;g!=0;k++){ if(abs(f)!=1)lu=k; Kind q=kind(k); if(mpz_even_p(g.get_mpz_t())){y+=q.i;g>>=1;} else if(y>=0){mpz_class n=(g+q.s*f)>>1; f=g;g=n;y=-y-q.o;} else {g=(g+q.t*f)>>1;y+=q.i;} } if(abs(f)!=1)lu=k; return {lu,k-1}; }
static void deep(const Root&R,u64 t,double th0,St&st){ st.deep++; i64 f[L],g[L]; { i128 c=0,d=0; for(int i=0;i<L;i++){ c+=(i128)R.v[i]*t+R.f[i]; d+=(i128)R.r[i]*t+R.g[i]; if(i<L-1){f[i]=(u64)c&((1ULL<<60)-1);g[i]=(u64)d&((1ULL<<60)-1);c>>=60;d>>=60;} else {f[i]=c;g[i]=d;} } }
  int j=KR,y=R.y; int len=L;
  while(true){ while(len>1&&(f[len-1]==0||f[len-1]==-1)&&(g[len-1]==0||g[len-1]==-1)){ f[len-2]+=f[len-1]<<60; g[len-2]+=g[len-1]<<60; len--; }
    if(len==1){ i64 x=f[0],z=g[0]; int lu=j; for(;z;j++){ if(x!=1&&x!=-1)lu=j; const Kind&q=K[j]; if(!(z&1)){y+=q.i;z>>=1;} else if(y>=0){i64 n=(z+q.s*x)>>1;x=z;z=n;y=-y-q.o;} else {z=(z+q.t*x)>>1;y+=q.i;} }
      st.hist[lu]++; if(lu>gbu||j-1>gbz){
        #pragma omp critical
        { mpz_class g0=R.g0+(mpz_class((unsigned long)t)<<KR); if(g0<mod){ auto[a,c]=exactcount(mod,g0); if(a>gbu){gbu=a; gmp_printf("unit %d %#Zx\n",a,g0.get_mpz_t());} if(c>gbz){gbz=c; gmp_printf("zero %d %#Zx\n",c,g0.get_mpz_t());} fflush(stdout);} } }
      return; }
    if(j>=b+88){ double sc=ldexp(1.0,60*(len-2)-b),F=((double)f[len-1]*0x1p60+f[len-2])*sc,G=((double)g[len-1]*0x1p60+g[len-2])*sc; if(A(PH[j],y,F,G)<th0*thr[j]*0.8)return; }
    u64 x=f[0],z=g[0]; i64 u=1,v=0,q_=0,r=1; for(int i=0;i<60;i++,j++){ const Kind&q=K[j]; u64 o=-(z&1), sw=o&~(u64)((i64)y>>63); i64 sg=y>=0?q.s:q.t; u64 nx=x^((x^z)&sw); z=(z+((sg*x)&o))>>1; x=nx; i64 nu=u^((u^q_)&sw),nv=v^((v^r)&sw); q_+=(sg*u)&o; r+=(sg*v)&o; u=nu*2; v=nv*2; y=sw?-y-q.o:y+q.i; }
    i128 c=(i128)u*f[0]+(i128)v*g[0], d=(i128)q_*f[0]+(i128)r*g[0]; c>>=60; d>>=60; for(int i=1;i<len;i++){ c+=(i128)u*f[i]+(i128)v*g[i]; d+=(i128)q_*f[i]+(i128)r*g[i]; f[i-1]=(u64)c&((1ULL<<60)-1); g[i-1]=(u64)d&((1ULL<<60)-1); c>>=60; d>>=60;} f[len-1]=c; g[len-1]=d; } }
static inline void trial(const Root&R,u128 f,u128 g,double F,double G,int y,u64 t,double th0,St&st){ st.trials++; int j=b; if(A(PH[j],y,F,G)<th0*thr[j])return;
  for(;j<b+88;){ for(int i=0;i<4;i++,j++){ const Kind&q=K[j]; bool o=g&1,sw=o&&y>=0; int sg=y>=0?q.s:q.t; u128 m=-(u128)o, sm=sg<0?~(u128)0:0; u128 nf=sw?g:f; g=(g+(((f^sm)-sm)&m))>>1; f=nf; double nF=sw?G:F; G=(G+(o?sg:0)*F)*0.5; F=nF; y=sw?-y-q.o:y+q.i; } if(A(PH[j],y,F,G)<th0*thr[j])return; }
  deep(R,t,th0,st); }
static void dfs(const Root&R,int j,u128 f,u128 g,u128 v,u128 r,double F,double G,double V,double Rr,double X,double Z,int y,u64 t,double c0,double th0,St&st){
  if(j==b){ trial(R,f,g,F,G,y,t,th0,st); return;} const Kind&q=K[j];
  for(int o=0;o<2;o++){ bool sw=o&&y>=0; int sg=o?(y>=0?q.s:q.t):0; double nX=sw?Z:X,nZ=(Z+sg*X)*0.5; int ny=sw?-y-q.o:y+q.i; if(B(PH[j+1],ny,nX,nZ)<c0*thc[j+1])continue;
    int e=(int)(g&1)^o; u128 a=e?f+v:f,c=e?g+r:g; double a_=e?F+V:F,c_=e?G+Rr:G;
    dfs(R,j+1,sw?c:a,(c+sg*a)>>1,(sw?r:v)*2,r+sg*v,sw?c_:a_,(c_+sg*a_)*0.5,(sw?Rr:V)*2,Rr+sg*V,nX,nZ,ny,t|(u64)e<<(j-KR),c0,th0,st); } }
int main(int c,char**v){ rule=v[1]; P=rule=="three"?3:rule=="fifty"?50:1; mod.set_str(v[2],16); b=mpz_sizeinbase(mod.get_mpz_t(),2); double t=atof(v[3]),eta=atof(v[4]); size_t W=atof(v[5]); double slack=atof(v[6]),secs=atof(v[7]); u64 seed=atoll(v[8]); double tref=0.85;
  for(int y=-D;y<=D;y++)iasp[y+D]=pow(2,0.8*y); A.build(t,300); B.build(400,600); KR=b-J; for(int j=0;j<2000;j++){K.push_back(kind(j));PH.push_back(j%P);} fprintf(stderr,"rates %.5f %.5f\n",-A.lam/log(2),-B.lam/log(2));
  thr.resize(2000); thc.resize(2000); for(int j=0;j<2000;j++){thr[j]=exp(A.lam*(j-b)); thc[j]=exp(B.lam*(j-KR));}
  struct Nd{ bitset<544> p; double x,z,s; int y;}; vector<Nd> T(1); T[0].x=1;T[0].z=tref;T[0].y=0; mt19937_64 rg(seed);
  for(int j=0;j<KR;j++){ vector<Nd> U(2*T.size()); const Kind&q=K[j];
    #pragma omp parallel for
    for(size_t a=0;a<T.size();a++)for(int o=0;o<2;o++){ Nd n=T[a]; bool sw=o&&n.y>=0; int sg=o?(n.y>=0?q.s:q.t):0; double X=sw?n.z:n.x,Z=(n.z+sg*n.x)*0.5; n.x=X;n.z=Z;n.y=sw?-n.y-q.o:n.y+q.i; n.p[j]=o; u64 h=(a*2+o+seed*1000003+j*7919)*0x9E3779B97F4A7C15ULL; h^=h>>31; h*=0xD6E8FEB86659FD93ULL; h^=h>>32; n.s=B(PH[j+1],n.y,X,Z)*(1+1e-4*((h>>40)*0x1p-24)); U[2*a+o]=n;}
    if(U.size()>W){ nth_element(U.begin(),U.begin()+W,U.end(),[](auto&a,auto&b){return a.s>b.s;}); U.resize(W);} T.swap(U);}
  sort(T.begin(),T.end(),[](auto&a,auto&b){return a.s>b.s;}); fprintf(stderr,"roots %zu best %.4f worst %.4f (log2), level %d\n",T.size(),log2(T[0].s),log2(T.back().s),KR);
  double c0=T[0].s/(1+slack); shuffle(T.begin(),T.end(),rg);
  double th0; { // reference potential at level b along the greedy path
    Nd n=*max_element(T.begin(),T.end(),[](auto&a,auto&b){return a.s<b.s;}); for(int j=KR;j<b;j++){const Kind&q=K[j]; double bs=-1;Nd bn; for(int o=0;o<2;o++){Nd m=n; bool sw=o&&m.y>=0;int sg=o?(m.y>=0?q.s:q.t):0; double X=sw?m.z:m.x,Z=(m.z+sg*m.x)*0.5;m.x=X;m.z=Z;m.y=sw?-m.y-q.o:m.y+q.i; double s=B(PH[j+1],m.y,X,Z); if(s>bs){bs=s;bn=m;}} n=bn;} th0=A(PH[b],n.y,n.x,n.z)*pow(eta,1/t)/pow(1+slack,0.8); fprintf(stderr,"size at level b: 2^%.2f\n",b+log2(fabs(n.x)+fabs(n.z))); }
  double t0=omp_get_wtime(); St tot; size_t done=0;
  #pragma omp parallel
  { St st;
    #pragma omp for schedule(dynamic,1)
    for(size_t a=0;a<T.size();a++){ if(omp_get_wtime()-t0>secs)continue; Root R; mpz_class f=mod,g=0,vv=0,r=1,g0=0; int y=0; for(int j=0;j<KR;j++){const Kind&q=K[j]; int o=T[a].p[j]; int e=mpz_tstbit(g.get_mpz_t(),0)^o; if(e){f+=vv;g+=r; mpz_setbit(g0.get_mpz_t(),j);} bool sw=o&&y>=0; int sg=o?(y>=0?q.s:q.t):0; mpz_class ng=(g+sg*f)>>1,nr=r+sg*vv; if(sw){f=g;vv=r;} vv*=2; g=ng;r=nr; y=sw?-y-q.o:y+q.i;}
      R.g0=g0;R.y=y; tolimbs(f,R.f);tolimbs(g,R.g);tolimbs(vv,R.v);tolimbs(r,R.r);
      dfs(R,KR,low(f),low(g),low(vv),low(r),dv(f,b),dv(g,b),dv(vv,b),dv(r,b),T[a].x,T[a].z,y,0,c0,th0,st);
      #pragma omp atomic
      done++; }
    #pragma omp critical
    { tot.trials+=st.trials; tot.deep+=st.deep; for(int i=0;i<2000;i++)tot.hist[i]+=st.hist[i]; } }
  double el=omp_get_wtime()-t0; printf("roots %zu trials 2^%.2f (%.3g/s) deep %.4f hist:",done,log2(tot.trials),tot.trials/el,(double)tot.deep/tot.trials); for(int i=max(0,gbu-14);i<=gbu;i++)printf(" %d:%llu",i,tot.hist[i]); printf("\n"); }
