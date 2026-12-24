// Slow pairs (f, g) and the size of the tree of predecessors, in floating point and not trusted.
//     g++ -O2 -march=native -fopenmp -DNL=9 slow_pairs.cpp        (NL: 64-bit words a number)
//     ./a.out RULE BITS STEPS zero|unit WIDTH [CAP]               RULE: half one three fifty mixed sub signs
// Runs every small end state backwards and keeps the WIDTH states that need the smallest start, by the step-by-step
// convex hulls; states that need more than CAP * 2^BITS are dropped.  Prints the smallest f found.  Environment:
//     R=8 GRID=16384 SOFT=40 J0=200 PP=3   weigh a direction by the number of good paths behind it (the witnesses of
//                                          CountLower.lean and CountSlow.lean: WIDTH 1e5, CAP 1e6; PP=50 for fifty)
//     DFS=200000      walk the whole tree and count it        FLAT=64   estimate its width by sampling
//     GRID=n alone    prune by sets that are not convex       START="y x1 z1 x2 z2"   another starting segment
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned long long u64; typedef long double ld; typedef unsigned __int128 u128;
#ifndef NL
#define NL 9
#endif
struct Kind{int s,t,i,o;};
string rule; 
Kind pub(int a,int i){return {a?1:-1,a?1:-1,i,0};}
Kind three(int k){k%=3;return k==0?pub(0,0):k==1?pub(0,1):pub(1,1);}
Kind kind(int k){ if(rule=="half")return {-1,1,1,0}; if(rule=="one")return {-1,1,1,1}; if(rule=="three")return three(k);
  if(rule=="fifty")return k%50==49?pub(1,1):three(k%50); if(rule=="mixed")return k<52?Kind{-1,1,1,0}:three(k-52); if(rule=="sub")return pub(0,1); if(rule=="signs")return pub(k%3==2,1); abort();}
typedef pair<double,double> P;
vector<P> hull(vector<P> p){ size_t n=p.size(); for(size_t i=0;i<n;i++)p.push_back({-p[i].first,-p[i].second}); sort(p.begin(),p.end()); p.erase(unique(p.begin(),p.end()),p.end());
  auto half=[&](vector<P>&q){vector<P>h; for(auto&c:q){ while(h.size()>=2){auto&a=h[h.size()-2];auto&b=h.back(); ld u=(ld)(b.first-a.first)*(c.second-a.second), v=(ld)(b.second-a.second)*(c.first-a.first); if(u-v<=1e-13L*(fabsl(u)+fabsl(v)))h.pop_back(); else break;} h.push_back(c);} return h;};
  auto lo=half(p); lo.pop_back(); return lo;}
// edges in the half plane x>0 by slope
struct Poly{ vector<double> sl,a,b; bool ok=false;
  void build(const vector<P>&h){ vector<P> v; for(auto&p:h){v.push_back(p);} for(auto&p:h)v.push_back({-p.first,-p.second}); int n=v.size(); // ccw
    vector<tuple<double,int>> r; for(int i=0;i<n;i++) if(v[i].first>0) r.push_back({v[i].second/v[i].first,i}); sort(r.begin(),r.end());
    auto edge=[&](int i,int j){ ld c=(ld)v[i].first*v[j].second-(ld)v[i].second*v[j].first; a.push_back((v[j].second-v[i].second)/c); b.push_back(-(v[j].first-v[i].first)/c);};
    int f=get<1>(r[0]); edge((f+n-1)%n,f); for(auto&[s,i]:r){ sl.push_back(s); edge(i,(i+1)%n);} ok=true;}
  inline double gauge(double x,double z)const{ double t=z/x; int k=upper_bound(sl.begin(),sl.end(),t)-sl.begin(); return fabs(a[k]*x+b[k]*z);} };
const int D=12; vector<vector<Poly>> H; double Lr;
vector<int> VI; int GN=0; vector<vector<vector<float>>> V; vector<double> asp; // V[j][y][cell]
static inline double ucoord(int y,double x,double z){ return atan(z/(x*asp[y]))/M_PI+0.5; }
static inline int cellof(int y,double x,double z){ int c=ucoord(y,x,z)*GN; return c<0?0:c>=GN?GN-1:c; }
struct Node{u64 f[NL],g[NL]; int y; float lw;};
static inline void neg(u64*r,int n){u64 c=1;for(int i=0;i<n;i++){u64 x=~r[i]+c; c=(c&&x==0); r[i]=x;}}
static inline void dbl(u64*r,const u64*a,int n){u64 c=0;for(int i=0;i<n;i++){r[i]=a[i]<<1|c;c=a[i]>>63;}}
static inline void addto(u64*r,const u64*a,int n){unsigned char c=0;for(int i=0;i<n;i++){u128 s=(u128)r[i]+a[i]+c;r[i]=s;c=s>>64;}}
static inline void subto(u64*r,const u64*a,int n){unsigned char c=0;for(int i=0;i<n;i++){u128 s=(u128)r[i]-a[i]-c;r[i]=s;c=(s>>64)&1;}}
static inline double val(const u64*a,int n){ // value / 2^(64(n-1))
  double r=(double)(long long)a[n-1]; if(n>1) r+=a[n-2]*0x1p-64; if(n>2) r+=a[n-3]*0x1p-128; return r;}
static inline bool child(const Node&p,int c,const Kind&k,int n,Node&q){
  if(c==0){q.y=p.y-k.i; memcpy(q.f,p.f,8*n); dbl(q.g,p.g,n);}
  else if(c==1){ if(p.y-k.i>=0)return false; q.y=p.y-k.i; memcpy(q.f,p.f,8*n); dbl(q.g,p.g,n); if(k.t>0)subto(q.g,p.f,n); else addto(q.g,p.f,n);}
  else { if(-p.y-k.o<0)return false; q.y=-p.y-k.o; memcpy(q.g,p.f,8*n); dbl(q.f,p.g,n); subto(q.f,p.f,n); if(k.s<0)neg(q.f,n); if((long long)q.f[n-1]<0){neg(q.f,n);neg(q.g,n);} }
  q.lw=p.lw; return abs(q.y)<=D;}
void hex(const u64*a,int n){ u64 t[NL]; memcpy(t,a,8*n); if((long long)t[n-1]<0){neg(t,n);printf("-");} printf("0x"); for(int i=n-1;i>=0;i--)printf("%016llx",t[i]);}
vector<int> LB; vector<double> SC; vector<Kind> KK; double CAP; int Y0;
struct Cnt{ vector<u64> n; int maxy=0; double best=1e300; Node bn; };
static void dfs(const Node&p,int j,Cnt&c){ // p is at level j
  c.n[j]++; if(abs(p.y)>c.maxy)c.maxy=abs(p.y); if(j==0){ int n=LB[0]; double s=H[0][p.y+D].gauge(val(p.f,n),val(p.g,n))*SC[0]; if(s<c.best){c.best=s;c.bn=p;} return;}
  int n0=LB[j],n=LB[j-1]; Node a=p; for(int i=n0;i<n;i++){a.f[i]=0;a.g[i]=(long long)a.g[n0-1]<0?~0ULL:0;} Node q;
  for(int k=0;k<3;k++) if(child(a,k,KK[j-1],n,q)){ const Poly&h=H[j-1][q.y+D]; if(h.ok&&h.gauge(val(q.f,n),val(q.g,n))*SC[j-1]<=CAP) dfs(q,j-1,c);} }
int main(int c,char**v){ rule=v[1]; int B=atoi(v[2]),N=atoi(v[3]); string mode=v[4]; size_t W=atof(v[5]); double cap=c>6?atof(v[6]):1.0; double lo=c>7?atof(v[7]):0;
  Lr= rule=="half"?1.351084: rule=="one"?1.2777: rule=="sub"?1.242: rule=="signs"?1.25418:1.29924;
  H.resize(N+1); vector<vector<P>> cur(2*D+1); double e=1e-30; int y0=0; double sx1=1,sz1=lo,sx2=1,sz2=1; if(getenv("START")) sscanf(getenv("START"),"%d %lf %lf %lf %lf",&y0,&sx1,&sz1,&sx2,&sz2); cur[D+y0]=hull({{sx1,sz1},{sx2,sz2},{e,-e},{e,e}}); size_t tot=0;
  for(int j=0;j<=N;j++){ H[j].resize(2*D+1); for(int y=0;y<=2*D;y++) if(cur[y].size()>=2){H[j][y].build(cur[y]); tot+=cur[y].size();}
    Kind k=kind(j); vector<vector<P>> nx(2*D+1);
    for(int y=-D;y<=D;y++) for(auto&p:cur[y+D]){ double x=p.first*Lr,z=p.second*Lr; if(abs(y+k.i)<=D) nx[y+k.i+D].push_back({x,z/2});
      if(y>=0){ if(abs(-y-k.o)<=D) nx[-y-k.o+D].push_back({z,(z+k.s*x)/2});} else nx[y+k.i+D].push_back({x,(z+k.t*x)/2});}
    for(int y=0;y<=2*D;y++){ if(nx[y].size()){ double m=0; for(auto&p:nx[y]) m=max(m,max(fabs(p.first),fabs(p.second))); nx[y].push_back({m*1e-25,m*1e-25}); nx[y].push_back({m*1e-25,-m*1e-25}); cur[y]=hull(nx[y]);} else cur[y].clear(); } }
  fprintf(stderr,"hull vertices %zu\n",tot);
  if(getenv("GRID")){ GN=atoi(getenv("GRID")); asp.assign(2*D+1,1); for(int y=0;y<=2*D;y++){ double mx=0,mz=0; for(auto&p:cur[y]){mx=max(mx,fabs(p.first));mz=max(mz,fabs(p.second));} if(mx>0)asp[y]=mz/mx; }
    V.resize(N+1); vector<vector<P>> ray(2*D+1,vector<P>(GN+1)); for(int y=0;y<=2*D;y++) for(int c=0;c<=GN;c++){ double a=((double)c/GN-0.5)*M_PI; if(c==0)a+=1e-13; if(c==GN)a-=1e-13; ray[y][c]={cos(a),sin(a)*asp[y]}; }
    V[0].assign(2*D+1,vector<float>(GN,1e9)); { int a=cellof(D+y0,sx1,sz1),b=cellof(D+y0,sx2,sz2); for(int c=min(a,b);c<=max(a,b);c++)V[0][D+y0][c]=1; }
    double SOFT=getenv("SOFT")?atof(getenv("SOFT")):0; float VM=getenv("VMAX")?atof(getenv("VMAX")):1e9;
    int J0=getenv("J0")?atoi(getenv("J0")):N, PP=getenv("PP")?atoi(getenv("PP")):3; VI.resize(N+1); for(int j=0;j<=N;j++) VI[j]= j<=J0? j : VI[j-PP];
    for(int j=0;j<min(N,J0);j++){ Kind k=kind(j); V[j+1].assign(2*D+1,vector<float>(GN,1e9));
      for(int y=-D;y<=D;y++){ if(!H[j+1][y+D].ok||(SOFT>0&&abs(y)>8))continue; auto&Hn=H[j+1][y+D];
        #pragma omp parallel for schedule(static)
        for(int c=0;c<GN;c++){ if(SOFT>0){ double a=((c+0.5)/GN-0.5)*M_PI,x=cos(a),z=sin(a)*asp[y+D],l[3],mn=1e300; int n=0; double g0=Lr*Hn.gauge(x,z);
            for(int m=0;m<3;m++){ int yp= m<2? y-k.i : -y-k.o; if(m==1&&yp>=0)continue; if(m==2&&yp<0)continue; if(abs(yp)>D||!H[j][yp+D].ok)continue; double X,Z; if(m==0){X=x;Z=2*z;} else if(m==1){X=x;Z=2*z-k.t*x;} else {X=k.s*(2*z-x);Z=x;} if(X<0){X=-X;Z=-Z;} if(X<1e-300)X=1e-300;
              double u=ucoord(yp+D,X,Z)*GN-0.5; int i=min(GN-2,max(0,(int)floor(u))); double fr=min(1.0,max(0.0,u-i)); auto&S_=V[j][yp+D]; double a0=pow(S_[i],-SOFT),a1=pow(S_[i+1],-SOFT); l[n++]=(a0*(1-fr)+a1*fr)*pow(H[j][yp+D].gauge(X,Z)/g0,-SOFT);} double s=0; for(int i=0;i<n;i++)s+=l[i]; V[j+1][y+D][c]=s>1e-250?pow(s,-1/SOFT):1e9; continue; }
          double best=VM; for(int m=0;m<3;m++){ int yp= m<2? y-k.i : -y-k.o; if(m==1&&yp>=0)continue; if(m==2&&yp<0)continue; if(abs(yp)>D||!H[j][yp+D].ok)continue;
            double r=1e300; int cc[2]; double xs[2]; for(int e=0;e<2;e++){ auto[x,z]=ray[y+D][c+e]; double X,Z; if(m==0){X=x;Z=2*z;} else if(m==1){X=x;Z=2*z-k.t*x;} else {X=k.s*(2*z-x);Z=x;} xs[e]=X; if(X<0){X=-X;Z=-Z;} if(X<1e-300)X=1e-300; r=min(r,H[j][yp+D].gauge(X,Z)/(Lr*Hn.gauge(x,z))); cc[e]=cellof(yp+D,X,Z);} if(r<1)r=1;
            auto&S_=V[j][yp+D]; float mn=1e9; int a=min(cc[0],cc[1]),b=max(cc[0],cc[1]); if((xs[0]<0)!=(xs[1]<0)){ for(int q=0;q<=a;q++)mn=min(mn,S_[q]); for(int q=b;q<GN;q++)mn=min(mn,S_[q]);} else for(int q=a;q<=b;q++)mn=min(mn,S_[q]);
            best=min(best,r*mn);} V[j+1][y+D][c]=best; } }
      if(SOFT>0){ float mn=1e9; for(auto&a:V[j+1])for(auto x:a)mn=min(mn,x); for(auto&a:V[j+1])for(auto&x:a) if(x<1e8)x/=mn; }
      if(j%100==99&&SOFT==0){ for(double th:{1.01,1.03,1.06,1.1,1.17,1.5,2.0,3.0}){ size_t n=0; for(auto&a:V[j+1])for(auto x:a)n+=x<th; fprintf(stderr," %.2f:%zu",th,n);} fprintf(stderr,"  j=%d\n",j+1);} } }
  auto limbs=[&](int j){ double bits=B-j*log2(Lr)+24+D*0.5; int n=bits/64+1; return max(1,min(NL,n));};
  auto score=[&](const Node&q,int j,int n){ const Poly&h=H[j][q.y+D]; if(!h.ok)return 1e300; double xf=val(q.f,n),xg=val(q.g,n); return h.gauge(xf,xg)*exp2(64.0*(n-1)-B+j*log2(Lr))*(GN?V[VI[j]][q.y+D][cellof(q.y+D,xf,xg)]:1);};
  vector<Node> T; int R=getenv("R")?atoi(getenv("R")):60; { int n=limbs(N); for(int y=-D;y<=D;y++) for(long long f=(mode=="zero"?1:3);f<R;f+=2) for(long long g=-R;g<=R;g++){ if(!g)continue; if(mode=="unit"&&__gcd(f,llabs(g))!=1)continue; Node q; memset(&q,0,sizeof q); q.y=y;q.f[0]=f; q.g[0]=g; for(int i=1;i<NL;i++)q.g[i]=g<0?~0ULL:0; if(score(q,N,n)<=cap)T.push_back(q);} }
  { double best=1e300; for(auto&q:T)best=min(best,score(q,N,limbs(N))); printf("end states %zu best %.6f (steps of slack %.4f)\n",T.size(),best,-log(best)/log(Lr)); }
  if(getenv("ONLYEND"))return 0; double visited=0; bool cut=false; size_t mx=0;
  for(int j=N-1;j>=0&&T.size();j--){ Kind k=kind(j); int n0=limbs(j+1),n=limbs(j); size_t m=T.size();
    if(getenv("DFS")&&m>atof(getenv("DFS"))){ for(int i=0;i<=N;i++){LB.push_back(limbs(i)); SC.push_back(exp2(64.0*(limbs(i)-1)-B+i*log2(Lr))); KK.push_back(kind(i));} CAP=cap*(1+1e-9); Cnt tt; tt.n.assign(N+1,0); size_t done=0; double t0=omp_get_wtime();
      #pragma omp parallel
      { Cnt cc; cc.n.assign(N+1,0);
        #pragma omp for schedule(dynamic,1) nowait
        for(size_t a=0;a<m;a++){ dfs(T[(a*1000003ULL)%m],j+1,cc); size_t d;
          #pragma omp atomic capture
          d=++done;
          if(d%(m/20)==0){fprintf(stderr,"done %zu/%zu %.0fs\n",d,m,omp_get_wtime()-t0);} }
        #pragma omp critical
        { for(int i=0;i<=N;i++)tt.n[i]+=cc.n[i]; tt.maxy=max(tt.maxy,cc.maxy); if(cc.best<tt.best){tt.best=cc.best;tt.bn=cc.bn;} } }
      double s=0; int last=j+1; for(int i=j+1;i>=0;i--){ s+=tt.n[i]; if(tt.n[i])last=i; if(i%40==0)printf("%d:%.1f ",i,log2(tt.n[i]+1e-9)); } printf("\nDFS total %.4g lowest level %d maxy %d time %.0f\n",s,last,tt.maxy,omp_get_wtime()-t0);
      if(tt.best<1e299){ printf("best %.8f f ",tt.best); hex(tt.bn.f,LB[0]); printf(" g "); hex(tt.bn.g,LB[0]); printf("\n"); } return 0; }
    if(n>n0){
      #pragma omp parallel for
      for(size_t a=0;a<m;a++) for(int i=n0;i<n;i++){T[a].f[i]=0; T[a].g[i]=(long long)T[a].g[n0-1]<0?~0ULL:0;} }
    double sc=exp2(64.0*(n-1)-B+j*log2(Lr)); vector<float> s(3*m); const int HB=1<<16; vector<size_t> hist(HB+1,0); double smin=1e300;
    #pragma omp parallel
    { double mn=1e300; Node q;
      #pragma omp for schedule(static)
      for(size_t a=0;a<m;a++) for(int c=0;c<3;c++){ double x=1e30; if(child(T[a],c,k,n,q)){ const Poly&h=H[j][q.y+D]; if(h.ok){ double xf=val(q.f,n),xg=val(q.g,n); x=h.gauge(xf,xg)*sc; if(GN&&x<=cap*(1+1e-9)) x*=V[VI[j]][q.y+D][cellof(q.y+D,xf,xg)]; if(x>cap*(1+1e-9))x=1e30;} } s[3*a+c]=x; if(x<mn)mn=x;}
      #pragma omp critical
      smin=min(smin,mn); }
    if(smin>1e29){T.clear(); printf("died at j=%d\n",j);break;}
    double w=(min(cap*(1+1e-6),smin*3)-smin)/HB; size_t alive=0;
    #pragma omp parallel
    { vector<size_t> hh(HB+1,0);
      #pragma omp for schedule(static)
      for(size_t a=0;a<3*m;a++) if(s[a]<1e29){ int b=min(1e9,(s[a]-smin)/w); hh[max(0,min(HB,b))]++;}
      #pragma omp critical
      for(int b=0;b<=HB;b++)hist[b]+=hh[b]; }
    for(auto x:hist)alive+=x; int lim=HB; if(alive>W){ size_t acc=0; for(lim=0;lim<=HB;lim++){ if(acc+hist[lim]>W)break; acc+=hist[lim];} lim=max(0,lim-1); cut=true;}
    static int FB=getenv("FLAT")?atoi(getenv("FLAT")):0; vector<double> pk; vector<double> wsum; double lmin=log(smin), lw_=(log(cap*(1+1e-6))-lmin)/max(FB,1);
    if(FB){ lim=HB; vector<double> c(FB,0); wsum.assign(FB,0); for(size_t a=0;a<3*m;a++) if(s[a]<1e29){int b=max(0,min(FB-1,(int)((log(s[a])-lmin)/lw_))); c[b]++; wsum[b]+=exp(T[a/3].lw);} 
      double lo_=0,hi_=W; for(int it=0;it<60;it++){double q=(lo_+hi_)/2,z=0; for(auto x:c)z+=min(x,q); if(z>W)hi_=q; else lo_=q;} pk.resize(FB); for(int b=0;b<FB;b++)pk[b]=c[b]>lo_?lo_/c[b]:1;
      if(j%40==0||j==0){ double z=0; printf("est j %d:",j); for(int b=0;b<FB;b++){ z+=wsum[b]; if((b+1)%(FB/16)==0) printf(" %.4f:%.1f",exp(lmin+(b+1)*lw_),log2(z+1e-300)); } printf("\n"); }
      #pragma omp parallel for
      for(size_t a=0;a<3*m;a++) if(s[a]<1e29){int b=max(0,min(FB-1,(int)((log(s[a])-lmin)/lw_))); u64 h=(a*0x9E3779B97F4A7C15ULL+j*0xD1B54A32D192ED03ULL+12345); h^=h>>32; h*=0xD6E8FEB86659FD93ULL; h^=h>>32; h*=0xD6E8FEB86659FD93ULL; h^=h>>32; if((h>>11)*0x1p-53>=pk[b]) s[a]=1e30;} }
    int nt=omp_get_max_threads(); vector<size_t> cnt(nt+1,0); vector<Node> U;
    #pragma omp parallel
    { int t=omp_get_thread_num(); size_t a0=m*t/nt,a1=m*(t+1)/nt,cc=0; auto keep=[&](float x){ if(x>1e29)return false; int b=min(1e9,(x-smin)/w); return max(0,min(HB,b))<=lim;};
      for(size_t a=3*a0;a<3*a1;a++) cc+=keep(s[a]); cnt[t+1]=cc;
      #pragma omp barrier
      #pragma omp single
      { for(int i=0;i<nt;i++)cnt[i+1]+=cnt[i]; U.resize(cnt[nt]); }
      size_t o=cnt[t]; for(size_t a=a0;a<a1;a++) for(int c=0;c<3;c++) if(keep(s[3*a+c])){ child(T[a],c,k,n,U[o]); if(FB){int b=max(0,min(FB-1,(int)((log(s[3*a+c])-lmin)/lw_))); U[o].lw-=log(pk[b]);} o++; } }
    T.swap(U); visited+=T.size(); mx=max(mx,T.size());
    if(j%20==0||T.empty()){ printf("j %d alive %zu kept %zu best %.6f cutoff %.6f\n",j,alive,T.size(),smin,smin+(lim+1)*w); fflush(stdout);} }
  printf("visited %.4g max %zu cut %d\n",visited,mx,cut);
  if(T.size()){ int n=limbs(0); size_t bi=0; double bv=1e300; for(size_t a=0;a<T.size();a++){ double f=val(T[a].f,n),g=val(T[a].g,n); double sc_=H[0][T[a].y+D].ok?H[0][T[a].y+D].gauge(f,g):1e300; if(T[a].y==y0&&sc_<bv){bv=sc_;bi=a;} } printf("best f/2^B %.8f count %zu f ",bv*exp2(64.0*(n-1)-B),T.size()); hex(T[bi].f,n); printf(" g "); hex(T[bi].g,n); printf("\n"); }
}
