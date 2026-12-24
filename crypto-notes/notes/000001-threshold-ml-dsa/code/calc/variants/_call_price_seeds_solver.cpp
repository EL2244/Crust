// The solver behind the largest rest 3.54 on 276 seeds in proofs/lower-bounds/few-vectors.md. The checks do not repeat this run (about 8 core-minutes, 0.6 GB). call_price_families.py runs the solver on other families and for the mean over a set.
// g++ -O3 -o flow _call_price_seeds_solver.cpp; ./flow gam max 240 3 3:0 3:2 4:0 4:7 4:9 4:13   ends at a largest rest of 3.5354.
// Controls: ./flow gl avg 120 0 all3 gives 3.597 (the printed key on triples has 3.598); with G0=1 in the environment and 61 turns it gives 3.672.
// Keys on labelled draws with the best flow for each honest set, 17 of 25, families invariant under a group on F_5^2.
// usage: flow GROUP list | flow GROUP MODE ITERS ETA s:o s:o ...   MODE: max, mean (over the signers of a set), avg (mean over x and (O,i))
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32; typedef unsigned long long u64;
const int N=25,M=9; vector<array<unsigned char,25>> G; vector<array<u32,160>> TB; vector<int> INV;
inline u32 ap(int g,u32 m){const u32*t=TB[g].data();return t[m&31]|t[32+((m>>5)&31)]|t[64+((m>>10)&31)]|t[96+((m>>15)&31)]|t[128+(m>>20)];}
vector<unsigned short> EL; vector<u32> rep; vector<int> osz; vector<vector<int>> stab; unordered_map<u32,int> rid;
int pc(u32 m){return __builtin_popcount(m);}
void group(string n){ set<array<unsigned char,25>> S; vector<array<int,4>> L;
  for(int a=0;a<5;a++)for(int b=0;b<5;b++)for(int c=0;c<5;c++)for(int d=0;d<5;d++){int det=((a*d-b*c)%5+5)%5; bool ok=false;
    if(n=="gl")ok=det; if(n=="pm1")ok=det==1||det==4; if(n=="sl")ok=det==1;
    bool mul=det&&a==d&&b==(2*c)%5, con=det&&(a+d)%5==0&&(b+2*c)%5==0; // F_25 = F_5[w], w^2=2: (x,y)->x+yw
    if(n=="gam")ok=mul||con; if(n=="agl1")ok=mul; if(n=="half")ok=mul&&(det==1||det==4); if(n=="halfc")ok=(mul||con)&&(det==1||det==4);
    if(ok)L.push_back({a,b,c,d});}
  for(auto&l:L)for(int t=0;t<25;t++){array<unsigned char,25>p;for(int v=0;v<25;v++){int x=v%5,y=v/5;p[v]=(l[0]*x+l[1]*y+t%5)%5+5*((l[2]*x+l[3]*y+t/5)%5);}S.insert(p);}
  G.assign(S.begin(),S.end()); map<array<unsigned char,25>,int> ix; for(size_t i=0;i<G.size();i++)ix[G[i]]=i;
  TB.resize(G.size()); INV.resize(G.size());
  for(size_t g=0;g<G.size();g++){array<unsigned char,25>q;for(int v=0;v<25;v++)q[G[g][v]]=v;INV[g]=ix.at(q);
    for(int k=0;k<5;k++)for(int m=0;m<32;m++){u32 r=0;for(int b=0;b<5;b++)if(m>>b&1)r|=1u<<G[g][5*k+b];TB[g][32*k+m]=r;}}}
unordered_map<u64,int> did; vector<int> dsz,dlev;
int draw(u32 Z,u32 H){int g=EL[Z];u32 r=ap(g,Z),h=ap(g,H);int R=rid.at(r);u32 b=h;for(int s:stab[R])b=min(b,ap(s,h));u64 k=(u64)R<<25|b;auto it=did.find(k);if(it!=did.end())return it->second;int id=dsz.size();did[k]=id;dsz.push_back(pc(H));dlev.push_back(pc(Z));return id;}
u32 ex(u32 loc,const int*pt){u32 r=0;while(loc){int b=__builtin_ctz(loc);loc&=loc-1;r|=1u<<pt[b];}return r;}
struct D{unsigned short Z,H;int id;}; int G0=4; struct X{double w;vector<D> d,sp;int n3=0,n4=0;vector<double> u;double R;u32 m;};
typedef array<array<double,5>,5> M5; double LL[5][5][5]; // LL[z][j][k]: coefficient at |W|=k of the pattern with j signers
void msqrt(M5&A,int z){M5 V{};for(int i=1;i<=z;i++)V[i][i]=1;for(int sw=0;sw<30;sw++){double o=0,dd=0;for(int p=1;p<=z;p++){dd+=A[p][p]*A[p][p];for(int q=p+1;q<=z;q++)o+=A[p][q]*A[p][q];}if(o<=1e-30*dd)break;
  for(int p=1;p<=z;p++)for(int q=p+1;q<=z;q++){if(A[p][q]==0)continue;double th=.5*atan2(2*A[p][q],A[q][q]-A[p][p]),c=cos(th),s=sin(th);
    for(int k=1;k<=z;k++){double a=A[k][p],b=A[k][q];A[k][p]=c*a-s*b;A[k][q]=s*a+c*b;}for(int k=1;k<=z;k++){double a=A[p][k],b=A[q][k];A[p][k]=c*a-s*b;A[q][k]=s*a+c*b;}
    for(int k=1;k<=z;k++){double a=V[k][p],b=V[k][q];V[k][p]=c*a-s*b;V[k][q]=s*a+c*b;}}}
  M5 R{};for(int i=1;i<=z;i++)for(int j=1;j<=z;j++)for(int k=1;k<=z;k++)R[i][j]+=V[i][k]*sqrt(max(A[k][k],0.))*V[j][k];A=R;}
int main(int c,char**v){{const double B[5][5]={{1},{1,1},{1,2,1},{1,3,3,1},{1,4,6,4,1}};for(int z=1;z<5;z++)for(int j=1;j<=z;j++)for(int k=z-j;k<=z;k++)LL[z][j][k]=((k-z+j)&1?-1:1)*B[k][z-j]*j;}if(c<3){fprintf(stderr,"usage: flow GROUP list | flow GROUP MODE ITERS ETA s:o ...\n");return 2;}group(v[1]);if(G.empty()){fprintf(stderr,"unknown group\n");return 2;} EL.assign(1u<<25,65535); vector<vector<int>> by(M+1);
  for(int z=0;z<=M;z++){u32 m=(1u<<z)-1;while(m<(1u<<25)){if(EL[m]==65535){int R=rep.size();rep.push_back(m);rid[m]=R;by[z].push_back(R);stab.emplace_back();int n=0;
      for(size_t g=0;g<G.size();g++){u32 q=ap(g,m);if(q==m)stab[R].push_back(g);if(EL[q]==65535){EL[q]=INV[g];n++;}}osz.push_back(n);}
    if(!z)break;u32 t=m|(m-1);m=(t+1)|(((~t&-~t)-1)>>(__builtin_ctz(m)+1));}}
  if(string(v[2])=="counts"){map<int,int> ix;int n=0;for(int z=3;z<=5;z++)for(int R:by[z]){ix[R]=n++;printf("%d:%.2f ",z,osz[R]*z/25.);}puts("");
    for(int z=4;z<=5;z++)for(int R:by[z]){vector<int> k(n);u32 K=rep[R];for(u32 H=K;H;H=(H-1)&K)if(pc(H)>=3&&H!=K)k[ix[rid.at(ap(EL[H],H))]]++;for(int t:k)printf("%d ",t);puts("");}
    for(int R:by[9]){vector<int> k(n);u32 x=rep[R];for(u32 H=x;H;H=(H-1)&x)if(pc(H)>=3&&pc(H)<=5)k[ix[rid.at(ap(EL[H],H))]]++;printf("%d ",osz[R]);for(int t:k)printf("%d ",t);puts("");}return 0;}
  if(string(v[2])=="list"){printf("order %zu\n",G.size());for(int z=3;z<=6;z++){printf("size %d:",z);for(size_t o=0;o<by[z].size();o++)printf(" %zu=%.1f",o,osz[by[z][o]]*z/25.);puts("");}printf("x orbits %zu, O orbits %zu\n",by[9].size(),by[8].size());return 0;}
  if(getenv("G0"))G0=atoi(getenv("G0"));if(c<5){fprintf(stderr,"need MODE ITERS ETA\n");return 2;}string mode=v[2];int IT=atoi(v[3]);if(IT<1){fprintf(stderr,"ITERS must be >=1\n");return 2;}double eta=atof(v[4]);vector<char> seedO(rep.size(),0);double seeds=0;
  for(int a=5;a<c;a++){int s,o;if(sscanf(v[a],"%d:%d",&s,&o)==2){if(s<0||s>M||o<0||o>=(int)by[s].size()){fprintf(stderr,"bad seed %s\n",v[a]);return 2;}seedO[by[s][o]]=1;seeds+=osz[by[s][o]]*s/25.;}else if(sscanf(v[a],"all%d",&s)==1&&(s<0||s>M)){fprintf(stderr,"bad seed %s\n",v[a]);return 2;}else if(sscanf(v[a],"all%d",&s)==1)for(int R:by[s]){seedO[R]=1;seeds+=osz[R]*s/25.;}}
  auto isSeed=[&](u32 K){return seedO[rid.at(ap(EL[K],K))];};
  for(size_t R=0;R<rep.size();R++)if(seedO[R]&&c<14){printf("seed orbit of {");for(int b=0;b<25;b++)if(rep[R]>>b&1)printf(" %d+%dw",b%5,b/5);printf(" }, %.0f for each party\n",osz[R]*pc(rep[R])/25.);}
  vector<char> exO(rep.size(),0); for(int z=1;z<=2;z++)for(int R:by[z])exO[R]=1;
  for(size_t R=0;R<rep.size();R++)if(seedO[R]){u32 K=rep[R];for(u32 H=K;H;H=(H-1)&K)exO[rid.at(ap(EL[H],H))]=1;}
  auto exists=[&](u32 H){return exO[rid.at(ap(EL[H],H))];};
  vector<X> xs; for(int R:by[9]){X x;x.m=rep[R];x.w=osz[R];int pt[9],k=0;for(int b=0;b<25;b++)if(x.m>>b&1)pt[k++]=b;vector<char> hid(512,0);
    for(int K=1;K<512;K++){if(pc(K)<=2)hid[K]=1;else if(isSeed(ex(K,pt))&&(pc(K)==3?++x.n3:++x.n4))for(int H=K;H;H=(H-1)&K)hid[H]=1;}
    for(int Z=1;Z<512;Z++)for(int H=Z;H;H=(H-1)&Z)if(hid[H])(Z==H&&pc(Z)>=2&&pc(Z)<=G0?x.sp:x.d).push_back({(unsigned short)Z,(unsigned short)H,draw(ex(Z,pt),ex(H,pt))});
    x.u.assign(512,0);for(int Z=0;Z<512;Z++)x.u[Z]=1-pc(Z)/9.;xs.push_back(move(x));}
  // arcs: orbit id of (Z,{i}); the draws that each arc reads
  unordered_map<int,int> aid; vector<vector<int>> al; struct P{double w;int o;vector<int> a;vector<pair<int,int>> s;double V;}; vector<P> ps; int on=0;
  for(int R:by[8]){u32 O=rep[R];for(int i=0;i<25;i++)if(!(O>>i&1)){P p;p.w=osz[R];p.o=on;for(u32 W=O;;W=(W-1)&O){u32 Z=W|1u<<i;int s=draw(Z,1u<<i);auto it=aid.find(s);int a;
        if(it==aid.end()){a=al.size();aid[s]=a;al.emplace_back();for(u32 h=W;;h=(h-1)&W){u32 H=h|1u<<i;if(exists(H)&&!(H==Z&&pc(Z)>=2&&pc(Z)<=G0))al[a].push_back(draw(Z,H));if(!h)break;}}else a=it->second;p.a.push_back(a);if(!W)break;}{u32 I=1u<<i;auto add=[&](u32 Z){if(exists(Z))p.s.push_back({draw(Z,Z),pc(Z&~O)});};for(int a=0;a<25;a++)if(a!=i){if(G0>=2)add(I|1u<<a);for(int b=a+1;b<25;b++)if(b!=i){if(G0>=3)add(I|1u<<a|1u<<b);if(G0>=4)for(int e=b+1;e<25;e++)if(e!=i)add(I|1u<<a|1u<<b|1u<<e);}}}ps.push_back(move(p));}on++;}
  int nd=dsz.size();printf("seeds %.1f, x %zu, draws %d, arcs %zu\n",seeds,xs.size(),nd,al.size());fflush(stdout);
  vector<double> w(nd),mu(xs.size()),nu(ps.size());double cb[10]={1,9,36,84,126,126,84,36,9,1};
  for(int i=0;i<nd;i++)w[i]=1/(cb[dlev[i]]*dlev[i]*pow(dlev[i],dsz[i]-1));for(size_t i=0;i<xs.size();i++)mu[i]=xs[i].w;for(size_t i=0;i<ps.size();i++)nu[i]=ps[i].w;
  int off[513];off[1]=0;for(int Z=1;Z<512;Z++)off[Z+1]=off[Z]+pc(Z)*pc(Z);vector<double> Cm(off[512]);int nb[512][9];for(int Z=1;Z<512;Z++){int k=0;for(int b=0;b<9;b++)if(Z>>b&1)nb[Z][k++]=Z^(1<<b);}
  double best=1e9; vector<array<double,5>> cj(nd);vector<M5> Om(nd),Q(nd),K(nd);auto spc=[&](int i){return dlev[i]==dsz[i]&&dsz[i]>=2&&dsz[i]<=G0;};for(int i=0;i<nd;i++)if(spc(i))for(int j=1;j<=dsz[i];j++){double g=dsz[i]==2?.3:dsz[i]==3?.1:.05;for(int k=1;k<=dsz[i];k++)Om[i][j][k]=w[i]*((j==1?1:g)*(k==1?1:g)+(j==k?.3*g*g:0));} vector<double> Gd(nd),cost(nd),va(al.size()),Na(al.size());
  vector<double> bw;vector<M5> bO;int cap=0;for(int it=0;it<=IT;it++){bool fin=it==IT;if(fin){w=bw;Om=bO;cap=0;}fill(Gd.begin(),Gd.end(),0.);double sm=0;for(double t:mu)sm+=t;for(double&t:mu)t/=sm;sm=0;for(double t:nu)sm+=t;for(double&t:nu)t/=sm;double Rm=0,Ra=0,Ru=0,tw=0;
    for(int i=0;i<nd;i++)if(spc(i)){int z=dsz[i];K[i]={};for(int a=0;a<=z;a++)for(int b=0;b<=z;b++)for(int j=1;j<=z;j++)for(int k=1;k<=z;k++)K[i][a][b]+=LL[z][j][a]*Om[i][j][k]*LL[z][k][b];Q[i]={};cj[i]={};}
    for(size_t xi=0;xi<xs.size();xi++){X&x=xs[xi];fill(Cm.begin(),Cm.end(),0.);
      for(auto&d:x.d){int z=pc(d.Z),p[9],k=0;for(int H=d.H;H;H&=H-1){int b=H&-H;p[k++]=pc(d.Z&(b-1));}double o=w[d.id];double*A=&Cm[off[d.Z]];for(int a=0;a<k;a++)for(int b=0;b<k;b++)A[p[a]*z+p[b]]+=o;}
      auto mv=[&](const double*u,double*y){for(int i=0;i<512;i++)y[i]=0;double E=0;for(int Z=1;Z<512;Z++){int z=pc(Z);double dl[9],s=0;for(int a=0;a<z;a++)dl[a]=u[nb[Z][a]]-u[Z];const double*A=&Cm[off[Z]];
          for(int a=0;a<z;a++){double t=0;for(int b=0;b<z;b++)t+=A[a*z+b]*dl[b];y[nb[Z][a]]+=t;s+=t;E+=t*dl[a];}y[Z]-=s;}for(auto&d:x.sp){int z=pc(d.Z);double U[5]={},t[5]={};for(int W=d.Z;;W=(W-1)&d.Z){U[pc(W)]+=u[W];if(!W)break;}auto&k=K[d.id];for(int a=0;a<=z;a++){for(int b=0;b<=z;b++)t[a]+=k[a][b]*U[b];E+=t[a]*U[a];}for(int W=d.Z;;W=(W-1)&d.Z){y[W]+=t[pc(W)];if(!W)break;}}y[0]=y[511]=0;return E;};
      static double dg[512],r[512],q[512],pp[512],zz[512];for(int i=0;i<512;i++)dg[i]=1e-300;
      for(int Z=1;Z<512;Z++){int z=pc(Z);const double*A=&Cm[off[Z]];double s=0;for(int a=0;a<z;a++){dg[nb[Z][a]]+=A[a*z+a];for(int b=0;b<z;b++)s+=A[a*z+b];}dg[Z]+=s;}
      for(auto&d:x.sp)for(int W=d.Z;;W=(W-1)&d.Z){dg[W]+=K[d.id][pc(W)][pc(W)];if(!W)break;}
      double E0=mv(x.u.data(),r),rz=0;for(int i=0;i<512;i++){r[i]=-r[i];zz[i]=r[i]/dg[i];pp[i]=zz[i];rz+=r[i]*zz[i];}
      for(int k=0;k<(fin?40000:3000)&&rz>(fin?1e-22:1e-15)*E0;k++){cap=max(cap,k);double pq=mv(pp,q);double a=rz/pq;double n=0;for(int i=0;i<512;i++){x.u[i]+=a*pp[i];r[i]-=a*q[i];zz[i]=r[i]/dg[i];n+=r[i]*zz[i];}double b=n/rz;rz=n;for(int i=0;i<512;i++)pp[i]=zz[i]+b*pp[i];}
      double E=mv(x.u.data(),r);x.R=1/E;Rm=max(Rm,x.R);Ra+=mu[xi]*x.R;Ru+=x.w*x.R;tw+=x.w;double f=mu[xi]*x.R*x.R;
      for(auto&d:x.d){double s=0;for(int H=d.H;H;H&=H-1)s+=x.u[d.Z^(H&-H)]-x.u[d.Z];Gd[d.id]+=f*s*s;}
      for(auto&d:x.sp){int z=pc(d.Z);double U[5]={},l[5]={};for(int W=d.Z;;W=(W-1)&d.Z){U[pc(W)]+=x.u[W];if(!W)break;}double q[5]={};for(int j=1;j<=z;j++)for(int k=0;k<=z;k++)l[j]+=LL[z][j][k]*U[k];for(int j=1;j<=z;j++)for(int k=1;k<=z;k++)q[j]+=Om[d.id][j][k]*l[k];for(int j=1;j<=z;j++)for(int k=1;k<=z;k++)Q[d.id][j][k]+=f*q[j]*q[k];}}
    for(size_t a=0;a<al.size();a++){double s=0;for(int i:al[a])s+=w[i];va[a]=s;Na[a]=0;}
    vector<double> Vo(on,0.);double Vm=0,Va=0,Vu=0,tv=0;for(size_t j=0;j<ps.size();j++){double s=0;for(int a:ps[j].a){s+=va[a];Na[a]+=nu[j];}for(auto&e:ps[j].s){s+=Om[e.first][e.second][e.second];cj[e.first][e.second]+=nu[j];}ps[j].V=s;Vo[ps[j].o]+=s/17;Vm=max(Vm,s);Va+=nu[j]*s;Vu+=ps[j].w*s;tv+=ps[j].w;}
    double Vom=*max_element(Vo.begin(),Vo.end());fill(cost.begin(),cost.end(),0.);for(size_t a=0;a<al.size();a++)for(int i:al[a])cost[i]+=Na[a];
    // lower value at these weights: for potentials u, sum mu R-weighted dual: (sum mu R)^2 / max ratio form
    double mx=0;for(int i=0;i<nd;i++)if(cost[i]>0)mx=max(mx,Gd[i]/cost[i]);double low=Ra*Ra/mx;
    double F=(mode=="mean"?Vom:Vm)*Rm;if(mode=="avg")F=Vu/tv*Ru/tw;if(fin){printf("final, tight solves (at most %d steps): largest rest %.4f, largest mean over a set %.4f, mean over all %.4f\n",cap,Vm*Rm,Vom*Rm,Vu/tv*Ru/tw);break;}if(F<best){bw=w;bO=Om;}best=min(best,F);
    if(it%10==0||it==IT-1){printf("it %d largest %.4f setmean %.4f avg %.4f weighted %.4f low %.4f best %.4f\n",it,Vm*Rm,Vom*Rm,Vu/tv*Ru/tw,Va*Ra,low,best);fflush(stdout);}
    {double s=0;for(int i=0;i<nd;i++)if(spc(i)){int z=dsz[i];M5 A{};double r[5];for(int j=1;j<=z;j++)r[j]=sqrt(max(cj[i][j],1e-300));for(int j=1;j<=z;j++)for(int k=1;k<=z;k++)A[j][k]=r[j]*Q[i][j][k]*r[k];msqrt(A,z);{double tr=0;for(int j=1;j<=z;j++)tr+=A[j][j];for(int j=1;j<=z;j++)A[j][j]+=tr*max(1e-6,.03*pow(.96,it));}for(int j=1;j<=z;j++){for(int k=1;k<=z;k++)Om[i][j][k]=A[j][k]/r[j]/r[k];s+=A[j][j];}}
      else if(cost[i]>0){w[i]*=sqrt(Gd[i]/cost[i]);s+=w[i]*cost[i];}
      for(int i=0;i<nd;i++){w[i]/=s;w[i]=max(w[i],(dsz[i]==1?2e-4:1e-9)/(cb[dlev[i]]*dlev[i]));if(spc(i))for(int j=1;j<=dsz[i];j++){for(int k=1;k<=dsz[i];k++)Om[i][j][k]/=s;Om[i][j][j]+=1e-9/max(cj[i][j],1e-9)*cj[i][1]/cb[dlev[i]];}}}
    if(mode!="avg"&&it>=15){for(size_t i=0;i<xs.size();i++)mu[i]=max(mu[i]*pow(xs[i].R/Rm,eta),1e-12);for(size_t j=0;j<ps.size();j++)nu[j]=max(nu[j]*pow(mode=="mean"?Vo[ps[j].o]/Vom:ps[j].V/Vm,eta),1e-12);}}
  if(getenv("DUMP"))for(size_t i=0;i<xs.size();i++)printf("X %u %.0f %d %d %.5f %.5f\n",xs[i].m,xs[i].w,xs[i].n3,xs[i].n4,xs[i].R,mu[i]);double sh[10][10]={};for(int i=0;i<nd;i++){if(spc(i))for(int j=1;j<=dsz[i];j++)sh[dlev[i]][dsz[i]]+=Om[i][j][j]*cj[i][j];else sh[dlev[i]][dsz[i]]+=w[i]*cost[i];}double tt=0;for(auto&r:sh)for(double t:r)tt+=t;
  for(int z=1;z<=9;z++){printf("z%d:",z);for(int g=1;g<=min(z,6);g++)printf(" %.3f",sh[z][g]/tt);puts("");}}
