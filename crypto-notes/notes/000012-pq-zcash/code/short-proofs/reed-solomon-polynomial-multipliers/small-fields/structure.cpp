// Deterministic steps of the general bound on syndromes over GF(p^d): spread, common denominators, uniqueness, types of sets, the rank formula for lists of subspaces.
#include "galois_field.h"
// usage: structure p d b e r Ml w m kappa split samples(0=all)   split: L=lagrange(first e elems of K, reversed order), O=one group, M=monomial lines, C=coprime (deg1,deg e-1 power), R=random basis lines, G=random basis 2 groups
int main(int ac,char**av){int p=atoi(av[1]),d=atoi(av[2]),b=atoi(av[3]),e=atoi(av[4]),r=atoi(av[5]),Ml=atoi(av[6]),w=atoi(av[7]),m=atoi(av[8]),kappa=atoi(av[9]);char sp=av[10][0];long ns=atol(av[11]);
 initGF(p,d);V B=subfield(b);mt19937_64 g(12345);
 vector<M> G;bool cop=false;
 auto build=[&](){G.clear();
 if(sp=='L'||sp=='C'||sp=='O'){cop=true;vector<V>Z;
   if(sp=='L')for(int j=0;j<e;j++)Z.push_back(V{NG[q-1-j],1});
   if(sp=='C'){Z.push_back(V{0,1});V z{1};for(int j=0;j<e-1;j++)z=pmul(z,V{NG[q-1],1});Z.push_back(z);}
   if(sp=='O'){V z(e+1,0);z[e]=1;Z.push_back(z);}
   for(size_t a=0;a<Z.size();a++){V pr{1};for(size_t c=0;c<Z.size();c++)if(c!=a)pr=pmul(pr,Z[c]);M gr;for(int j=0;j+1<(int)Z[a].size();j++){V x(j+1,0);x[j]=1;gr.push_back(pmul(pr,x));}G.push_back(gr);}}
 else if(sp=='M')for(int j=0;j<e;j++){V x(j+1,0);x[j]=1;G.push_back(M{x});}
 else{M A;do{A.assign(e,V(e));for(auto&x:A)for(auto&y:x)y=g()%q;}while(rk(A)<e);
   if(sp=='R')for(auto&x:A)G.push_back(M{x});else{G.push_back(M{A[0]});G.push_back(M(A.begin()+1,A.end()));}}};
 build();
 int L=Ml*w*m;long T=1;if(!ns)for(int i=0;i<L;i++)T*=b;else T=ns;
 long low=0,bok=0,typed=0,vA=0,vB=0,vU=0,vT=0,vR=0,bfail_noncop=0,chk=0;int ng=G.size();map<int,long>types;
 for(long t=0;t<T;t++){Syn s(w,vector<V>(m,V(Ml)));long x=t;
  if(!ns){for(auto&a:s)for(auto&c:a)for(auto&y:c){y=B[x%b];x/=b;}}
  else{ if((sp=='R'||sp=='G')&&t%200==0)build();
   // structured: sums of few geometric / infinity / free components with low-rank coefficient tensors
   for(auto&a:s)for(auto&c:a)for(auto&y:c)y=0;int nc=g()%(r+2);
   for(int u=0;u<nc;u++){int ty=g()%4;V sq(Ml,0);if(ty==0){u8 th=B[g()%b];u8 c=1;for(int j=0;j<Ml;j++){sq[j]=c;c=mu(c,th);}}
     else if(ty==1){int o=g()%(r+1);sq[Ml-1-min(o,Ml-1)]=1;}else if(ty==2){int o=g()%(r+1);sq[min(o,Ml-1)]=1;}else{if(g()%3==0)for(auto&y:sq)y=B[g()%b];else{u8 a0=B[g()%b],a1=B[g()%b];sq[0]=B[g()%b];if(Ml>1)sq[1]=B[g()%b];for(int j=2;j<Ml;j++)sq[j]=ad(mu(a0,sq[j-2]),mu(a1,sq[j-1]));}}
     V li(w),lc(m);for(auto&y:li)y=B[g()%b];for(auto&y:lc)y=B[g()%b];int sh=g()%2;
     for(int i=0;i<w;i++)for(int c=0;c<m;c++)for(int j=0;j<Ml;j++){int jj=sh?j+i:j;u8 val=jj<Ml?sq[jj]:B[g()%b];s[i][c][j]=ad(s[i][c][j],mu(mu(li[i],lc[c]),val));}}}
  vector<M> I(ng);for(int a=0;a<ng;a++)for(auto&X:G[a])for(int i=0;i<w;i++)I[a].push_back(img(s,i,X,e-1));
  int spread=kappa*e,nu=0;for(int J=1;J<(1<<ng);J++){M A;int eb=0;for(int a=0;a<ng;a++)if(J>>a&1)A.insert(A.end(),I[a].begin(),I[a].end());else eb+=G[a].size();int k=rk(A);if(J==(1<<ng)-1)nu=k;spread=min(spread,k+kappa*eb);}
  if(g()%300==0&&e*w<=12){chk++;M all;vector<int>gi;for(int a=0;a<ng;a++)for(auto&v:I[a]){all.push_back(v);gi.push_back(a);}int best=0;
    for(int S=1;S<(1<<all.size());S++){int c=__builtin_popcount(S);if(c<=best)continue;vector<int>ct(ng,0);M A;bool ok=true;for(size_t j=0;j<all.size();j++)if(S>>j&1){A.push_back(all[j]);if(++ct[gi[j]]>kappa*(int)G[gi[j]].size())ok=false;}if(ok&&rk(A)==c)best=c;}
    if(best!=spread)vR++;}
  if(spread>r)continue;low++;
  M Ds=denoms(s,r);bool hb=!Ds.empty();bool un=hb&&uniq(s,Ds);
  if(r<e){ if(cop||Ml>=3*r){if(!hb)vB++;else if(!un)vU++;else bok++;} else{ if(!hb){bfail_noncop++;if(!partA(s,r))vA++;} else bok++;}}
  else{ if(hb&&un){bok++;continue;} typed++; int om=nu-e;bool ok=(nu==spread)&&om>=0;
    if(ok){M Ro=Rd(s,om,e-1),Re=Rd(s,e-1,e-1);if((int)Ro.size()!=w*(om+1)-(2*om+1))ok=false;M gen;for(auto&v:Ro)for(int sh=0;sh+om<=e-1;sh++){V o(w*e,0);for(int i=0;i<w;i++)for(int a=0;a<=om;a++)o[i*e+a+sh]=v[i*e+a];gen.push_back(o);}
      if(rk(gen)!=(int)Re.size())ok=false;types[om]++;}
    if(!ok){vT++; if(vT==1){printf("  first type violation: nu=%d spread=%d hb=%d s=",nu,spread,hb);for(auto&a:s){for(auto&c:a){for(auto y:c)printf("%d",y);printf(",");}printf("|");}puts("");}}}}
 printf("K=%d B=%d e=%d r=%d M=%d w=%d m=%d kappa=%d %c T=%ld low=%ld b_ok=%ld typed=%ld noncop_b_fail=%ld | viol a=%ld b=%ld uniq=%ld type=%ld rado=%ld/%ld types:",q,b,e,r,Ml,w,m,kappa,sp,T,low,bok,typed,bfail_noncop,vA,vB,vU,vT,vR,chk);for(auto&z:types)printf(" %d:%ld",z.first,z.second);puts("");}
