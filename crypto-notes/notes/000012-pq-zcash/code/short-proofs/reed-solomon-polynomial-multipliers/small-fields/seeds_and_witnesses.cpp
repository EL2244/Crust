// Exact laws on enumerated or sampled instances over prime fields: seed laws against eta^spread, the count of witness subsets, spans of near words, tightness of eps_1.
#include <functional>
#include "prime_field.h"
#include <map>
V dom;
M checks(const V&pts,int n,int d){M h;int sz=pts.size();for(int t=0;t<sz-d;t++){V row(n,0);for(int x:pts){long l=1;for(int y:pts)if(y!=x)l=l*md(dom[x]-dom[y])%q;l=INV[l];for(int a=0;a<t;a++)l=l*dom[x]%q;row[x]=l;}h.push_back(row);}return h;}
vector<V> gen(string g,int&w,double&de){vector<V>c;
 if(g=="pow2"||g=="pow3"){w=g[3]-'0';de=(w-1.0)/q;for(int y=0;y<q;y++)for(int a=0;a<q;a++){V x(w);int t=y;for(int i=0;i<w;i++){x[i]=t;t=t*a%q;}c.push_back(x);}}
 if(g=="tens"){w=4;de=1.0/q;for(int a=0;a<q;a++)for(int b=0;b<q;b++)for(int u=0;u<q;u++)for(int v=0;v<q;v++)c.push_back({a*u%q,a*v%q,b*u%q,b*v%q});}
 if(g=="mlin"){w=4;de=1-(1-1.0/q)*(1-1.0/q);for(int y=0;y<q;y++)for(int a=0;a<q;a++)for(int b=0;b<q;b++)c.push_back({y,y*a%q,y*b%q,y*a*b%q});}
 if(g=="nosc"){w=2;de=1.0/q;for(int a=0;a<q;a++)c.push_back({a,a*a%q});}
 return c;}
void seeds(int qq,string g,int e,int R,long trials){setq(qq);int w;double de;auto c=gen(g,w,de);double eta=de+(1-de)/q;mt19937 rg(1);long sp=1;for(int i=0;i<R;i++)sp*=q;
 long ex=1;bool all=true;for(int i=0;i<e*w*R;i++){ex*=q;if(ex>trials){all=false;break;}}if(all)trials=ex;vector<double>worst(e+1,0);
 for(long t=0;t<trials;t++){vector<M>col(e,M(w,V(R)));long x=t;int sparse=rg()%3;for(auto&a:col)for(auto&b:a)for(auto&y:b){if(all){y=x%q;x/=q;}else y=(sparse&&rg()%(sparse+1))?0:rg()%q;}
  if(!all&&rg()%2)for(int j=1;j<e;j++)if(rg()%2){int f=1+rg()%(q-1);for(int i=0;i<w;i++)for(int z=0;z<R;z++)col[j][i][z]=col[0][i][z]*f%q;}
  int spread=0;long wt=1;for(int j=0;j<e;j++)wt*=w;for(long ch=0;ch<wt;ch++){M a;long y=ch;for(int j=0;j<e;j++){a.push_back(col[j][y%w]);y/=w;}spread=max(spread,rankOf(a));}
  vector<double>d(sp,0);d[0]=1;for(int j=0;j<e;j++){map<V,int>h;for(auto&cc:c){V v(R,0);for(int z=0;z<R;z++){int s=0;for(int i=0;i<w;i++)s+=cc[i]*col[j][i][z];v[z]=s%q;}h[v]++;}
    vector<double>nd(sp,0);for(long s=0;s<sp;s++)if(d[s]>0)for(auto&kv:h){long o=0,y=s,pw=1;for(int z=0;z<R;z++){o+=((y%q+kv.first[z])%q)*pw;y/=q;pw*=q;}nd[o]+=d[s]*kv.second/c.size();}d=nd;}
  worst[spread]=max(worst[spread],*max_element(d.begin(),d.end())/pow(eta,spread));}
 printf("seeds q=%d gen=%s blocks=%d dim=%d %s %ld: max Pr/eta^spread by spread:",q,g.c_str(),e,R,all?"all":"sampled",trials);for(int t=1;t<=e;t++)printf(" %.4f",worst[t]);printf("\n");}
void witnesses(int qq,int n,int N,int nu,int m,long trials){setq(qq);dom.clear();for(int x=0;x<n;x++)dom.push_back(x);mt19937 rg(2);V all;for(int x=0;x<n;x++)all.push_back(x);M H=checks(all,n,N);vector<M>HT;
 for(unsigned S=0;S<(1u<<n);S++)if(__builtin_popcount(S)==N+nu){V p;for(int x=0;x<n;x++)if(S>>x&1)p.push_back(x);HT.push_back(checks(p,n,N));}
 auto rk=[&](const M&h,vector<M>&W){M a;for(auto&Wt:W){V row;for(auto&u:Wt)for(auto&r:h){int s=0;for(int x=0;x<n;x++)s+=r[x]*u[x];row.push_back(s%q);}a.push_back(row);}return rankOf(a);};
 long mn=1e9,cnt=0;for(long t=0;t<trials;t++){vector<M>W(nu,M(m,V(n,0)));int sp=1+rg()%6;for(auto&a:W)for(auto&b:a)for(auto&y:b)y=(rg()%sp)?0:rg()%q;if(rk(H,W)<nu)continue;cnt++;long c=0;for(auto&h:HT)c+=rk(h,W)==nu;mn=min(mn,c);}
 printf("witnesses q=%d |S|=%d N=%d nu=%d m=%d inst=%ld: min count %ld, bound %.0f\n",q,n,N,nu,m,cnt,mn,binom(n-nu,N));}
void span(int qq,int n,int k,int r,int As){setq(qq);dom.clear();for(int x=0;x<n;x++)dom.push_back(x);V all;for(int x=0;x<n;x++)all.push_back(x);M H=checks(all,n,k+r);int f=n-As;
 vector<V>W;{function<void(int,V&,int)>rec=[&](int x,V&u,int wt){if(x==n){if(wt)W.push_back(u);return;}u[x]=0;rec(x+1,u,wt);if(wt<f)for(int a=1;a<(wt?q:2);a++){u[x]=a;rec(x+1,u,wt+1);}u[x]=0;};V u(n,0);rec(0,u,0);}
 auto den=[&](const V&u){M a;for(auto&h:H){V row(r+1);for(int j=0;j<=r;j++){long z=0;for(int x=0;x<n;x++)if(u[x]){long t=h[x]*u[x]%q;for(int c=0;c<j;c++)t=t*dom[x]%q;z+=t;}row[j]=z%q;}a.push_back(row);}return rankOf(a)<=r;};
 vector<V>G;for(auto&u:W)if(den(u))G.push_back(u);long ha=0,bad=0;
 for(size_t i=0;i<G.size();i++)for(size_t j=0;j<i;j++){bool a=true;int mx=0;for(int c=0;c<q&&a;c++){V u(n);int wt=0;for(int x=0;x<n;x++){u[x]=(G[i][x]+c*G[j][x])%q;wt+=u[x]!=0;}mx=max(mx,wt);if(wt>r&&!den(u))a=false;}if(a){ha++;bad+=mx>r;}}
 printf("span q=%d |S|=%d k=%d r=%d A=%d (k+2r=%d, k+3r=%d): pairs with a denominator for each combination: %ld, with some phi_lambda != 0: %ld\n",q,n,k,r,As,k+2*r,k+3*r,ha,bad);}
void tight(int qq,int n,int N){setq(qq);dom.clear();for(int x=0;x<n;x++)dom.push_back(x);long tot=1;for(int i=N;i<n;i++)tot*=q;long cw=1;for(int i=0;i<N;i++)cw*=q;vector<V>C;for(long c=0;c<cw;c++){V p(N);long y=c;for(auto&a:p){a=y%q;y/=q;}V u(n);for(int x=0;x<n;x++)u[x]=pev(p,x);C.push_back(u);}
 vector<long>h(n+1,0);for(long id=0;id<tot;id++){V u(n,0);long y=id;for(int x=N;x<n;x++){u[x]=y%q;y/=q;}int b=0;for(auto&c:C){int a=0;for(int x=0;x<n;x++)a+=c[x]==u[x];b=max(b,a);}h[b]++;}
 double th=min(exp(n*n/4.0/q),exp(n/sqrt(q)));long cum=0;for(int a=n;a>N;a--){cum+=h[a];double mu=binom(n,a)*pow(q,-(a-N));printf("tight q=%d n=%d N=%d t=%d: %.6f <= Pr=%.6f <= %.6f %s\n",q,n,N,a-N,mu/(mu+th),(double)cum/tot,mu,(mu/(mu+th)<=(double)cum/tot&&(double)cum/tot<=mu+1e-12)?"ok":"FAIL");}}
int main(){seeds(3,"pow2",2,2,1e7);seeds(5,"pow2",2,2,1e7);seeds(3,"pow2",3,2,1e6);seeds(5,"pow3",2,2,200000);seeds(5,"pow2",3,3,40000);seeds(7,"pow3",3,3,10000);seeds(3,"tens",2,2,200000);seeds(3,"tens",3,3,30000);seeds(5,"mlin",2,2,100000);seeds(3,"mlin",3,3,30000);
 seeds(5,"nosc",2,2,1e7);seeds(11,"nosc",2,2,300000);
 witnesses(7,7,2,2,1,100000);witnesses(7,7,2,3,1,100000);witnesses(7,7,1,3,2,100000);witnesses(5,5,1,2,2,100000);witnesses(11,9,3,3,2,20000);
 span(7,6,1,2,5);span(7,6,1,2,4);span(11,8,1,3,7);span(11,9,1,3,7);span(11,9,1,3,8);span(11,8,1,3,6);span(11,10,2,3,8);
 tight(7,7,2);tight(13,7,2);tight(31,5,1);}
