// g++ -O2 -fopenmp moments.cpp -o moments; ./moments w s R L prints log2 of the s-th moment bound of the cover probability for r = 1..R paths of length L
#include <bits/stdc++.h>
using namespace std; int w,s; typedef vector<array<signed char,3>> St; // role -1 none,0 cur,k = positions left incl. this one until hop
string key(const St&a){int p[3]={0,1,2};string best;do{vector<int> c;for(auto&v:a){int x=0;for(int i=0;i<s;i++)x=x*6+v[p[i]]+1;c.push_back(x);}sort(c.begin(),c.end());string t(c.begin(),c.end());if(best.empty()||t<best)best=t;}while(next_permutation(p,p+s));return best;}
St dec(const string&k){St a;for(unsigned char x:k){array<signed char,3>v={-1,-1,-1};int y=x;for(int i=s-1;i>=0;i--){v[i]=y%6-1;y/=6;}a.push_back(v);}return a;}
unordered_map<string,int> ID;vector<string> L;int gid(const string&k){auto it=ID.find(k);if(it!=ID.end())return it->second;ID[k]=L.size();L.push_back(k);return L.size()-1;}
struct E{int a,b;unsigned char nf,ni;double f;};vector<E> ed;
void step(int from,St&a,int nf,int ni){bool hop[3]={0,0,0};for(auto&v:a)for(int j=0;j<s;j++)if(v[j]==1)hop[j]=1;
 double t=0;int n=1;for(int i=0;i<s;i++)n*=4;for(int y=0;y<n;y++){double p=1;for(auto&v:a){int ok=15;for(int j=0;j<s;j++){int d=(y>>(2*j))&3;if(v[j]<0)continue;if(v[j]==0&&hop[j])ok&=~(1<<d);else ok&=1<<d;}p*=__builtin_popcount(ok)/4.;if(p==0)break;}t+=p;}t/=n;if(t==0)return;
 St b;for(auto v:a){bool any=0;for(int j=0;j<s;j++){if(v[j]==0&&hop[j])v[j]=-1;else if(v[j]>0)v[j]--;if(v[j]>=0)any=1;}if(any)b.push_back(v);}ed.push_back({from,gid(key(b)),(unsigned char)nf,(unsigned char)ni,t});}
void intro(int from,St&a,int j,int nf,int ni){if(j==s){step(from,a,nf,ni);return;}intro(from,a,j+1,nf,ni);for(size_t k=0;k<a.size();k++)if(a[k][j]<0){a[k][j]=w;intro(from,a,j+1,nf,ni+1);a[k][j]=-1;}array<signed char,3>v={-1,-1,-1};v[j]=w;a.push_back(v);intro(from,a,j+1,nf+1,ni+1);a.pop_back();}
vector<int> s0;void init(St&a,int j){if(j==s){s0.push_back(gid(key(a)));return;}for(size_t k=0;k<a.size();k++){a[k][j]=0;init(a,j+1);a[k][j]=-1;}array<signed char,3>v={-1,-1,-1};v[j]=0;a.push_back(v);init(a,j+1);a.pop_back();}
int main(int c,char**g){if(c==5)w=atoi(g[1]),s=atoi(g[2]);if(c!=5||w<1||w>4||s<1||s>3||atoi(g[3])<0)return fputs("usage: moments w s R L, with w from 1 to 4 and s from 1 to 3\n",stderr),2;
 int R=atoi(g[3]),Lp=atoi(g[4]);St a;init(a,0);for(size_t i=0;i<L.size();i++){St x=dec(L[i]);intro(i,x,0,0,0);}fprintf(stderr,"%zu %zu\n",L.size(),ed.size());
 int n=L.size();vector<char> fin(n);vector<int> sz(n);for(int i=0;i<n;i++){St x=dec(L[i]);sz[i]=x.size();fin[i]=1;for(auto&v:x)for(int j=0;j<s;j++)if(v[j]>0)fin[i]=0;}
 vector<double> o(R+1);
 #pragma omp parallel for schedule(dynamic)
 for(int r=1;r<=R;r++){double ff[32][4];for(int z=0;z<32;z++){ff[z][0]=1;for(int k=1;k<4;k++)ff[z][k]=ff[z][k-1]*max(r-z-k+1,0);}vector<double>v(n,0),u(n);for(int i:s0)v[i]+=ff[0][sz[i]];double ls=0;for(int p=1;p<=Lp;p++){fill(u.begin(),u.end(),0);for(auto&e:ed)if(p>1||!e.ni)u[e.b]+=v[e.a]*e.f*ff[sz[e.a]][e.nf];double m=*max_element(u.begin(),u.end());for(auto&x:u)x/=m;ls+=log2(m);v.swap(u);}double t=0;for(int i=0;i<n;i++)if(fin[i])t+=v[i];o[r]=ls+log2(t);}
 for(int r=1;r<=R;r++)printf("%d %.6f\n",r,o[r]);}
