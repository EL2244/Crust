// Exact hull (GMP integers) of the division steps with public periodic signs and increments, or with signs from an automaton. No rounding: after n steps
// coordinates are whole numbers times 2^-n.  E: (2x, y)  S: (2y, y + s x)  N: (2x, y + s x).
// With S = auto, A is the number of a sign automaton of divstep_rules.cpp, and the hulls are kept by counter and state.
// usage: exact S A M W   S signs e.g. --+, A increments e.g. 011, M = f_0, W = the greatest g_0 (both decimal or 2^k or 2^k+2^j), least g_0 = 0
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <algorithm>
using namespace std;
typedef mpz_class Z; struct P{Z x,y;};
static Z num(const string&s){Z r=0; size_t i=0; int sg=1; while(i<s.size()){size_t j=i; while(j<s.size()&&s[j]!='+'&&s[j]!='-')j++; string t=s.substr(i,j-i); Z v; if(t.substr(0,2)=="2^"){Z o=1; v=o<<atoi(t.c_str()+2);} else v=Z(t); r+=sg*v; if(j<s.size())sg=s[j]=='+'?1:-1; i=j+1;} return r;}
static int cr(const P&o,const P&a,const P&b){ static Z p,q,r,s; p=a.x-o.x;q=b.y-o.y;r=a.y-o.y;s=b.x-o.x; p*=q; r*=s; return cmp(p,r);}  // >0 left turn
// v stands for v and -v. Leaves the extreme points only (one of each pair).
static void hull(vector<P>&v){
  for(auto&p:v) if(sgn(p.x)<0||(sgn(p.x)==0&&sgn(p.y)<0)){p.x=-p.x;p.y=-p.y;}
  sort(v.begin(),v.end(),[](const P&a,const P&b){int c=cmp(a.x,b.x); return c<0||(c==0&&cmp(a.y,b.y)<0);});
  int m=v.size(); vector<P> h; h.reserve(2*m);
  auto add=[&](const P&q){while(h.size()>=2&&cr(h[h.size()-2],h[h.size()-1],q)<=0)h.pop_back(); h.push_back(q);};
  for(int i=m-1;i>=0;i--)add(P{-v[i].x,-v[i].y}); for(int i=0;i<m;i++)add(v[i]);
  v.assign(h.begin()+1,h.end()); }
int main(int c,char**v){ string S=v[1],A=v[2]; int L=S.size(); Z M=num(v[3]),W=num(v[4]); bool verb=c>5;
  bool au=S=="auto"; long w=au?atol(v[2]):0;   // key: 2 * counter + state
  map<long,vector<P>> T,U; T[w>>20]={P{M,0},P{M,W}}; Z lim=1; long ymax=0; size_t pm=0;
  for(int n=0;;n++){ int s=S[n%L]=='-'?-1:1, a=au?1:A[n%L]-'0'; U.clear();
    for(auto&kv:T){ long y=kv.first>>1; int q=kv.first&1,k=2*(y<=-2?0:y>=2?4:y+2)+q; if(au)s=q?-1:1;
      auto&E=U[2*(y+a)+(w>>k&1)]; for(auto&p:kv.second)E.push_back(P{2*p.x,p.y});
      auto&Q=U[2*(y>=0?-y:y+a)+(w>>(10+k)&1)]; for(auto&p:kv.second)Q.push_back(P{y>=0?Z(2*p.y):Z(2*p.x),s>0?Z(p.y+p.x):Z(p.y-p.x)}); }
    lim*=2; T.clear(); Z F=0;
    for(auto&kv:U){ Z mx=0,my=0; for(auto&p:kv.second){ if(mpz_cmpabs(p.x.get_mpz_t(),mx.get_mpz_t())>0)mx=abs(p.x); if(mpz_cmpabs(p.y.get_mpz_t(),my.get_mpz_t())>0)my=abs(p.y);} 
      if(my<lim||mx<lim)continue; // |g| < 1: g = 0, final; |f| < 1: no such state
      hull(kv.second); pm=max(pm,kv.second.size()); if(mx>F)F=mx; ymax=max(ymax,labs(kv.first>>1)); T[kv.first].swap(kv.second);}
    if(T.empty()){printf("N %d  s %s a %s  M %s W %s  max |y| %ld, points %zu\n",n+1,v[1],v[2],v[3],v[4],ymax,pm); return 0;}
    if(verb&&(n+1)%50==0){Z q=F/lim; printf("after %d: states %zu, |f| < 2^%zu\n",n+1,T.size(),mpz_sizeinbase(q.get_mpz_t(),2)); fflush(stdout);}
    if(n>6000){printf("none\n");return 1;}
  }}
