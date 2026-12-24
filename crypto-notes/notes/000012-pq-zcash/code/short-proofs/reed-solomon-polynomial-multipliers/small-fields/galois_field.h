// small fields GF(p^d) by tables; linear algebra and denominators on syndromes
#include <bits/stdc++.h>
using namespace std;
typedef unsigned char u8; typedef vector<u8> V; typedef vector<V> M;
int q,pc,dg; u8 AD[128][128],MU[128][128],NG[128],IV[128];
void initGF(int p,int d){pc=p;dg=d;q=1;for(int i=0;i<d;i++)q*=p;
 auto dig=[&](int x){vector<int>a(d);for(int i=0;i<d;i++){a[i]=x%p;x/=p;}return a;};
 auto und=[&](const vector<int>&a){int x=0;for(int i=d-1;i>=0;i--)x=x*p+a[i];return x;};
 for(int a=0;a<q;a++)for(int b=0;b<q;b++){auto x=dig(a),y=dig(b);for(int i=0;i<d;i++)x[i]=(x[i]+y[i])%p;AD[a][b]=und(x);}
 for(int f=0;f<q;f++){auto F=dig(f);bool ok=true;
  for(int a=0;a<q&&ok;a++)for(int b=0;b<q;b++){auto x=dig(a),y=dig(b);vector<int>z(2*d,0);
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)z[i+j]=(z[i+j]+x[i]*y[j])%p;
    for(int i=2*d-2;i>=d;i--){int c=z[i];z[i]=0;for(int j=0;j<d;j++)z[i-d+j]=((z[i-d+j]-c*F[j])%p+p)%p;}
    z.resize(d);MU[a][b]=und(z); if(a&&b&&!MU[a][b]){ok=false;break;}}
  if(ok)break;}
 for(int a=0;a<q;a++)for(int b=0;b<q;b++){if(!AD[a][b])NG[a]=b;if(MU[a][b]==1)IV[a]=b;}}
inline u8 ad(u8 a,u8 b){return AD[a][b];} inline u8 mu(u8 a,u8 b){return MU[a][b];} inline u8 sb(u8 a,u8 b){return AD[a][NG[b]];}
u8 pw(u8 a,int e){u8 r=1;while(e--)r=mu(r,a);return r;}
V subfield(int b){V r;for(int a=0;a<q;a++)if(pw(a,b)==a)r.push_back(a);return r;}
// reduce in place, return pivots (columns < nc)
vector<int> rref(M&A,int nc){vector<int>pv;int r=0,n=A.size();for(int c=0;c<nc&&r<n;c++){int s=r;while(s<n&&!A[s][c])s++;if(s==n)continue;swap(A[s],A[r]);u8 iv=IV[A[r][c]];int L=A[r].size();for(int j=c;j<L;j++)A[r][j]=mu(A[r][j],iv);
 for(int i=0;i<n;i++)if(i!=r&&A[i][c]){u8 f=NG[A[i][c]];for(int j=c;j<L;j++)A[i][j]=ad(A[i][j],mu(f,A[r][j]));}pv.push_back(c);r++;}return pv;}
int rk(M A){if(A.empty())return 0;return rref(A,A[0].size()).size();}
M nulls(M A,int nc){auto pv=rref(A,nc);vector<char>is(nc,0);for(int c:pv)is[c]=1;M N;for(int f=0;f<nc;f++)if(!is[f]){V v(nc,0);v[f]=1;for(size_t i=0;i<pv.size();i++)v[pv[i]]=NG[A[i][f]];N.push_back(v);}return N;}
V pmul(const V&a,const V&b){if(a.empty()||b.empty())return V();V c(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)c[i+j]=ad(c[i+j],mu(a[i],b[j]));return c;}
u8 pev(const V&a,u8 x){u8 r=0;for(int i=a.size()-1;i>=0;i--)r=ad(mu(r,x),a[i]);return r;}
// syndromes s[i][c][j], j<Ml.  Common denominators of degree<=r; unique fractions?
typedef vector<vector<V>> Syn;
M denoms(const Syn&s,int r){M H;int Ml=s[0][0].size();for(auto&ri:s)for(auto&sq:ri)for(int j=0;j+r<Ml;j++)H.push_back(V(sq.begin()+j,sq.begin()+j+r+1));if(H.empty())H.push_back(V(r+1,0));return nulls(H,r+1);}
V ppart(const V&D,const V&sq){int r=D.size()-1;V o(max(r,1),0);for(int a=1;a<=r;a++)for(int j=0;j<a;j++)o[a-j-1]=ad(o[a-j-1],mu(D[a],sq[j]));return o;}
bool uniq(const Syn&s,const M&Ds){for(size_t a=1;a<Ds.size();a++)for(auto&ri:s)for(auto&sq:ri){V x=pmul(ppart(Ds[0],sq),Ds[a]),y=pmul(ppart(Ds[a],sq),Ds[0]);if(x!=y)return false;}return true;}
// every combination of the rows has a denominator: all lambda in K^w (needs q>r+1)
bool partA(const Syn&s,int r){int w=s.size(),m=s[0].size(),Ml=s[0][0].size();long T=1;for(int i=0;i<w;i++)T*=q;
 for(long t=1;t<T;t++){V l(w);long x=t;for(int i=0;i<w;i++){l[i]=x%q;x/=q;}int f=0;while(!l[f])f++;if(l[f]!=1)continue;
  Syn u(1,vector<V>(m,V(Ml,0)));for(int i=0;i<w;i++)for(int c=0;c<m;c++)for(int j=0;j<Ml;j++)u[0][c][j]=ad(u[0][c][j],mu(l[i],s[i][c][j]));
  if(denoms(u,r).empty())return false;}return true;}
// image of poly X (deg<=d) times row i modulo C_{k+d}
V img(const Syn&s,int i,const V&X,int d){int m=s[0].size(),Ml=s[0][0].size();V o;for(int c=0;c<m;c++)for(int j=0;j+d<Ml;j++){u8 t=0;for(size_t a=0;a<X.size();a++)t=ad(t,mu(X[a],s[i][c][j+a]));o.push_back(t);}return o;}
// R_d as basis, coordinates (i,a) -> i*(D+1)+a padded to D
M Rd(const Syn&s,int d,int D){int w=s.size();M rows;for(int i=0;i<w;i++)for(int a=0;a<=d;a++){V X(a+1,0);X[a]=1;rows.push_back(img(s,i,X,d));}
 int L=rows[0].size();M T(L,V(rows.size()));for(size_t a=0;a<rows.size();a++)for(int b=0;b<L;b++)T[b][a]=rows[a][b];if(T.empty())T.push_back(V(rows.size(),0));
 M N=nulls(T,rows.size()),O;for(auto&v:N){V o(w*(D+1),0);for(int i=0;i<w;i++)for(int a=0;a<=d;a++)o[i*(D+1)+a]=v[i*(d+1)+a];O.push_back(o);}return O;}
