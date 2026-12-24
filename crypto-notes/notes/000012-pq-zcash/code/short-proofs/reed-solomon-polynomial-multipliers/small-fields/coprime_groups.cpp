// Coprime groups (CRT), capacity kappa*d: spread against common denominators, exhaustive over syndromes.
// Claims: r<e, spread<=r => common D;  e<=r<=2e-2, kappa>=m+1, spread<=r, no common D => spread = nu.   usage: coprime_groups q m w p kappa mod1,mod2,.. (coefficients low to high)
#include "prime_field.h"
#include <omp.h>
#include <sstream>
int m,w,e,p,L,kappa;
M hank(const int*s,int d){M a;for(int t=0;t<L-d;t++)for(int u=0;u<m;u++){V row((d+1)*w);for(int j=0;j<=d;j++)for(int i=0;i<w;i++)row[j*w+i]=s[((t+j)*m+u)*w+i];a.push_back(row);}return a;}
bool common(const int*s,int d){if(L-d<=0)return true;M a;for(int t=0;t<L-d;t++)for(int u=0;u<m*w;u++){V row(d+1);for(int j=0;j<=d;j++)row[j]=s[(t+j)*m*w+u];a.push_back(row);}return rankOf(a)<=d;}
int main(int c,char**v){const char*U="coprime_groups q m w p kappa mod1,mod2,..";need(c==7,U);setq(atoi(v[1]));m=atoi(v[2]);w=atoi(v[3]);p=atoi(v[4]);kappa=atoi(v[5]);M mods;{stringstream ss(v[6]);string a;while(getline(ss,a,',')){V z;for(char ch:a)z.push_back(ch-'0');need(z.size()>1,U);mods.push_back(z);}}
 int G=mods.size();e=0;for(auto&z:mods)e+=z.size()-1;need(m>0&&w>0&&p>0&&kappa>0&&e>0&&countable((p+e-1.)*m*w)&&w*e<31,U);L=p+e-1;vector<M>bas(G);vector<V>sub(G);long wt=1;
 for(int g=0;g<G;g++){V co={1};for(int h=0;h<G;h++)if(h!=g)co=pmul(co,mods[h]);int d=mods[g].size()-1;for(int j=0;j<d;j++){V x(j,0);x.insert(x.end(),co.begin(),co.end());x.resize(e,0);bas[g].push_back(x);}
  for(int S=0;S<(1<<(w*d));S++)if(__builtin_popcount(S)==min(kappa,w)*d)sub[g].push_back(S);wt*=sub[g].size();}
 int nv=L*m*w;long tot=1;for(int i=0;i<nv;i++)tot*=q;int rmax=min(kappa>1?2*e-2:e-1,p-1);long in1=0,b1=0,in2=0,b2=0;
 #pragma omp parallel for schedule(dynamic,4096) reduction(+:in1,b1,in2,b2)
 for(long id=0;id<tot;id++){int s[64];long x=id;for(int i=0;i<nv;i++){s[i]=x%q;x/=q;}M H=hank(s,e-1);int R=H.size();vector<M>col(G);
  for(int g=0;g<G;g++)for(auto&b:bas[g])for(int i=0;i<w;i++){V y(R);for(int t=0;t<R;t++){int a=0;for(int l=0;l<e;l++)a+=b[l]*H[t][l*w+i];y[t]=a%q;}col[g].push_back(y);}
  int spread=0;for(long ch=0;ch<wt&&spread<=rmax;ch++){M a;long y=ch;for(int g=0;g<G;g++){int S=sub[g][y%sub[g].size()];y/=sub[g].size();for(size_t i=0;i<col[g].size();i++)if(S>>i&1)a.push_back(col[g][i]);}spread=max(spread,rankOf(a));}
  if(spread>rmax)continue;int nu=rankOf(H);for(int r=spread;r<=rmax;r++){bool cm=common(s,r);if(r<e){in1++;b1+=!cm;}else if(!cm){in2++;b2+=nu!=spread;}}}
 printf("q=%d m=%d w=%d e=%d p=%d kappa=%d mods=%s: r<e cases %ld without D %ld; r>=e no-D cases %ld with spread<nu %ld\n",q,m,w,e,p,kappa,v[6],in1,b1,in2,b2);}
