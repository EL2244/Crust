// Seeded short multipliers: Lagrange basis, kappa independent generated summands per node.
// Claim (kappa = m+1, e <= r <= 2e-2, p >= r+1): spread <= r and no common denominator imply spread = nu.
// The spread is computed by brute force over subsets of kappa rows per node. Exhaustive over syndromes.
// usage: short_seeds q m w e p kappa [nodes...]
#include "prime_field.h"
#include <omp.h>
int m,w,e,p,L,kappa;
M hank(const int*s,int d){M a;for(int t=0;t<L-d;t++)for(int u=0;u<m;u++){V row((d+1)*w);for(int j=0;j<=d;j++)for(int i=0;i<w;i++)row[j*w+i]=s[((t+j)*m+u)*w+i];a.push_back(row);}return a;}
bool common(const int*s,int d){if(L-d<=0)return true;M a;for(int t=0;t<L-d;t++)for(int u=0;u<m*w;u++){V row(d+1);for(int j=0;j<=d;j++)row[j]=s[(t+j)*m*w+u];a.push_back(row);}return rankOf(a)<=d;}
int main(int c,char**v){const char*U="short_seeds q m w e p kappa [nodes...]";need(c>=7,U);setq(atoi(v[1]));m=atoi(v[2]);w=atoi(v[3]);e=atoi(v[4]);p=atoi(v[5]);kappa=atoi(v[6]);V nodes;for(int i=7;i<c;i++)nodes.push_back(atoi(v[i]));
 need(m>0&&w>0&&w<31&&e>0&&p>0&&kappa>0&&countable((p+e-1.)*m*w)&&(c==7||c==7+e),U);L=p+e-1;int nv=L*m*w;long tot=1;for(int i=0;i<nv;i++)tot*=q;M B=basisOf(e,nodes);V sub;for(int S=0;S<(1<<w);S++)if(__builtin_popcount(S)==min(kappa,w))sub.push_back(S);long wt=1;for(int j=0;j<e;j++)wt*=sub.size();
 int rmax=min(2*e-2,p-1);long in=0,bad=0;
 #pragma omp parallel for schedule(dynamic,4096) reduction(+:in,bad)
 for(long id=0;id<tot;id++){int s[64];long x=id;for(int i=0;i<nv;i++){s[i]=x%q;x/=q;}M H=hank(s,e-1);int R=H.size();
  vector<M>col(e,M(w,V(R)));for(int j=0;j<e;j++)for(int i=0;i<w;i++)for(int t=0;t<R;t++){int a=0;for(int l=0;l<e;l++)a+=B[j][l]*H[t][l*w+i];col[j][i][t]=a%q;}
  int spread=0;for(long ch=0;ch<wt&&spread<=rmax;ch++){M a;long y=ch;for(int j=0;j<e;j++){int S=sub[y%sub.size()];y/=sub.size();for(int i=0;i<w;i++)if(S>>i&1)a.push_back(col[j][i]);}spread=max(spread,rankOf(a));}
  if(spread>rmax)continue;int nu=rankOf(H);for(int r=max(e,spread);r<=rmax;r++)if(!common(s,r)){in++;bad+=(nu!=spread);}}
 printf("q=%d m=%d w=%d e=%d p=%d kappa=%d %s: (instance,r) with spread<=r and no common D: %ld, with spread<nu: %ld\n",q,m,w,e,p,kappa,nodes.empty()?"mono":"lagr",in,bad);}
