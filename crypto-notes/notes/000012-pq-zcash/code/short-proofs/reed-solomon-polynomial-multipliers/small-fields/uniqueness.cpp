// Uniqueness of fractions under short multipliers: l = 0 (last step of the codimensions of the R_d), nu <= r < p. Two common denominators D, D' give the same fractions
// iff Q_D/D = Q_D'/D', Q_D = polynomial part of D * sum s_t X^(-t-1). Exhaustive over syndromes. usage: uniqueness q w e p
#include "prime_field.h"
#include <omp.h>
int w,e,p,L;
M hank(const int*s,int d){M a;for(int t=0;t<L-d;t++){V row((d+1)*w);for(int j=0;j<=d;j++)for(int i=0;i<w;i++)row[j*w+i]=s[(t+j)*w+i];a.push_back(row);}return a;}
int main(int c,char**v){const char*U="uniqueness q w e p";need(c==5,U);setq(atoi(v[1]));w=atoi(v[2]);e=atoi(v[3]);p=atoi(v[4]);need(w>0&&e>0&&p>0&&countable((p+e-1.)*w),U);L=p+e-1;long tot=1;for(int i=0;i<L*w;i++)tot*=q;long in0=0,bad0=0,in1=0,bad1=0,sm=0;
 #pragma omp parallel for schedule(dynamic,4096) reduction(+:in0,bad0,in1,bad1,sm)
 for(long id=0;id<tot;id++){int s[64];long x=id;for(int i=0;i<L*w;i++){s[i]=x%q;x/=q;}int nu=rankOf(hank(s,e-1));if(nu>=p)continue;int j=nu-(e>1?rankOf(hank(s,e-2)):0);
  for(int r=nu;r<p;r++){M a;for(int t=0;t<L-r;t++)for(int u=0;u<w;u++){V row(r+1);for(int l=0;l<=r;l++)row[l]=s[(t+l)*w+u];a.push_back(row);}M K=kernel(a,r+1);bool bad=false;
   for(size_t b=1;b<K.size()&&!bad;b++)for(int u=0;u<w;u++){auto Qf=[&](const V&D){V Q(r+1,0);for(int d=0;d<r;d++){int z=0;for(int l=d+1;l<=r;l++)z+=D[l]*s[(l-d-1)*w+u];Q[d]=z%q;}return Q;};
     if(pmul(K[0],Qf(K[b]))!=pmul(K[b],Qf(K[0])))bad=true;}
   if(j==0){in0++;bad0+=bad;sm+=(L<2*r&&K.size()>1);}else{in1++;bad1+=bad;}}}
 printf("q=%d w=%d e=%d p=%d: l=0 cases %ld (|S|<k+2r with two denominators: %ld) not unique %ld; l>0 cases %ld not unique %ld\n",q,w,e,p,in0,sm,bad0,in1,bad1);}
