// Exhaustive check, at the level of syndromes, of the lemma on relation spaces R_d and of the deterministic half of the general bound.
// Words on a set S with |S| = N+p correspond to sequences s[t] in F^(m x w), t < L = p+e-1 (s[t] = sum_x lam_x x^t V(x)).
// psi (degree <= d) is in R_d iff sum psi_{i,j} s[t+j][mu][i] = 0 for t < L-d.
// usage: relations q m w e p r [nodes...]   (no nodes: monomials)
#include "prime_field.h"
#include <omp.h>
int m,w,e,p,r,L;
M hank(const int*s,int d){M a;for(int t=0;t<L-d;t++)for(int u=0;u<m;u++){V row((d+1)*w);for(int j=0;j<=d;j++)for(int i=0;i<w;i++)row[j*w+i]=s[((t+j)*m+u)*w+i];a.push_back(row);}return a;}
bool common(const int*s,int d){ if(L-d<=0)return true; M a;for(int t=0;t<L-d;t++)for(int u=0;u<m*w;u++){V row(d+1);for(int j=0;j<=d;j++)row[j]=s[(t+j)*m*w+u];a.push_back(row);}return rankOf(a)<=d;}
int main(int c,char**v){const char*U="relations q m w e p r [nodes...]";need(c>=7,U);setq(atoi(v[1]));m=atoi(v[2]);w=atoi(v[3]);e=atoi(v[4]);p=atoi(v[5]);r=atoi(v[6]);V nodes;for(int i=7;i<c;i++)nodes.push_back(atoi(v[i]));
 need(m>0&&w>0&&w<=8&&e>0&&p>0&&r>=0&&countable((p+e-1.)*m*w)&&(c==7||c==7+e),U);L=p+e-1;int nv=L*m*w;long tot=1;for(int i=0;i<nv;i++)tot*=q; M B=basisOf(e,nodes);
 long inr=0,b1=0,b2=0,b3=0,edge=0,edgebad=0,poor=0,poorB=0,poorA=0,j1=0;
 long wt=1;for(int j=0;j<e;j++)wt*=w; long at=1;for(int i=0;i<w;i++)at*=q;
 #pragma omp parallel for schedule(dynamic,4096) reduction(+:inr,b1,b2,b3,edge,edgebad,poor,poorB,poorA,j1)
 for(long id=0;id<tot;id++){int s[64];long x=id;for(int i=0;i<nv;i++){s[i]=x%q;x/=q;}
  M H=hank(s,e-1);int nu=rankOf(H);
  if(nu<=p){ V cod(e);vector<M>K(e);for(int d=0;d<e;d++){K[d]=kernel(hank(s,d),(d+1)*w);cod[d]=(d+1)*w-K[d].size();}
   bool f1=false,f2=false,f3=false;V j(e);for(int d=0;d<e;d++){j[d]=cod[d]-(d?cod[d-1]:0);if(j[d]<0||j[d]>(d?j[d-1]:w))f1=true;}
   for(int d=1;d<e;d++)if(j[d]==j[d-1]){M g;for(auto&k:K[d-1]){V a=k;a.resize((d+1)*w,0);g.push_back(a);V b(w,0);b.insert(b.end(),k.begin(),k.end());g.push_back(b);}if(rankOf(g)!=(int)K[d].size())f2=true;}
   if(j[e-1]==0&&!common(s,nu))f3=true;
   if(nu<p){inr++;b1+=f1;b2+=f2;b3+=f3;j1+=j[e-1]>0;}else{edge++;edgebad+=(f1||f2||f3);} }
  if(r<e&&p>r){ // columns X_j U_i
   int R=H.size();vector<M>col(e,M(w,V(R)));for(int j=0;j<e;j++)for(int i=0;i<w;i++)for(int t=0;t<R;t++){int a=0;for(int l=0;l<e;l++)a+=B[j][l]*H[t][l*w+i];col[j][i][t]=a%q;}
   int spread=0;for(long ch=0;ch<wt&&spread<=r;ch++){M a;long y=ch;for(int j=0;j<e;j++){a.push_back(col[j][y%w]);y/=w;}spread=max(spread,rankOf(a));}
   if(spread<=r){poor++; if(!common(s,r))poorB++;
    bool bad=false;for(long a=1;a<at&&!bad;a++){int co[8];long y=a;for(int i=0;i<w;i++){co[i]=y%q;y/=q;}
      M h;for(int t=0;t<L-r;t++)for(int u=0;u<m;u++){V row(r+1);for(int j=0;j<=r;j++){int z=0;for(int i=0;i<w;i++)z+=co[i]*s[((t+j)*m+u)*w+i];row[j]=z%q;}h.push_back(row);} if(rankOf(h)>r)bad=true;}
    poorA+=bad;}}
 }
 string basis=nodes.empty()?"mono":"lagr";for(int x:nodes)basis+=","+to_string(x);
 printf("q=%d m=%d w=%d e=%d p=%d r=%d basis=%s total=%ld | relations: cases nu<p %ld (l>0: %ld) violations codimension/generation/denominator %ld/%ld/%ld ; nu=p cases %ld failing %ld | spread<=r: %ld, some combination without D %ld, without common D %ld\n",q,m,w,e,p,r,basis.c_str(),tot,inr,j1,b1,b2,b3,edge,edgebad,poor,poorA,poorB);}
