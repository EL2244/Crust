// small p, ideal fully malleable box: best liar found by alternation (exact gap), then sessions.  usage: malleable_box fam p a Q J rho mode C [beta n]
// fam a: Q queries of length a, J masks.  fam c: a coordinates, Q primes of degree rho, J short masks.  r' is shown with delta, mu is secret.  mode 0 the protocol, 1 r' known before the reply, 2 mu shown too, 3 delta before the reply, 4 few alarms
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64;typedef unsigned u32;typedef unsigned short u16;
static u64 s0=88172645463325252ULL;static inline u64 rn(){s0^=s0<<13;s0^=s0>>7;s0^=s0<<17;return s0*0x2545F4914F6CDD1DULL;}static inline u32 ru(u32 n){return(rn()>>32)*n>>32;}
int p,a,Q,J,rho,mode,C,G,H,M,M1,NV;u16*ad,*sh;long X;unsigned char*g;signed char*ph;unsigned char*cv,*Dp,*Df;float*N_;
int ip(int b,int e){int r=1;while(e--)r*=b;return r;} void dg(int x,int*d,int n){for(int i=0;i<n;i++)d[i]=x%p,x/=p;} int un(int*d,int n){int x=0;while(n--)x=x*p+d[n];return x;}
static inline int V(int r,int h,int m){if(mode==0||mode==4)return m/M1*G+ad[(long)r*G+sh[m]];if(mode==1)return h*G+ad[(long)r*G+sh[(long)h*M1+m]];if(mode==2)return m*G+ad[(long)r*G+sh[m]];return ad[(long)r*G+sh[(long)h*M1+m]];}
double w[256];
double stepA(int fix){memset(N_,0,4L*NV*C);memset(w,0,sizeof w);for(int h=0;h<H;h++)for(int r=0;r<G;r++){int c=g[(long)h*G+r];w[c]++;for(int m=0;m<M;m++)N_[(long)V(r,h,m)*C+c]++;}
 double tv=0,T=(double)X*M;for(int c=0;c<C;c++)w[c]/=X;for(int v=0;v<NV;v++){double t=0,b=-1;for(int c=0;c<C;c++)t+=N_[(long)v*C+c];for(int c=0;c<(fix?1:C);c++){double x=N_[(long)v*C+c]/T-w[c]/NV,y=(t-N_[(long)v*C+c])/T-(1-w[c])/NV,s=fabs(x)+fabs(y);if(s>b)b=s,cv[v]=c,Dp[v]=x>0,Df[v]=y>0;}ph[v]=Dp[v]-Df[v];tv+=b/2;}return tv;}
float*Zb;int cmp(const void*x,const void*y){float u=*(float*)x,v=*(float*)y;return u<v?-1:u>v;}
void stepB(double be){double mn[256]={0};for(int v=0;v<NV;v++)mn[cv[v]]+=ph[v]*(double)M/NV;for(int h=0;h<H;h++)for(int r=0;r<G;r++){float z[256];for(int c=0;c<C;c++)z[c]=-mn[c];for(int m=0;m<M;m++){int v=V(r,h,m);z[cv[v]]+=ph[v];}
  if(be>0)Zb[(long)h*G+r]=z[0]+(rn()>>40)*1e-9;else{int b=0;for(int c=1;c<C;c++)if(z[c]>z[b])b=c;g[(long)h*G+r]=b;}}
 if(be>0){int n=200001;float*t=malloc(4*n);for(int i=0;i<n;i++)t[i]=Zb[(u64)(((unsigned __int128)rn()*X)>>64)];qsort(t,n,4,cmp);float th=t[(int)(be*n)];for(long i=0;i<X;i++)g[i]=Zb[i]<th;free(t);}}
int main(int n_,char**v_){if(n_<9)return fputs("usage: malleable_box fam p a Q J rho mode C [beta n]\n",stderr),2;int fam=v_[1][0];p=atoi(v_[2]);a=atoi(v_[3]);Q=atoi(v_[4]);J=atoi(v_[5]);rho=atoi(v_[6]);mode=atoi(v_[7]);C=atoi(v_[8]);if(C<1||C>256)return fputs("C out of range\n",stderr),2;double be=n_>9?atof(v_[9]):0;int ns=n_>10?atoi(v_[10]):1;
 int dG=a*Q*rho,dH=a*J*rho,dM=Q*J*rho;G=ip(p,dG);H=ip(p,dH);M=M1=ip(p,dM);double lam=pow(p,-J*rho/2.);int x[32],y[32],z[64],Vp[16]={1},dv=0;
 if(fam=='c')for(int f=0,k=0;k<Q;f++){dg(f,x,rho);x[rho]=1;int ok=1;for(int t=0;t<p;t++){int e=0;for(int i=rho;i>=0;i--)e=(e*t+x[i])%p;ok&=e!=0;}if(ok){memset(z,0,sizeof z);for(int i=0;i<=dv;i++)for(int j=0;j<=rho;j++)z[i+j]=(z[i+j]+Vp[i]*x[j])%p;dv+=rho;memcpy(Vp,z,4*(dv+1));k++;}}
 ad=malloc(2L*G*G);for(int i=0;i<G;i++)for(int j=0;j<G;j++){dg(i,x,dG);dg(j,y,dG);for(int k=0;k<dG;k++)x[k]=(x[k]+y[k])%p;ad[(long)i*G+j]=un(x,dG);}
 sh=malloc(2L*H*M);for(int h=0;h<H;h++)for(int m=0;m<M;m++){dg(h,x,dH);dg(m,y,dM);int o[32]={0};
  if(fam=='a'){for(int i=0;i<Q;i++)for(int j=0;j<J;j++)for(int k=0;k<a;k++)o[i*a+k]=(o[i*a+k]+y[i*J+j]*x[j*a+k])%p;}
  else for(int k=0;k<a;k++){memset(z,0,sizeof z);for(int j=0;j<J;j++)for(int i=0;i<dv;i++)for(int l=0;l<rho;l++)z[i+l]=(z[i+l]+y[j*dv+i]*x[(j*a+k)*rho+l])%p;for(int i=dv+rho;i>=dv;i--)for(int l=0;l<=dv;l++)z[i-dv+l]=(z[i-dv+l]+(p-Vp[l])*z[i])%p;for(int i=0;i<dv;i++)o[k*dv+i]=z[i];}
  sh[(long)h*M+m]=un(o,dG);}
 printf("%c p %d a %d Q %d J %d rho %d mode %d C %d lam %.4f",fam,p,a,Q,J,rho,mode,C,lam);long S=4000000;
 if(mode==3){long k[2]={0};for(int b=0;b<2;b++)for(long i=0;i<S/4;i++){int r=ru(G),h=ru(H),m=ru(M),d=b?ru(G):V(r,h,m),ok=0;for(int t=0;t<M;t++)ok|=V(r,h,t)==d;k[b]+=ok;}printf(" sessions 1e6 pass %.4f / %.4f\n",k[0]*4./S,k[1]*4./S);return 0;}
 int H0=H;if(mode!=1)M=H*M1,H=1;NV=mode==2?M*G:H0*G;X=(long)G*H;g=malloc(X);unsigned char*bg=malloc(X);ph=malloc(NV);cv=malloc(NV);Dp=malloc(NV);Df=malloc(NV);N_=malloc(4L*NV*C);if(be>0)Zb=malloc(4*X);
 double best=-1,wk=(double)X*M;int R=wk>2e7?1:wk>2e6?3:12,I=mode==4?25:wk>5e8?5:12;for(int t=0;t<R;t++){for(int v=0;v<NV;v++)cv[v]=be>0?0:ru(C),ph[v]=rn()>>63?1:-1;double l=-1;for(int i=0;i<I;i++){stepB(be);double tv=stepA(be>0);if(tv>best)best=tv,memcpy(bg,g,X);if(tv<l+1e-6)break;l=tv;}}
 memcpy(g,bg,X);stepA(be>0);
 if(mode<4){long k[2]={0};for(int b=0;b<2;b++)for(long i=0;i<S;i++){int r=ru(G),h=ru(H),v=b?ru(NV):V(r,h,ru(M));k[b]+=g[(long)h*G+r]==cv[v]?Dp[v]:Df[v];}double u=k[0]*1./S,t=k[1]*1./S;printf(" exact %.4f = %.2f lam; 4e6 sessions %.4f +- %.4f\n",best,best/lam,u-t,3*sqrt((u*(1-u)+t*(1-t))/S));return 0;}
 double*la=malloc(8*NV),*lp=malloc(8*NV),al=0;for(int v=0;v<NV;v++){double q=N_[2L*v+1]/(N_[2L*v]+N_[2L*v+1]);la[v]=log(q/w[1]+1e-30);lp[v]=log((1-q)/w[0]+1e-30);}S=1000000;long k[2]={0};
 for(int b=0;b<2;b++)for(long i=0;i<S;i++){double L=0;for(int j=0;j<ns;j++){int r=ru(G),h=ru(H),v=b?ru(NV):V(r,h,ru(M));if(g[(long)h*G+r]){L+=la[v];al+=b;break;}L+=lp[v];}k[b]+=L>0;}
 al/=S;printf(" beta %.4f n %d stop at the first alarm, alarms %.2f: 1e6 runs gap %.4f +- .002; sqrt(2 n a) lam %.3f, n lam %.2f, one session %.4f <= %.4f\n",w[1],ns,al,(k[0]-k[1])*1./S,sqrt(2*ns*al)*lam,ns*lam,best,sqrt(2*w[1])*lam);}
