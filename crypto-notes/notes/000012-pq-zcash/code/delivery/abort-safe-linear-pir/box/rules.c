// lattice box, one row query, J = 1, 2: r in the box, r' in clear with delta, mu secret; exact check.  One rule dropped at a time
#include "box.h"
#define R 2048
#define B 512
static int rank(u16(*A)[R],int n){int r=0;static u32 M[8][64];for(int i=0;i<n;i++)for(int j=0;j<64;j++)M[i][j]=A[i][j];for(int c=0;c<64&&r<n;c++){int f=r;while(f<n&&!M[f][c])f++;if(f==n)continue;for(int j=0;j<64;j++){u32 t=M[f][j];M[f][j]=M[r][j];M[r][j]=t;}for(int i=r+1;i<n;i++){u64 x=M[i][c],y=M[r][c];for(int j=0;j<64;j++)M[i][j]=(y*M[i][j]+(PP-x)*M[r][j])%PP;}r++;}return r;} // on the first 64 places
int main(){u32 s[8]={1},cs[8]={9};Par*p=par(s);i16*d=al(2L*R*B+64),*e=al(2L*R*B+64);for(long i=0;i<(long)R*B;i++)e[i]=d[i]=cen(rnd()%PP);Lin L=dense(d,R,B/32),M=dense(e,R,B/32);const Lin*H[1]={&L},*A[1]={&M};View*V=view(p,1,H,1,1),*W=view(p,1,A,1,1);prep(V,1);
 Sec*S=al(sizeof(Sec));u16*r=al(2*R),q[2][R],q0[2][R],dl[R],h[R],mu[2],*o[2]={al(2*B),al(2*B)},*t=al(2*N+64),*w=al(2*N+64),*y[2]={al(2*B),al(2*B)};u8*m1=al(b_m1(V)+64),*c=al(b_c(V)+64);unip(q0[0],2*R,cs,1,0);const char*nm[]={"honest","lie orthogonal to a stale r', fresh r' used","r' known before the first reply","mu shown too"};
 for(int J=1;J<3;J++){i64 et[3];if(J==1)et[0]=q0[0][78],et[1]=PP-q0[0][77],et[2]=0;else for(int a=0;a<3;a++)et[a]=mp((i64)q0[0][77+(a+1)%3]*q0[1][77+(a+2)%3]-(i64)q0[0][77+(a+2)%3]*q0[1][77+(a+1)%3]);for(int a=0;a<3;a++)e[32*(77+a)]=cen(mp(d[32*(77+a)]+et[a]));prep(W,1);
  for(int a=0;a<4;a++){int ps[2]={0},fo=0;for(int b=0;b<2;b++)for(int it=0;it<200;it++){s[1]++;int f=b?100+it:77;gen(V,S,s,m1,&r);first(a?W:V,m1,c,t,1);unip(q[0],2*R,s,70,0);if(a==2)memcpy(q,q0,4*R);unip(mu,2,s,71,0);
    for(int i=0;i<R;i++){i64 x=i==f;for(int j=0;j<J;j++)x-=(i64)mu[j]*q[j][i];h[i]=mp(x);dl[i]=mp(h[i]-r[i]);}u16*x=dl;lin(&L,(void*)&x,1,o,1);i64 g=0;if(a)for(int i=0;i<3;i++){i64 z=!i-dl[77+i];if(a==3)for(int j=0;j<J;j++)z-=(i64)mu[j]*q[j][77+i];g+=et[i]*mp(z);}
    u16*v2[2]={q[0],q[1]};lin(&L,(void*)v2,J,y,1);dec(V,S,c,w);x=h;lin(&L,(void*)&x,1,o+1,1);int ok=1,tr=1;for(int i=0;i<B;i++){i64 z=mp(t[i]+w[i]+o[0][i]-(i?0:g));ok&=z==o[1][i];for(int j=0;j<J;j++)z+=(i64)mu[j]*y[j][i];tr&=z%PP==mp(d[L.co[i/32]+32*f+i%32]);}ps[b]+=ok;fo+=ok&!tr;}
   printf("J %d %s: pass asked %d / not %d of 200, false %d\n",J,nm[a],ps[0],ps[1],fo);}}
 // two shifts, no lie: the server tests whether their difference lies in the span of the 2J masks r'
 static u16 z[5][R],u[2][R],m[4];for(int J=1;J<3;J++)for(int a=0;a<2;a++){int k[2]={0};for(int b=0;b<2;b++)for(int it=0;it<100;it++){s[1]++;unip(z[0],2*J*R,s,70,0);unip(m,4,s,71,0);
    for(int g=0;g<2;g++){if(!g||!a)s[1]++,gen(V,S,s,m1,&r);for(int i=0;i<R;i++){i64 x=(i==5+b*g)-r[i];for(int j=g*J;j<g*J+J;j++)x-=(i64)m[j]*z[j][i];u[g][i]=mp(x);}}
    for(int i=0;i<R;i++)z[2*J][i]=mp(u[0][i]-u[1][i]);k[b]+=rank(z,2*J+1)<=2*J;}
   printf("J %d two shifts on %s: the test fires, same need %d / other need %d of 100\n",J,a?"one r":"fresh r",k[0],k[1]);}}
