// cc -O2 -o ask_check ask_check.c && ./ask_check 10   (argument: payments a second)
// An epoch tree (each node is one call of TurboSHAKE128's permutation, Keccak-p[1600,12], from Bertoni et al., ePrint 2023/342; toy tags), prefix asks, replies in bytes, keyless verdict, tamper controls (an unserved prefix passes only when a leaf served for another prefix covers it)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u; typedef struct{u w[4];}W;
// Keccak-p[1600,12], written from the step mappings of FIPS 202, section 3.2. Lane (x,y) is A[x+5*y].
static int rho[25]; static u iota[24];
static u rot(u v,int n){return n?v<<n|v>>(64-n):v;}
static void tables(void){
 for(int t=0,x=1,y=0;t<24;t++){rho[x+5*y]=(t+1)*(t+2)/2%64;int ny=(2*x+3*y)%5;x=y;y=ny;}   // Algorithm 2
 for(int t=0,r=1;t<7*24;t++){if(r&1)iota[t/7]|=1ULL<<((1<<t%7)-1);r<<=1;if(r&256)r^=0x171;}} // Algorithms 5 and 6
static void permute(u*A){if(!iota[0])tables();
 for(int ir=12;ir<24;ir++){u C[5]={0},B[25];
  for(int y=0;y<5;y++)for(int x=0;x<5;x++)C[x]^=A[x+5*y];
  for(int y=0;y<5;y++)for(int x=0;x<5;x++)A[x+5*y]=rot(A[x+5*y]^C[(x+4)%5]^rot(C[(x+1)%5],1),rho[x+5*y]); // theta, rho
  for(int y=0;y<5;y++)for(int x=0;x<5;x++)B[x+5*y]=A[(x+3*y)%5+5*x];                                      // pi
  for(int y=0;y<5;y++)for(int x=0;x<5;x++)A[x+5*y]=B[x+5*y]^(~B[(x+1)%5+5*y]&B[(x+2)%5+5*y]);             // chi
  A[0]^=iota[ir];}}
static W H(int tag,const W*c){u s[25]={0};memcpy(s,c,128);s[16]=tag|0x1f00;s[20]^=1ULL<<63;permute(s);W o;memcpy(&o,s,32);return o;}
static u sd=88172645463325252ULL;static u rn(){sd^=sd<<13;sd^=sd>>7;sd^=sd<<17;return sd*0x9e3779b97f4a7c15ULL;}
static int cmp(const void*a,const void*b){const W*x=a,*y=b;for(int i=3;i>=0;i--)if(x->w[i]!=y->w[i])return x->w[i]<y->w[i]?-1:1;return 0;}
static int cu(const void*a,const void*b){u x=*(u*)a,y=*(u*)b;return x<y?-1:x>y;}
W*z,*N[16];u m,mp,cnt[16];int lam;
static u lb(u p){u a=0,b=m+1;while(a<b){u c=(a+b)/2;if((z[c].w[3]>>40)<p)a=c+1;else b=c;}return a;} // first index with prefix >= p
// reply: lam, n leaves; each leaf index (4 B) + words (3 if it follows its neighbour, else 4); then missing siblings level by level
static int serve(u*p,int w,uint8_t*o){static u L[1<<16];int n=0;for(int i=0;i<w;i++){u a=lb(p[i]),c=lb(p[i]+1);a=a?a-1:0;c=c?c-1:0;for(u l=a/3;l<=c/3;l++)if(!n||L[n-1]<l)L[n++]=l;}
 uint8_t*q=o;*q++=lam;memcpy(q,&n,4);q+=4;for(int i=0;i<n;i++){uint32_t x=L[i];memcpy(q,&x,4);q+=4;int k=i&&L[i-1]+1==L[i];memcpy(q,z+3*L[i]+k,128-32*k);q+=128-32*k;}
 for(int l=0;l<lam;l++){int j=0,k=0;while(j<n){u P=L[j]/4;for(int c=0;c<4;c++){if(j<n&&L[j]==4*P+c)j++;else{memcpy(q,N[l]+4*P+c,32);q+=32;}}L[k++]=P;}n=k;}return q-o;}
static int check(u*p,int w,uint8_t*o,int len,W*top){static u L[1<<16];static W h[1<<16],f[1<<16][4];if(len<5)return 0;uint8_t*q=o,*e=o+len;int la=*q++,n;memcpy(&n,q,4);q+=4;if(n<1||n>60000||la>14)return 0;
 for(int i=0;i<n;i++){uint32_t x;if(q+4>e)return 0;memcpy(&x,q,4);q+=4;L[i]=x;if(i&&L[i-1]>=x)return 0;int k=i&&L[i-1]+1==x;if(q+128-32*k>e)return 0;if(k)f[i][0]=f[i-1][3];memcpy(f[i]+k,q,128-32*k);q+=128-32*k;for(int d=0;d<3;d++){int g=cmp(f[i]+d,f[i]+d+1);if(g>0||(!g&&~(f[i][d].w[0]&f[i][d].w[1]&f[i][d].w[2]&f[i][d].w[3])))return 0;}if(!x&&(f[i][0].w[0]|f[i][0].w[1]|f[i][0].w[2]|f[i][0].w[3]))return 0;h[i]=H(1,f[i]);}
 for(int i=0,j=0;i<w;i++){while(j<n&&(f[j][3].w[3]>>40)<p[i])j++;if(j==n)return 0;if(!((f[j][0].w[3]>>40)<p[i]||L[j]==0))return 0;int k=j;W ff={{~0ULL,~0ULL,~0ULL,~0ULL}};while((f[k][3].w[3]>>40)<=p[i]&&cmp(&f[k][3],&ff)){if(k+1==n||L[k+1]!=L[k]+1)return 0;k++;}}
 for(int l=0;l<la;l++){int j=0,k=0;while(j<n){u P=L[j]/4;W c[4];for(int d=0;d<4;d++){if(j<n&&L[j]==4*P+d)c[d]=h[j++];else{if(q+32>e)return 0;memcpy(c+d,q,32);q+=32;}}h[k]=H(2,c);L[k++]=P;}n=k;}
 if(q!=e)return 0;for(int i=0;i<n;i++)if(L[i]>3||cmp(h+i,top+L[i]))return 0;return 1;}
int main(int c,char**v){double rate=c>1?atof(v[1]):0;int fail=0;if(!(rate>0&&rate<=1000)){fprintf(stderr,"usage: ask_check RATE (above 0, up to 1000)\n");return 2;}m=rate*75*4096*4;z=malloc((m+8)*32);if(!z)return 2;memset(z,0,32);for(u i=1;i<=m;i++)for(int k=0;k<4;k++)z[i].w[k]=rn();memset(z+m+1,255,7*32);
 qsort(z+1,m,32,cmp);mp=m/3;while(!(mp<(4ULL<<(2*lam))))lam++;
 for(int l=0;l<=lam;l++){cnt[l]=(mp>>(2*l))+1;N[l]=calloc(cnt[l]+4,32);if(!N[l])return 2;for(u a=0;a<cnt[l];a++)N[l][a]=l?H(2,N[l-1]+4*a):H(1,z+3*a);}
 printf("rate %s words %lu lam %d\n",v[1],m,lam);static uint8_t o[1<<22];u p[512];
 for(int w=1;w<=512;w*=2){double B=0;int ok=0,bad=0,om=0,T=2000;for(int r=0;r<T;r++){for(int i=0;i<w;i++)p[i]=rn()>>40;if(r==0)p[0]=0;if(r==1)p[0]=(1<<24)-1;qsort(p,w,8,cu);int n=serve(p,w,o);ok+=check(p,w,o,n,N[lam]);B+=n;
  int x=rn()%n;uint8_t y=1<<(rn()%8);o[x]^=y;bad+=check(p,w,o,n,N[lam]);
  int j=rn()%w;u k=p[j],q[512];memcpy(q,p,8*w);q[j]=(k+64+rn()%999)&0xffffff;qsort(q,w,8,cu);n=serve(q,w,o);om+=check(p,w,o,n,N[lam]);}
  printf("w %d down %.0f B (+164 record) up %d; honest pass %d, bit flip pass %d, one prefix unserved pass %d of %d\n",w,B/T,3*w,ok,bad,om,T);fail|=ok!=T||bad;}return fail;}
