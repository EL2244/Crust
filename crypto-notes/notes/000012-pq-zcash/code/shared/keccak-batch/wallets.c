// wallets n seed file [cheat [index|-1 [procs]]]: 1..9 leaf cheat (1,2,8 on a false witness), 100+k statement cheat k (Q truncated), 200+k the same with b altered (also 1000+k, 2000+k; 3000+k y altered on D-1 points); applied to proof 'index' (-1 all). SKIP=mask removes checks
#include "params.h"
#include <unistd.h>
#include <fcntl.h>
#include <sys/wait.h>
#include <sys/random.h>
extern double lf_tm[10]; extern int lf_why,lf_skip; static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return x<y?-1:x>y;}
int main(int c,char**v){int n=atoi(v[1]),ch=c>4?atoi(v[4]):0,ix=c>5?atoi(v[5]):-1,np=c>6?atoi(v[6]):1; u64 sd=atoll(v[2]); st_init(); lf_init(); if(getenv("SKIP"))lf_skip=atoi(getenv("SKIP"));
 int fd=open(v[3],O_RDWR|O_CREAT|O_TRUNC,0644); double*r=mmap(0,8*(12L*n+64),3,MAP_SHARED|MAP_ANONYMOUS,-1,0);
 for(int p=0;p<np;p++)if(!fork()){static u16 cell[WM][KC]; static F x[NX]; static u8 w[WIRE+64],co[32]; for(int i=p;i<n;i+=np){int k=ix<0||ix==i?ch:0; if(getrandom(co,32,0)!=32)abort(); memset(cell,0,sizeof cell); memset(lf_tm,0,80); double t=now();
   st_gen(sd*1000003+i,k>=1000?k%1000:k>=100?k%100:0,x,cell); if(k==1||k==2||k==8)cell[1+co[0]%(SR-1)+SR*(co[1]%NC)][co[2]%100]^=1<<co[3]%16; int sat=st_sat(x,cell); t=now(); lf_prove(x,cell,co,w,k>=3000?8:k>=2000?2:k>=1000?0:k>=200?2:k>=100?0:k); r[i]=now()-t; memcpy(r+2*n+10*i,lf_tm,80);
   t=now(); r[n+i]=lf_check(w)?0:lf_why; r[2*n+10*i+9]=now()-t; r[2*n+10*i+8]=!sat&&r[n+i]==0; r[2*n+10*i+7]=!sat; if(pwrite(fd,w,WIRE,(off_t)i*WIRE)!=WIRE)abort();} _exit(0);}
 while(wait(0)>0); int h[11]={0}; double s[10]={0},m=0; for(int i=0;i<n;i++){h[(int)r[n+i]+1]++; m+=r[i]; for(int k=0;k<10;k++)s[k]+=r[2*n+10*i+k]/n;} qsort(r,n,8,cmp);
 printf("MR%d SR%d HR%d NC%d t%d cheat %d n %d WIRE %d calls %d accepted %d rej[1..9]",MR,SR,HR,NC,TQ,ch,n,WIRE,NCALL,h[1]); for(int k=2;k<11;k++)printf(" %d",h[k]);
 printf(" false %.0f false-accepted %.0f",s[7]*n,s[8]*n); printf(" | wallet ms min %.1f med %.1f mean %.1f p99 %.1f: coins %.2f commit %.2f U %.2f Q %.2f fold %.2f grind %.2f open %.2f | check %.2f\n",r[0],r[n/2],m/n,r[n*99/100],s[0],s[1],s[2],s[3],s[4],s[5],s[6],s[9]);}
