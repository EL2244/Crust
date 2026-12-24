#include "params.h"
extern int st_off,st_id[]; extern __thread u128 st_raw[NX];
// direct checker of the relation: reads only raw x and the 160-byte messages (and that the states are standard one-block calls); searches the mode bits
#define LV ((NC-13)/2)
#define SL (5+LV)
static u8 m[NC][160],o[NC][64]; static u8*X(int i){return (u8*)(st_raw+i);}
static void hash(int c,int tag){u8 s[200]={0}; memcpy(s,m[c],160); s[160]=tag;s[161]=0x1f;s[167]^=0x80; kp((u64*)s,SR); memcpy(o[c],s,64);}
#define E(a,b) (!memcmp(a,b,32))
static u128 W(int c,int q){u128 a; memcpy(&a,m[c]+16*q,16); return a;}
static int fmt(int c,int used,u128 tag){for(int q=used;q<10;q++)if(W(c,q)!=(q==8?tag:0))return 0; return 1;}
static int slot(int l,int real){int c=SL*l,pk=c,cm=c+1,lf=c+2,ij=c+3,ip=c+4; if(!fmt(pk,4,5)||!fmt(cm,7,2)||!fmt(lf,8,3)||!fmt(ij,8,real?st_raw[22]:4)||!fmt(ip,8,st_raw[23]))return 0;
 if(!E(m[cm],o[pk])||!E(m[ij],o[cm])||!E(m[ij]+64,m[pk])||!E(m[ij]+96,m[cm]+64)||memcmp(m[ij],m[ip],128))return 0; if(!real&&!E(m[ij]+32,X(l?4:0)))return 0;
 for(int i=0;i<LV;i++){int f=0; for(int q=0;q<5;q++)f|=E(m[c+5+i]+32*q,o[i?c+4+i:lf]); if(!f)return 0;}
 for(int b=0;b<8;b++){int sd=b&1,src=b>>1&1,cur=b>>2; u8*y=m[lf]+32*sd,*mt=y+64; u64 lo=*(u64*)mt;
  if(src?!E(y,o[cur?ij:ip]+32)||lo:!E(y,o[cm])||!E(mt,m[ij]+32)||(lo&&(lo!=((u64)W(cm,6)^1ULL<<63)||!E(m[cm]+32,X(14)))))continue;
  if(real&&!E(o[c+SL-1],X(cur?20:18)))continue; if(real&&!cur&&(memcmp(o[ip]+20,X(8+l)+4,12)||*(u32*)X(8+l)))continue; return 1;} return 0;}
static int rel(u16(*ce)[KC]){int O0=2*SL,O1=O0+1,RK=O0+2; for(int c=0;c<NC;c++){int r=c%SL,tg=c<O0&&r==2?3:c<O0&&r>4?1:2; u8 s[40]={tg,0x1f,0,0,0,0,0,0x80}; memcpy(m[c],ce[c*SR],160); if(memcmp(s,ce[c*SR]+80,40))return 0; hash(c,tg);}
 if(!fmt(RK,4,6)||!fmt(O0,7,2))return 0; int nc[4]={1,SL+1,O0,O1};
 for(int b=0;b<256;b++){int t=b&1,ck=b>>1&1,act[4]={b>>2&1,b>>3&1,1,!ck},ok=1; if(ck&&(t||act[1]))continue; if(!fmt(O1,7,ck?4:2)||!slot(0,act[0])||!slot(1,act[1]|ck))continue;
  u64 N[4]={0},M[4]={0}; u8*as=0; for(int i=0;i<4;i++)if(act[i]){u128 v=W(nc[i],6); u8*a=m[nc[i]]+32; ok&=v>>51==0; if(i<2)ok&=E(m[SL*i]+32,m[RK]+32); if(b>>(4+i)&1)N[i]=v,ok&=E(a,X(14)); else{M[i]=v; if(as)ok&=E(a,as); as=a;}}
  ok&=M[0]+M[1]==M[2]+M[3]; if(t)ok&=E(o[RK],X(16))&&N[0]+N[1]>=N[2]+N[3]; else{ok&=E(o[RK],X(2))&&E(o[3],X(4))&&E(o[O0],X(10))&&N[0]+N[1]==N[2]+N[3]+st_raw[24]&&st_raw[25]<=N[0]&&(!st_raw[26]||act[0]);
   if(ck)ok&=E(o[O1],X(6))&&E(o[SL+3]+32,X(12))&&E(m[O1]+32,X(4)); else ok&=E(o[SL+3],X(6))&&E(o[O1],X(12));} if(ok)return 1;} return 0;}
int main(){f_init();st_init(); static u16 ce[WW][KC]; F x[NX]; int q=0,tm=0,g=0,mc=0,ns=0; for(int r=0;r<st_nrow;r++){Row*p=st_row+r; q+=p->a.n>0; tm+=p->a.n+p->b.n+p->c.n; g+=!r||p->coin!=p[-1].coin||p->steps!=p[-1].steps; if(p->coin>mc)mc=p->coin;} while(ns<128&&st_pi[0][ns]>=0)ns++;
 printf("SR %d NC %d rows %d quadratic %d groups %d terms %d max coin %d steps %d\n",SR,NC,st_nrow,q,g,tm,mc,ns); int a=0,b=0; for(int i=0;i<1000;i++){for(int j=0;j<K1;j++)for(int k=100;k<108;k++)ce[j][k]=rand(); st_gen(i,0,x,ce); a+=st_sat(x,ce); b+=rel(ce);} printf("honest sat %d rel %d /1000\n",a,b);
 for(int k=0;k<=50;k++)for(int l=0;l<2;l++){int s=0,r=0,o=0; for(int i=0;i<20;i++){st_gen(5000+i,1+k+64*l,x,ce); s+=st_sat(x,ce); r+=rel(ce); st_off=k; o+=st_sat(x,ce); st_off=-1;} printf("%d.%d:%d/%d/%d ",k,l,s,r,o);} puts("(cheat.slot: sat/rel/sat without its rows, of 20)");
 int bad=0,fr=0; for(int i=0;i<4000;i++){st_gen(9000+i,0,x,ce); int w=rand()%27; u128 f=(u128)1<<rand()%(w>23?50:128); F st_enc(u128); st_raw[w]^=f; x[w]=st_enc(st_raw[w]); int s=st_sat(x,ce); fr+=s; bad+=s&&!rel(ce);} printf("x flips: sat %d, sat but not rel %d /4000\n",fr,bad);}
