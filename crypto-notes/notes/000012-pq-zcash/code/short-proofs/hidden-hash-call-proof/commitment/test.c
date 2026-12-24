// Commitment tests. Arguments: n kd queries NC s rho grind mu paths reps mode (N>0 trials, -N adaptive cheater). ZK=0..3: rank test and controls; SP: caller rows in the last cell; SEED: generator.
#include <sys/mman.h>
#include "fields.h"
#include "sha.h"
#include "encode.h"
static u64 rs=88172645463325252ULL;static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x2545F4914F6CDD1DULL;}static u128 rk(){return (u128)rn()<<64|rn();}
static int nbad;static void pl_hook(void){if(pl_cheat==1)for(int i=0;i<nbad;i++)((u8*)&PE(rn()%pl_n,rn()%(pl_NZ-1)))[rn()%64]^=1+rn()%255;
 if(pl_cheat==2){u16 a=pl_oc[pl_n];for(int x=0;x<pl_n;x++){u8*c=(u8*)&PE(x,0);u16 v=c[0]|c[8]<<8;v=f16(v,EX[65535-LG[a^pl_oc[x]]]);c[0]=v;c[8]=v>>8;}}}
static u128 AL col[5000*20],om[400],bw[5000],y[5200],dv,dh;static int jh;
static u128 lamv(u128 ze,u16*v){int c=(pl_K2+1)/pl_mu;u128 s=0;for(int i=0;i<c;i++){u16 a=0,w=1;u128 p=1;for(int j=0;j<pl_mu;j++)a^=v[i*pl_mu+j];for(int j=0;j<c;j++)if(j!=i)w=f16(w,pl_oc[i]^pl_oc[j]),p=pl_mul(p,ze^emb(pl_oc[j]));s^=pl_kv(f16(a,EX[65535-LG[w]]),p);}return s;}
static void pl_hook2(u128 ze,u128*h,u128*r){int K=pl_K2;if(h){static u128 b[999];memset(b,0,16*pl_tl);memcpy(b+pl_tl,bw,16*pl_kd);u128 e=dv;for(int i=0;i<pl_lm;i++){e=pl_mul(e,r[i]);for(int j=0;j<pl_k>>i+1;j++)b[j]=pl_mul(r[i],b[2*j])^b[2*j+1];}jh=pl_H-1;h[jh]^=dh=pl_mul(e,pl_inv(b[jh]));return;}
 u128 x=dh,s=ze;for(int i=0;jh>>i;i++){if(jh>>i&1)x=pl_mul(x,s);s^=pl_mul(s,s);}static u16 V[8][999];u16 M[8][9];for(int p=0;p<=K;p++){u16 z=1;for(int j=0;j<K-8;j++)z=f16(z,pl_oc[p]^pl_oc[(j*j*2+j*37)%pl_n]);for(int a=0;a<8;a++)V[a][p]=z,z=f16(z,pl_oc[p]);}
 for(int a=0;a<9;a++){u128 l=app(BW,a<8?lamv(ze,V[a]):x);for(int e=0;e<8;e++)M[e][a]=pl_sy(l,e);}for(int c=0;c<8;c++){int q=c;while(q<8&&!M[q][c])q++;if(q==8)return;u16 iv=EX[65535-LG[M[q][c]]];for(int j=0;j<9;j++){u16 t=M[q][j];M[q][j]=M[c][j];M[c][j]=f16(t,iv);}for(int i=0;i<8;i++)if(i!=c){u16 l=M[i][c];for(int j=0;j<9;j++)M[i][j]^=f16(l,M[c][j]);}}
 for(int a=0;a<8;a++)for(int p=0;p<K;p++)pl_g2[p]^=f16(M[a][8],V[a][p]);}
static u8 pf[1<<18];static long len;static u128 val;
static void pr(void){uint32_t st[8]={7};for(int i=0;i<8;i++)pl_seed[i]=rn();u8*p=pf;pl_commit(col,st,&p);pl_fold(om,y);val=pl_ip(y+pl_tl,bw,pl_kd)^dv;pl_open(om,y,bw,val,st,&p);len=p-pf;}
static int vf(u128 v){uint32_t st[8]={7};u8*p=pf;pl_vcommit(&p,st);return pl_vopen(om,bw,v,st,&p);}
static int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
int main(int c,char**v){int a[12];for(int i=1;i<c;i++)a[i]=atoi(v[i]);if(getenv("SEED"))rs^=atoi(getenv("SEED"))*0x9E3779B97F4A7C15ULL;if(getenv("SP"))pl_sp=atoi(getenv("SP"));pl_setup(a[1],a[2],a[3],a[4],a[5],a[6],a[7],a[8]);if(a[9])pl_T=a[9];int reps=a[10],nt=a[11];
 for(int i=0;i<pl_kd*pl_NC;i++)col[i]=rk();for(int i=0;i<400;i++)om[i]=pl_sp&&i/8==pl_NC-1&&(i%8<pl_s||i%8>=PSS)?0:rk();for(int i=0;i<pl_kd;i++)bw[i]=rk();if(getenv("ZK")){u128 b=rk();for(int e=0;e<8;e++)om[8*pl_NC-16+e]=pl_mul(b,(u128)1<<e);}static u64 tt[12][999];long sn=0;
 for(int k=0;k<reps;k++){memset(pl_tm,0,96);pr();tt[11][k]=0;for(int i=0;i<11;i++)tt[11][k]+=tt[i][k]=pl_tm[i];sn+=pl_nodes;}
 u128 d=0;for(int j=0;j<pl_kd;j++)for(int e=0;e<PNR;e++)d^=pl_mul(bw[j],pl_kv(pl_sy(col[j*pl_NC+e/8],e%8),om[e]));u64 t0=__rdtsc();int r=vf(val);t0=__rdtsc()-t0;
 printf("n%d kd%d k%d t%d NC%d s%d rho%d g%d mu%d T%d: fold ok %d verify %d bytes %ld nodes %.1f\n",pl_n,pl_kd,pl_k,pl_t,pl_NC,pl_s,pl_rho,pl_g,pl_mu,a[9],d==val,r,len,(double)sn/reps);fprintf(stderr,"verify %.1fM; kilocycles min/med:",t0/1e6);const char*nm[]={"load","enc+leaf","tree","z","pin","fold","bind","sc+zeta","g2","grind","out","ALL"};for(int i=0;i<12;i++){qsort(tt[i],reps,8,cmp);fprintf(stderr," %s %.0f/%.0f",nm[i],tt[i][0]/1e3,tt[i][reps/2]/1e3);}fputs("\n",stderr);
 if(getenv("ZK")){int drop=atoi(getenv("ZK"));static u16 V[1500][1500],base[1500];int R=0,nv=0,k=pl_k,W=pl_NZ,NC=pl_NC,ex=0;while(pl_mk[ex]==1)ex++;static Z T[544],S[4200];
  // variables: symbol (j,e); coins = tails of all rows, mask cell rows, pin rows; data last
  for(int ph=0;ph<2;ph++){int r0=R,cnt=0;for(int j=0;j<pl_K1;j++)for(int e=0;e<8*NC;e++){int pin=e>=8*NC-8&&e%8<pl_s,ms=e/8==NC-2;if(e>=8*NC-8&&e%8>=PSS||!pin&&j>=k)continue;int coin=pin||ms||j<pl_tl;if(drop==1&&!pin&&!ms&&j>=pl_t-1)coin=0;if(drop==2&&pin&&j>=k)continue;if(drop==3&&ms&&j==k-1)continue;if(coin==ph)continue;
    memset(pl_C,0,64L*W*PSC);((u8*)&PC(j,e/32))[e/8%4*16+e%8]=1;for(int q=0;q<W;q++)for(int a=0;a<pl_n;a+=256){pl_top(&PC(0,q),S,T,a,pl_K1);for(int b=a;b<a+256;b+=16)pl_p(T+(b&511)/16*17,1,1,0,0,&PE(b,q),1,b);}pl_fold(om,y);u16*v=V[R];nv=0;
    for(int i=0;i<=pl_t;i++)for(int f=0;f<8*NC-8+PSS;f++)v[nv++]=pl_sy(((u128*)&PE(i<pl_t?pl_q[i]:ex,f/32))[f/8%4],f%8);
    for(int x=0;x<pl_K1;x++)for(int a=0;a<pl_s;a++){u16 z=0;for(int l=0;l<pl_rho;l++)z^=f16(pl_X(l,x),pl_sy(((u128*)(pl_Zc+(a*W+e/32)*pl_rb+l))[e/8%4],e%8));v[nv++]=f16(z,pl_sy(((u128*)&PE(x,e/32))[e/8%4],e%8));}
    for(int x=0;x<k;x++){u128 c=app(BW,y[x]);for(int a=0;a<8;a++)v[nv++]=pl_sy(c,a);}
    for(int i=0;i<R;i++)if(v[base[i]]){int l=LG[v[base[i]]];for(int x=0;x<nv;x++)if(V[i][x])v[x]^=EX[LG[V[i][x]]+l];}int p=0;while(p<nv&&!v[p])p++;cnt++;if(p<nv){u16 iv=EX[65535-LG[v[p]]];for(int x=0;x<nv;x++)v[x]=f16(v[x],iv);base[R++]=p;}}
   printf(ph?"data %d symbols add rank %d (0 = no leak)\n":"drop %d: coins %d rank %d, view %d (t+1 columns, g, all of y) minus checks %d = %d; ",ph?cnt:drop,ph?R-r0:cnt,R,nv,(pl_t+1)*(8+pl_s),nv-(pl_t+1)*(8+pl_s));}return 0;}
 if(nt<0){int w=0;pl_cheat=3;for(int i=0;i<-nt;i++){dv=rk();pr();w+=!vf(val);}double p=1,b=1;for(int i=0;i<pl_t;i++)p*=(pl_K2-8.-i)/(pl_n-i),b*=(pl_K2+pl_rho-2.-i)/(pl_n-i);printf("adaptive false claim wins %d/%d, law for the planted zeros %.1f, bound %.1f\n",w,-nt,-nt*p,-nt*b);return 0;}
 if(nt){int h=0,f=0,g=0,o=0,q=0;for(int i=0;i<nt;i++){pr();h+=!vf(val);g+=!vf(val^rk());for(int j=0;j<10;j++){long x=rn()%len;int b=1<<rn()%8;pf[x]^=b;f+=!vf(val);pf[x]^=b;}pl_cheat=1;nbad=pl_n/2;pr();o+=!vf(val);pl_cheat=2;pr();q+=!vf(val);pl_cheat=0;}printf("honest %d/%d false val %d flips %d/%d off-code %d rational %d\n",h,nt,g,f,10*nt,o,q);}}
