// The reader Rd of Section A.1. Built in place of keel.c.
#include "keel.c"
#include "decode.h"
#include "reader.h"
static Tq*lq[9]; static long ln_[9],cap[9]; long rd_stat[9][4]; static F XP[4];
void rd_reset(){for(int i=1;i<=ks.l;i++)ln_[i]=0;}
void rd_log(int i,u32 y,const u64*s){if(ln_[i]==cap[i])lq[i]=realloc(lq[i],sizeof(Tq)*(cap[i]=2*cap[i]+4096)); Tq*q=lq[i]+ln_[i]++; q->y=y; memset(q->s,0,136); memcpy(q->s,s,i>1?128:136);}
static void put(u64*s,int r,u32 c){u8*p=(u8*)s; if(r>31)((u32*)s)[r]=c; else for(int k=0;k<4;k++)p[r/8*32+8*k+r%8]=c>>8*k;}
// a symbol that u_i sends to zero, from J+1 entries starting at r0 (for tests)
void rd_kernel(int i,int r0,u64*s){int J=ks.J,c[9]; F a[8][9],x[9]; for(int k=0,r=r0;k<=J;r++)if(i==1||r%8<J)c[k++]=r; for(int j=0;j<J;j++)for(int k=0;k<=J;k++)a[j][k]=UK[i][j][c[k]];
 for(int j=0;j<J;j++){F v=finv(a[j][j]); for(int k=0;k<=J;k++)a[j][k]=fm(a[j][k],v); for(int m=0;m<J;m++)if(m!=j){v=a[m][j]; for(int k=0;k<=J;k++)a[m][k]=fx(a[m][k],fm(v,a[j][k]));}} memset(s,0,136); for(int j=0;j<=J;j++)put(s,c[j],j<J?fu(lm_ap(&co,a[j][J])):1);}
void rd_symbol(int i,long y,u64*s){sym(i,y,s);}
// T: the outer table. rate[17*(4I+a)..]: the rate lanes of all calls, by column of B_1
int rd_read(const V*T,const int*emax,u64*rate){int l=ks.l,J=ks.J; long kw=kl_k[l]/4; for(int m=0;m<4;m++)XP[m]=uf(1<<m); F*C[2],*w[9]; u64*h=malloc(16*J*kw+200),st[25]={0};
 for(long i=0,c=ob_first(kl_word);i<2*J*kw;i+=17,c++){for(int k=0;k<17;k++)h[i+k]=st[k]^((u64*)(T+c/8*25+k))[c&7]; for(int k=0;k<25;k++)st[k]=((u64*)(T+c/8*25+k))[c&7]; kp(st,HR);}
 // C[j/4][I] holds rows j of B_(i+1), four to an element
 for(int a=0;a<2;a++)C[a]=calloc(kl_k[l],16); for(int j=0;j<J;j++)for(long I=0;I<kl_k[l];I++){F x=lm_ap(&co,((F*)h)[j*kw+I/4]); C[j/4][I]=fx(C[j/4][I],fm(XP[j%4],e32(((u32*)&x)[I%4])));} free(h);
 for(int i=l;i;i--){long N=kl_N[i],k=kl_k[i]; int K=1,R=i>1?8:9; while(1L<<K<N)K++; u8*ok=calloc(N,1); long*at=malloc(8*N); for(int a=0;a<2;a++){C[a]=realloc(C[a],16L<<K); memset(C[a]+k,0,16*((1L<<K)-k)); rs_fft(C[a],K,0);} for(int r=0;r<R;r++)w[r]=malloc(16*N);
  memset(rd_stat[i],0,32); for(long q=0;q<ln_[i];q++){Tq*t=lq[i]+q; if(t->y>=N)continue; F e[36]={0},f[2]={F0,F0}; for(int r=0;r<(i>1?32:34);r++)e[r]=ent(t->s,r); for(int j=0;j<J;j++){F u[36]={0}; memcpy(u,UK[i][j],544); f[j/4]=fx(f[j/4],fm(XP[j%4],fdot(u,e,36)));}
   int sv=fe(f[0],C[0][t->y])&&fe(f[1],C[1][t->y]); for(int k=0;k<16&&i>1;k++)sv&=J>7||!(t->s[k]>>8*J); if(!sv){rd_stat[i][0]++;continue;} if(ok[t->y]){if(memcmp(lq[i][at[t->y]].s,t->s,136))ok[t->y]=2; continue;} ok[t->y]=1; at[t->y]=q;
   for(int r=0;r<R;r++)w[r][t->y]=fx(fx(e[4*r],fm(XP[1],e[4*r+1])),fx(fm(XP[2],e[4*r+2]),fm(XP[3],e[4*r+3])));}
  for(long y=0;y<N;y++){rd_stat[i][1]+=ok[y]==1; rd_stat[i][2]+=ok[y]==2; ok[y]&=1;} long ne=rd_stat[i][3]=rs_decode(N,k,ok,R,w,emax[i]); free(ok);free(at);free(C[0]);free(C[1]); if(ne<0){for(int r=0;r<R;r++)free(w[r]); return 0;}
  if(i>1){for(int a=0;a<2;a++){C[a]=malloc(64*k); for(int q=0;q<4;q++)for(long I=0;I<k;I++)C[a][i>2?(I&7)|q<<3|I>>3<<5:4*I+q]=w[2*q+a][I];}}
  else for(long I=0;I<k;I++)for(int r=0;r<34;r++){F x=lm_ap(&co,w[r/4][I]); put(rate+17*I,r,((u32*)&x)[r%4]);}
  for(int r=0;r<R;r++)free(w[r]);} return 1;}
long rd_column(long slot,int call){return (((long)(call>>6)<<(LN-3)|slot>>3)*16+(call>>2&15))*32+(slot&7)*4+(call&3);}
