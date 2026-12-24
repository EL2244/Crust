// zk: at fixed coins, a uniform accepting view (made from x only) is reproduced EXACTLY by the honest prover on a real witness, with randomness solved in the order of the proof; bit counts agree, so randomness->view is a bijection
#include "leaf.c"
#include <sys/random.h>
static void R(void*p,size_t n){for(size_t i=0;i<n;i+=256){size_t k=n-i<256?n-i:256; if(getrandom((u8*)p+i,k,0)!=k)abort();}}
static u8 v[WIRE+64],w[WIRE+64]; static Coins c;
static void solb(int i0,int i1){mkpl(); mk4(c,w); F iz=finv(s.za); for(int i=i0;i<i1;i++)for(int u=0;u<16;u++){int o=D_4+16*(16*(TQ+i)+u); u128 d=fu(fm(iz,fx(ld(v+o),ld(w+o)))); for(int k=0;k<128;k++)cf[TQ+i][WM+k]^=(d>>k&1)<<u;}
 for(int k=0;k<3;k++){F q=finv(k?s.zb:s.za); for(int i=0;i<108;i++){int o=D_4+16*((16+k)*DD+TQ+i); u8*p=(u8*)&cf[TQ+i][WM+128+8*k]; sto(p,fx(ld(p),lm_ap(&IVc,fm(q,fx(ld(v+o),ld(w+o))))));}}}
int main(int ac,char**av){if(ac<2)return fputs("usage: leaf_zk trials [control]\n",stderr),2; st_init(); lf_init(); static u16 cell[WM][KC],col[TQ][WW],M[TQ][2*TQ]; static F x[NX],q[NQ]; int ok=0,n=atoi(av[1]),ab=ac>2?atoi(av[2]):0; salt=big(32*128*NCS);
 for(int it=0;it<n;it++){memset(cell,0,sizeof cell); st_gen(77+it,0,x,cell); R(&c,sizeof c); for(int i=0;i<TQ;i++)c.pos[i]=i*SZ+c.pos[i]%SZ; R(v,WIRE); memcpy(v,x,16*NX); zs(c.z,&s); u8*p=v+D_4+256*(TQ+100); if(ab!=1)sto(p,fx(ld(p),resid(v,&c,&s))); R(col,sizeof col);
  memset(cf,0,sizeof cf); for(int i=0;i<KC;i++)for(int j=i<100?0:K1;j<WM;j++)cf[TQ+i][j]=cell[j][i]; if(ab==2)cf[TQ+7][5]^=1;
  solb(0,100); quot(x,c.tau,w+D_3); memset(q,0,sizeof q); for(int e=0;e<=K1;e++)q[e]=fx(ld(v+D_3+16*e),ld(w+D_3+16*e)); for(int j=0;j<K1;j++){u16 t[8]; sto(t,lm_ap(&IVc,q[j])); for(int k=0;k<8;k++)cf[TQ+100+k][j]=t[k];}
  solb(100,108); mk2(c,w); for(int l=0;l<NL;l++)for(int i=TQ;i<DD;i++){int o=D_2+16*(l*DD+i); sto(&cf[i][WT+8*l],lm_ap(&IVc,fx(ld(v+o),ld(w+o))));}
  for(int a=0;a<TQ;a++){u16 X[32]={1}; for(int k=0;k<5;k++)for(int i=0;i<1<<k;i++)X[(1<<k)+i]=m16(X[i],c.pos[a]>>k); for(int i=0;i<TQ;i++)M[a][i]=X[i],M[a][TQ+i]=i==a;}
  for(int a=0;a<TQ;a++){int b=a; while(!M[b][a])b++; u16 iv=EX[65535-LG[M[b][a]]]; for(int i=0;i<2*TQ;i++){u16 t=M[b][i];M[b][i]=M[a][i];M[a][i]=m16(t,iv);} for(b=0;b<TQ;b++)if(b!=a){u16 f=M[b][a]; for(int i=0;i<2*TQ;i++)M[b][i]^=m16(f,M[a][i]);}}
  mkpl(); for(int a=0;a<TQ;a++){enc(c.pos[a]/128); u16*l=(u16*)(lb+c.pos[a]%128*LS+32); for(int j=0;j<WW;j++){u16 d=l[j]^col[a][j]; for(int i=0;i<TQ;i++)cf[i][j]^=m16(M[i][TQ+a],d);}}
  mkpl(); mk2(c,w); quot(x,c.tau,w+D_3); mk4(c,w); int e=memcmp(v+D_3,w+D_3,L3-8-PX)|memcmp(v+D_4+256*TQ,w+D_4+256*TQ,256*KC); for(int l=0;l<NL;l++)e|=memcmp(v+D_2+16*(l*DD+TQ),w+D_2+16*(l*DD+TQ),16*KC); for(int k=16;k<19;k++)e|=memcmp(v+D_4+16*(k*DD+TQ),w+D_4+16*(k*DD+TQ),16*KC);
  for(int a=0;a<TQ;a++){enc(c.pos[a]/128); e|=memcmp(lb+c.pos[a]%128*LS+32,col[a],2*WW);} for(int i=0;i<KC;i++)for(int j=i<100?0:K1;j<WM;j++)e|=!ab&&cf[TQ+i][j]!=cell[j][i]; ok+=!e;}
 printf("SR%d control %d: simulated view reproduced %d/%d; random bits %ld, free view bits %ld\n",SR,ab,ok,n,16L*TQ*WW+128L*K1+16L*KC*(152+8*NL),16L*TQ*WW+128L*(NL*KC+19*KC+K1+1-1));}
