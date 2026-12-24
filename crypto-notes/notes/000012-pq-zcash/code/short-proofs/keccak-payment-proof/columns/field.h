#define MX 1024
static u64 AL TW[MX][4];static uint16_t LG[65536],EX[131072],oc[MX];static u128 EMB[16];static u8 NU;
static uint16_t m16(uint16_t a,uint16_t b){u8 a0=a,a1=a>>8,b0=b,b1=b>>8,t=gm(a1,b1);return (gm(a0,b0)^gm(t,NU))|(gm(a0,b1)^gm(a1,b0)^t)<<8;}
static uint16_t f16(uint16_t a,uint16_t b){return a&&b?EX[LG[a]+LG[b]]:0;}
static u128 emb(uint16_t a){u128 r=0;for(int i=0;i<16;i++)if(a>>i&1)r^=EMB[i];return r;}
static void fields2(void){fields();u8 be[8]={1};for(int i=1;i<8;i++){int c=2;while((gm(c,c)^c)!=be[i-1])c++;be[i]=c;}NU=be[7];
 u128 nu=0;for(int i=0;i<8;i++){EMB[i]=FW[i];if(NU>>i&1)nu^=FW[i];}
 u128 A[128],Bv[128];for(int i=0;i<128;i++){u128 x=(u128)1<<i;A[i]=km(x,x)^x;Bv[i]=x;}u128 ga=0,tt=nu;for(int c=127,r=0;c>=0;c--){int p=r;while(p<128&&!(A[p]>>c&1))p++;if(p==128)continue;u128 s=A[p];A[p]=A[r];A[r]=s;s=Bv[p];Bv[p]=Bv[r];Bv[r]=s;for(int q=r+1;q<128;q++)if(A[q]>>c&1)A[q]^=A[r],Bv[q]^=Bv[r];if(tt>>c&1)tt^=A[r],ga^=Bv[r];r++;}
 if((km(ga,ga)^ga)!=nu)abort();for(int i=0;i<8;i++)EMB[8+i]=km(EMB[i],ga);
 for(int i=0;i<128;i++){int p=i/8;A[i]=FW[i]=km(EMB[i%8+8*(p/8)],(u128)1<<(p%8));BW[i]=(u128)1<<i;}
 for(int c=0;c<128;c++){int p=c;while(!(A[p]>>c&1))p++;u128 s=A[p];A[p]=A[c];A[c]=s;s=BW[p];BW[p]=BW[c];BW[c]=s;for(int r=0;r<128;r++)if(r!=c&&(A[r]>>c&1))A[r]^=A[c],BW[r]^=BW[c];}
 for(int o=0;o<16;o++)for(int i=0;i<16;i++){u8 c1[8],c2[8];for(int b=0;b<8;b++)c1[b]=FW[8*i+b]>>(8*o),c2[b]=BW[8*i+b]>>(8*o);FM[o][i]=mat(c1);BM[o][i]=mat(c2);}
 for(int g=256;;g++){uint16_t x=1;int e=0;do{EX[e]=x;LG[x]=e;x=m16(x,g);e++;}while(x!=1);if(e==65535)break;}for(int e=65535;e<131072;e++)EX[e]=EX[e-65535];
 uint16_t cb[11];for(int i=0;i<8;i++)cb[i]=be[i];cb[8]=256;for(int i=9;i<11;i++){int c=256;while((f16(c,c)^c)!=cb[i-1])c++;cb[i]=c;}
 for(int m=0;m<MX;m++){uint16_t x=0;for(int i=0;i<11;i++)if(m>>i&1)x^=cb[i];oc[m]=x;u8 c0=x,c1=x>>8;TW[m][0]=MT[c0];TW[m][1]=MT[c0^c1];TW[m][2]=MT[gm(c1,NU)];TW[m][3]=MT[c1];}}
static uint16_t Xj(int j,int m){uint16_t r=1;for(int i=0;j>>i;i++)if(j>>i&1)r=f16(r,oc[m>>i]);return r;}
