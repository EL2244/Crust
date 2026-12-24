// test_symbol.cpp: the symbol of Lemma S14.2 on an honest proof. symbol stm wit
// We keep the tape and every challenge but the vector a of round 6, and recompute z. The symbol L(z / m_theta) is linear in z, and two such z
// differ by a multiple of m_theta. So the symbols differ by the coefficient of (z + z') / m_theta at phase 0 and entry I* = 16, which should be <a + a', ke>.
#include "prover.cpp"
static void rdf(const char*f,void*p,size_t n){FILE*a=fopen(f,"rb"); if(!a||fread(p,1,n,a)!=n){printf("read %s\n",f);exit(1);} fclose(a);}
static u64 rs=88172645463325252ULL; static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
constexpr int NP=16384,WORDS=16,AT_KEY=8*16;
static u16 inv16(u16 a){u16 r=1; for(int i=1;i<16;i++)a=b16(a,a),r=b16(r,a); return r;}   // a^(2^16 - 2)

// z for the vector a, as NP coefficients
static void z_for(const u16*a,u16*z){
  memset(AW,0,sizeof AW); ((u8*)AW)[37]=1;
  for(int w=0;w<WORDS;w++){auto&o=CI.O[w]; u8*d=(u8*)AW[o.h+1]+o.i+16*o.s; d[0]=a[w]; d[64]=a[w]>>8;}
  mult0(SW,XH,MC); mults(&LA,Lb,Lc); memset(z,0,2*NP); if(zcomb((u8*)z)){puts("degree of z");exit(1);}}

// the inverse of m_theta(sigma(x)) at the first NP points, from the verifier's multiplier of f_M
static u16 MINV[NP];
static void invert_m(){int x[TQ]; for(int j=0;j<SWD;j++){for(int q=0;q<TQ;q++)x[q]=SWD*q+j; rwhole(&LA,Lb,Lc,SW,XH,x);
  for(int q=0;q<NP/SWD;q++){const u8*r=(const u8*)RQ[q][0]; MINV[x[q]]=inv16(r[37]|r[101]<<8);}}}

// (z + z') / m_theta; returns the number of nonzero coefficients from degree k on, which is 0 if the division is exact
static int quotient(const u16*z,const u16*y,u16*o){static u16 d[NP],v[NP]; static V r[512];
  for(int i=0;i<NP;i++)d[i]=z[i]^y[i];
  ev16(d,0,v); for(int i=0;i<NP;i++)v[i]=b16(v[i],MINV[i]);
  u2p(v,r,NP,256); low6<1>(r,256,0); ft<1>(r,r,8,0); p2u(r,o,NP);
  int high=0; for(int i=KK;i<NP;i++)high+=!!o[i]; return high;}

int main(int ac,char**av){if(ac<3)return fputs("usage: symbol stm wit\n",stderr),2; static u8 h[80]; rdf(av[1],h,80); pay_init(h+48);
  Stm*s=(Stm*)big(sizeof(Stm)); Wit*w=(Wit*)big(sizeof(Wit)); u8*B=(u8*)big(BSZ+64),st[448],ck[32]={7};
  rdf(av[1],s,sizeof*s); rdf(av[2],w,sizeof*w); keys(s,w,ck);
  int p=prove(s,w,ck,st,B,0); printf("prove %x check %x\n",p,check(s,st,B));
  static u16 z0[NP],z[NP],q[NP]; u16 a[WORDS]={},key[WORDS]; const u16*ke=(const u16*)w->ke;
  z_for(AA,z); printf("z recomputed for the proof's own a: equal %d\n",!memcmp(z,B+oZ,2*ZL));
  z_for(a,z0); invert_m(); int high=0,right=0,beside=0;
  for(int i=0;i<WORDS;i++){a[i]=1; z_for(a,z); a[i]=0; high+=quotient(z,z0,q); key[i]=q[AT_KEY]; beside+=q[AT_KEY+1]==ke[i];}
  printf("unit vectors: division exact %d, key recovered %d, the same words at phase 1: %d of %d\n",!high,!memcmp(key,ke,32),beside,WORDS);
  for(int t=0;t<32;t++){u16 y=0; for(int i=0;i<WORDS;i++)a[i]=rn(),y^=b16(a[i],ke[i]); z_for(a,z); high+=quotient(z,z0,q); right+=q[AT_KEY]==y;}
  printf("random vectors: division exact %d, symbol gains <a, ke> on %d of 32\n",!high,right);}
