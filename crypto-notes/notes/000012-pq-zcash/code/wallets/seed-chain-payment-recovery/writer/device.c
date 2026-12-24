// The device: Show and Check on bytes. Test code.
#include "blake3.h"
typedef uint8_t u8; typedef uint64_t u64; typedef u8 W[32];
void km_key(void*,u8*,const u8*,const u8*); void km_enc(u8*,u8*,const u8*,const u8*);
#ifndef CMAX
#define CMAX 64
#endif
enum{EK=1568,STR=2385,BOX=71,PART=1671,MEMO=1+CMAX/8+1+CMAX*(24+BOX+PART)+64};
enum{oX,oPL,oEXP,oVER,oDUM,oPK,oV0,oKEY,oI,oMEMO,oSEC,oMINT,oPAR,oCM,oNF,oONE,oMINED,oCLIMB,oLX,oLIFE,oRHO,oNET,oTWO,oCLS,oOWNC,oFIRST,oHEAD,oLEN};
static W chain; static u64 v0=40000,lgL=19,beta=24; u64 cnt[4]; // calls, compressions, with domain and pad prefixes cached, KEM calls
static const W Z;
static void N(u8*o,u64 a,u64 b,u64 c,u64 d){u64 x[4]={a,b,c,d};memcpy(o,x,32);}
static u64 R(const u8*p,int n){u64 x=0;memcpy(&x,p,n);return x;}
static u8 hb[64+32+1600+32];
static void fin(u8*o,int t,int n,int pre){uint32_t y[8];N(hb,0x00687361682d7170ULL,0,t,1);memcpy(hb+32,chain,32);n+=64;tree(hb,n,0,1,y);memcpy(o,y,32);
 int b=(n+63)/64+(n-1)/1024;cnt[0]++;cnt[1]+=b;cnt[2]+=b-pre;}
void Hn(u8*o,int t,const u8*x,int n){memcpy(hb+64,x,n);fin(o,t,n,1);}
static void H(u8*o,int t,int k,const u8*a,const u8*b,const u8*c,const u8*d,const u8*e){const u8*x[5]={a,b,c,d,e};for(int i=0;i<k;i++)memcpy(hb+64+32*i,x[i],32);fin(o,t,32*k,1);}
#define H2(o,t,a,b) H(o,t,2,a,b,0,0,0)
static void par(int u){N(hb+64,11|32<<8|lgL<<16|2<<24,u,v0,0);}
static void F(u8*o,int u,int k,const u8*a,const u8*b,const u8*c,const u8*d){const u8*x[4]={a,b,c,d};par(u);for(int i=0;i<k;i++)memcpy(hb+96+32*i,x[i],32);fin(o,251,32+32*k,1);}
static void Fb(u8*o,int u,const u8*x,int n){int m=(n+31)&~31;par(u);memset(hb+96+n,0,m-n);memcpy(hb+96,x,n);fin(o,251,32+m,1);}
static void pad(u8*p,int n,int u,const u8*k,const u8*a){W w,y;for(int i=0;32*i<n;i++){N(w,i,0,0,0);F(y,u,3,k,a,w,0);if(i)cnt[2]--;for(int j=0;j<32&&32*i+j<n;j++)p[32*i+j]^=y[j];}}
void setup(const u8*p,u64 v,u64 l,u64 b){memcpy(chain,p,32);v0=v;lgL=l;beta=b;}
static void key(u8*o,const u8*vr,int a,const u8*j){W w;N(w,a,0,0,0);H(o,31,3,vr,w,j,0,0);}
static void own(u8*ak,u8*nk,u8*pk,const u8*avk,const u8*vr,const u8*j){W b;key(b,vr,1,j);key(nk,vr,2,j);H2(ak,1,avk,b);if(pk){H(b,2,1,nk,0,0,0,0);H2(pk,3,ak,b);}}
static void cmv(u8*o,const u8*rcm,const u8*pk,const u8*ps,u64 v){W k,w;H2(k,4,rcm,pk);N(w,v,0,0,0);H(o,5,3,k,ps,w,0,0);}
static void note(u8*cm,u8*k,const u8*ch,const u8*pk,const u8*fp,const u8*ps,u64 v,const u8*ht){W w,s;F(k,15,2,ch,ps,0,0);N(w,v,0,0,0);F(s,17,4,k,fp,w,ht);H2(s,36,s,ps);cmv(cm,s,pk,ps,v);}
static void hrof(u8*hr,const u8*s){W a,b,m={0};Fb(a,11,s+817,EK);Fb(b,12,s+81,736);memcpy(m,s+65,16);F(hr,13,4,a,s+33,b,m);}
static void tag(u8*o,int u,const u8*k,u64 d0,u64 d1,u64 x,const u8*A){W w,y;u64 a=R(A,8);N(w,d0,d1|x<<16,beta<64?a&((1ULL<<beta)-1):a,0);F(y,u,2,k,w,0,0);memcpy(o,y,5);N(w,d0,d1,a,0);F(y,u+1,2,k,w,0,0);memcpy(o+5,y,3);}
static u8 kk[24640];
int show(u8*s,u8*fp,const u8*avk,const u8*vr,u64 j){if(j>>56)return 1;W J,ik,d,z,u,y,ak,nk;N(J,j,0,0,1);F(ik,1,1,vr,0,0,0);s[0]=11;own(ak,nk,s+1,avk,vr,J);
 F(d,4,2,ik,J,0,0);F(z,5,2,ik,J,0,0);F(s+33,6,2,ik,J,0,0);F(y,10,3,ik,J,s+1,0);memcpy(s+65,y,16);km_key(kk,s+817,d,z);cnt[3]++;
 for(int i=0;i<32;i++){u8*p=s+81+23*i;N(y,i,0,0,0);F(u,7,2,s+33,y,0,0);memset(u+8,0,24);F(y,8,2,ik,u,0,0);memcpy(p,y,16);F(y,9,2,ik,u,0,0);for(int b=0;b<7;b++)p[16+b]=y[b]^J[b];if(i)cnt[2]-=3;}
 hrof(y,s);F(fp,14,2,s+1,y,0,0);return 0;}
static void root(u8*o,int t,int d,W*l,int n){if(n<=0){memset(o,0,32);return;}if(!d){memcpy(o,l[0],32);return;}W a,b;int h=1<<(d-1);root(a,t,d-1,l,n<h?n:h);root(b,t,d-1,l+h,n-h);H2(o,t,a,b);}
static int lg(int n){int d=0;while(1<<d<n)d++;return d;}
static const u8*p,*e;static u64 off;static int bad;
static const u8*T(int n){static const u8 nil[STR];if(e-p<n){bad=1;p=e;return nil;}p+=n;return p-n;}
#define NO(k,c) if((c)&&!(off>>(k)&1))return k+1
static u64 V(const u8*a){u64 v=R(a,8);if(v>2100000000000000ULL)bad=1,v=0;return v;} // values fit MAX, so sums fit and 7 bytes hold them
static u64 climb(u8*x,int t,int d){u64 ix=R(T(8),8),nz=R(T(8),8);for(int i=0;i<d;i++){const u8*s=nz>>i&1?T(32):Z;if(ix>>i&1)H2(x,t,s,x);else H2(x,t,x,s);}return ix&((1ULL<<d)-1);}
static int parent(int ledger,const u8*X,const u8*avk,const u8*vr,const u8*ch,const u8*pk,const u8*fp,u64 ex){W cm,k,nf,ak,nk,a,b,w;int g=ledger==1?128:256;
 const u8*ps=T(32);u64 v=R(T(8),8);note(cm,k,ch,pk,fp,ps,v,T(32));
 const u8*J=T(32),*rc=T(32);ps=T(32);u64 ep=R(T(4),4),fee=R(T(8),8);own(ak,nk,0,avk,vr,J);H(k,6,4,nk,ak,rc,ps,0);N(w,ep,0,0,0);H(nf,7,3,k,Z,w,0,0);
 int i=*T(1),j=*T(1),two=*T(1);NO(oFIRST,ledger==2&&(i|j)&1);if(32*i>=g||32*j>=g)return oLEN+1;
 const u8*q=T(g);NO(oCM,memcmp(q+32*i,cm,32));Hn(a,59,q,g);int d=*T(1);if(d>10)return oLEN+1;climb(a,60,d);
 if(two){q=T(g);Hn(b,59,q,g);d=*T(1);if(d>10)return oLEN+1;climb(b,60,d);NO(oONE,memcmp(a,b,32));}
 NO(oNF,memcmp(q+32*j,nf,32));
 u8 x[288];N(x,ep,fee,0,0);memcpy(x+32,T(32),32);memcpy(x+64,T(32),32);NO(oMINED,memcmp(x+64,Z,32));memcpy(x+96,T(32),32);memcpy(x+128,a,32);if(ledger==1)memcpy(x+160,T(32),32);
 Hn(a,63,x,ledger==1?192:160);d=*T(1);if(d>(ledger==1?13:17))return oLEN+1;u64 wi=climb(a,61,d),h;
 if(ledger==1)h=climb(a,18,46)>>14;else{const u8*c=T(32);u64 nw=R(c,8),nm=R(c+8,8),t=1ULL<<d;NO(oHEAD,wi>=nw||nw>t||nm>t-nw||2*(nw+nm)<=t);H2(a,58,c,a); // a wtxid's place, at the depth that the counts fix
  int r=*T(1)&7;memcpy(x,T(32),32);for(int m=0;m<8;m++)memcpy(x+32+32*m,m==r?a:T(32),32);Hn(a,45,x,288);h=climb(a,18,57)>>25;if(!(off>>oLX&1))h=h-7+r;}
 NO(oCLIMB,memcmp(a,X,32));NO(oLIFE,ex>h+(1ULL<<lgL));return 0;}
static W A[CMAX],CH[CMAX],CM[CMAX],K[CMAX],ch8[MEMO/256+1];static u8 ty[CMAX],EI[CMAX][16];
// out: txid 32 | msg 32 | words 2 | kept 8, cap 8, expiry 4, lines 1, (fp 32, v 8, text 64).., payouts 1, (v 8, dest 32).. ; memo apart
int check(u8*out,u8*m,const u8*rq,int n,const u8*avk,const u8*vr,int ledger,u64 of){p=rq;e=rq+n;off=of;bad=0;W ovk,chg,X,an,rho,w,y,kf,al[5],ak[4],nk,pk,fp,hr;
 F(ovk,2,1,vr,0,0,0);F(chg,3,1,vr,0,0,0);
 int ver=*T(1),c=R(T(2),2);int64_t vb=R(T(8),8);u64 br=R(T(4),4),ex=R(T(4),4),x=*T(1);if(c<1||c>CMAX)return oLEN+1;NO(oVER,ver!=11||br!=1);NO(oEXP,!ex);
 if(ledger==2){NO(oCLS,x<1||x>3);N(w,R(T(8),8),0,0,0);memcpy(X,T(32),32);const u8*a=T(32);H(an,17,4,w,X,a,T(32),0);}
 else{const u8*t=T(32),*g=T(32);memcpy(X,T(32),32);H2(w,44,t,X);H2(rho,34,w,g);}
 NO(oX,!memcmp(X,Z,32));
 const u8*id=Z;W ln={0};u8*o=out+66+21;int sl=R(T(2),2),nl=0,np=0;u8 pay[1+4*40];int64_t net=0,lv=0;
 if(sl){const u8*s=p;int k=*T(1);NO(oSEC,k>1);for(int i=0;i<k;i++){const u8*a=T(32);if(!i)id=a;N(w,R(T(8),8),0,0,0);key(y,vr,7,w);u64 v=V(T(8));N(w,v,0,0,0);H(y,216,3,y,w,T(32),0,0);NO(oOWNC,memcmp(a,y,32));lv-=v;}
  k=*T(1);if(k>4)return oLEN+1;for(int i=0;i<k;i++){int kd=*T(1);NO(oMINT,kd);const u8*a=T(40);lv+=V(a);if(!kd)memcpy(pay+1+40*np++,a,40);}
  if(p-s!=sl||bad)return oLEN+1;u8 z[576]={0};N(z,sl,0,0,0);if(sl>512)return oLEN+1;memcpy(z+32,s,sl);Hn(ln,217,z,32+((sl+31)&~31));}
 NO(oNET,lv!=vb);
 u64 vf=V(T(8)),cap=V(T(8));if(cap>vf)bad=1;W z={0};memcpy(z,T(16),16);
 const u8*tb=T((c+7)/8);int f=0;for(int r=0;r<c;r++)f+=tb[r/8]>>r%8&1;
 int oN=1+(c+7)/8,oD=oN+16*c,oR=oD+8*f,oB=oR+23,oP=oB+BOX*c,L=oP+PART*f,wd=(L+31)/32,na=0,fi=0;memset(m,0,32*wd);m[0]=ver;
 F(y,23,2,chg,z,0,0);N(y,R(y,8),R(y+8,8),0,2);own(w,nk,pk,avk,vr,y);F(y,24,2,chg,z,0,0);H2(kf,4,y,pk);
 for(int r=0;r<c;r++){int k=*T(1);if(k>4)return oLEN+1;NO(oPL,k!=4);na+=k;const u8*ze=T(32),*ro=T(32);u64 sg=R(T(8),8),ow=*T(1),em=R(T(8),8);NO(oRHO,ledger==1&&memcmp(ro,rho,32));ty[r]=0;
  for(int i=0;i<4;i++){if(i>=k){memset(al[i],0,32);H2(ak[i],1,avk,T(32));continue;}int kd=*T(1);const u8*th=T(32);
   if(!kd){const u8*J=T(32),*ps=T(32),*rc=T(32);u64 v=V(T(8));own(ak[i],nk,pk,avk,vr,J);cmv(y,rc,pk,ps,v);H2(al[i],10,th,y);net+=v;continue;}
   H2(ak[i],1,avk,T(32));const u8*ps=T(32);u64 v=V(T(8));net-=v;
   if(kd==1){const u8*a=T(32);NO(oDUM,v||memcmp(a,Z,32));cmv(y,T(32),a,ps,v);H2(al[i],11,th,y);continue;}
   if(kd>3)return oLEN+1;NO(oTWO,ty[r]);ty[r]=kd;if((kd==3)!=(tb[r/8]>>r%8&1))return oLEN+1;NO(oV0,v<v0);const u8*tx=T(64);
   if(kd==3){const u8*s=T(STR);int li=*T(1);if(s[0]!=11)return oVER+1;NO(oI,li>31);memcpy(pk,s+1,32);int kb=0;for(int j=0;j<512;j++){const u8*q=s+817+3*j;kb|=(q[0]|(q[1]&15)<<8)>=3329||(q[1]>>4|q[2]<<4)>=3329;}NO(oKEY,kb);
    hrof(hr,s);F(fp,14,2,pk,hr,0,0);u8*q=m+oP+PART*fi;F(w,19,3,ovk,fp,ps,0);km_enc(q+103,y,s+817,w);cnt[3]++;Fb(w,20,q+103,EK);F(CH[r],21,2,y,w,0,0);
    memcpy(EI[r],s+81+23*(li&31),16);memcpy(q,s+97+23*(li&31),7);memcpy(q+7,CH[r],32);memcpy(q+39,pk,32);memcpy(q+71,hr,32);N(w,li,0,0,0);F(y,7,2,s+33,w,0,0);memcpy(m+oN+16*r,y,8);}
   else{memcpy(pk,T(32),32);F(fp,14,2,pk,T(32),0,0);memcpy(CH[r],T(32),32);int has=*T(1);NO(oPAR,!has);if(has){int b=parent(ledger,X,avk,vr,CH[r],pk,fp,ex);if(b)return b;}}
   NO(oPK,!memcmp(pk,Z,32));Fb(w,16,tx,64);note(CM[r],K[r],CH[r],pk,fp,ps,v,w);H2(al[i],11,th,CM[r]);
   memcpy(m+oB+BOX*r,&v,7);memcpy(m+oB+BOX*r+7,tx,64);memcpy(o,fp,32);memcpy(o+32,&v,8);memcpy(o+40,tx,64);o+=104;nl++;}
  if((ty[r]==3)!=(tb[r/8]>>r%8&1))return oLEN+1;
  memset(al[4],0,32);if(r==c-1){N(w,vf,cap,0,0);H2(al[4],12,kf,w);}
  N(w,0,c,0,0);H2(y,30,ze,w);H(y,13,5,y,ak[0],ak[1],ak[2],ak[3]);H(pk,14,5,al[0],al[1],al[2],al[3],al[4]);N(w,sg,ow,em,0);H(pk,15,3,pk,ro,w,0,0);H2(A[r],16,y,pk);
  u8*t=m+oN+16*r,*b=m+oB+BOX*r;u64 d0=br|(ex>>6)<<32,d1=lg(c)|(ty[r]==3)<<8;
  if(!ty[r]){pad(t,8,25,chg,A[r]);pad(b,BOX,26,chg,A[r]);}else pad(b,BOX,18,K[r],CM[r]);
  if(ty[r]==2)tag(t,29,CH[r],d0,d1,0,A[r]);
  if(ty[r]==3){u8*q=m+oP+PART*fi;m[1+r/8]|=1<<r%8;memset(w,0,32);memcpy(w,EI[r],16);tag(m+oD+8*fi,33,w,d0,d1,0,A[r]);pad(q+7,32,27,ovk,A[r]);pad(q+39,64,28,CH[r],A[r]);fi++;}
  tag(t+8,31,chg,d0,d1,t[0]<<8|t[1],A[r]);}
 if(bad)return oLEN+1;NO(oNET,net-(int64_t)vf!=vb);memcpy(m+oR,&vf,7);memcpy(m+oR+7,z,16);pad(m+oR,23,22,chg,A[c-1]);
 if(off>>oMEMO&1&&p<e){wd=R(T(2),2);if(32*wd>MEMO||e-p<32*wd)return oLEN+1;memcpy(m,T(32*wd),32*wd);}
 if(bad||p!=e)return oLEN+1;
 int nc=(wd+7)/8;for(int i=0;i<nc;i++)Hn(ch8[i],22,m+256*i,32*(wd-8*i<8?wd-8*i:8));
 u8 q[224];N(q,na,vb,br,ex);N(q+32,c,wd,ledger==2?x:0,0);memcpy(q+64,id,32);memcpy(q+96,ln,32);root(q+128,38,lg(nc),ch8,nc);root(q+160,37,lg(c),A,c);memcpy(q+192,an,32);Hn(out,21,q,ledger==2&&x?224:192);
 N(w,0,c,0,0);H2(out+32,20,out,w);memcpy(out+64,&wd,2);vf-=cap;memcpy(out+66,&vf,8);memcpy(out+74,&cap,8);memcpy(out+82,&ex,4);out[86]=nl;pay[0]=np;memcpy(o,pay,1+40*np);return 0;}
