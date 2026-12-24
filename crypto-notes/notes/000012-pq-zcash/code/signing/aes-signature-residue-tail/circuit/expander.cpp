// -DPAR=fmt,N,ht,k,j,tb,r,eta,sh,l,g1,g,cap,nz : native verifier and expander (.so); main prints the parameters and relation as JSON
#include "relation.h"
#define SL SL_
#ifndef REL
#define REL relS
#endif
static Rel S;static Par P{PAR};static D gid,net;static int SL,EL;
#ifndef HID
#define HID 0
#endif
// HID: signature bytes = u 160 | c 80 | row; mu and w by the roles pin and wrd
#define PINC {K t[24];memcpy(t,&gid,32);memcpy(t+4,y,160);Hw(T_PIN,t,192).out(0,mu,64);}
#define WRDC return Hw(T_WRD,v,8*(HID+2*S.nmu+c)).dig();
static D blind(const K*u,K*pb,const u8*m,L*mu){K v[46],y[24]={};int c=2*S.ncl;memcpy(y,u,8*HID);memcpy(y+HID,m,160-8*HID);memcpy(pb,u+HID,8*c);memcpy(pb+c,m,160-8*HID);PINC memcpy(v,u,8*HID);memcpy(v+HID,mu,16*S.nmu);memcpy(v+HID+2*S.nmu,pb,8*c);WRDC}
#define XB (HID?8*HID+16*S.ncl:0)
static int DL;
#define LW (8*P.ng_+P.nr)
static void init(){if(SL)return;fields();S=REL();P.init(S);if(char*e=getenv("NET"))for(int i=0;i<32;i++)sscanf(e+2*i,"%2hhx",(u8*)&net+i);gid=P.gid(S,net);while(P.N>>P.ht-DL<P.l)DL++;SL=XB+P.len+3&~3;EL=XB+8*(4*(P.N>>P.ht)+P.rw+2*(P.npad+1)+P.ww+!!P.g1+3+P.nz+P.l*(LW+4*(P.ht-DL))+9*(P.N>>P.ht)*((1<<DL)-1)+2*(P.rows*P.m+S.npub/16+1)+P.rows*P.k+(P.r?2*P.n*P.rs:0));}
extern "C" void ls_len(u32*n){init();n[0]=SL;n[1]=EL;}
extern "C" int ls_expand(const u8*m,const u8*u,const u8*sg,u8*o,int f){init();XR.clear();XA.clear();XL.clear();XN.clear();LEAST=f&1;TAP=1;K pk[4];memcpy(pk,u,32);K uc[34],pb[10];L mu[6];D hs;if(HID)memcpy(uc,sg,XB),hs=blind(uc,pb,m,mu);bool ok=HID?verify(S,P,gid,pb,m,Bytes(sg+XB,sg+XB+P.len),mu)&&!memcmp(&hs,u,32):verify(S,P,gid,pk,m,Bytes(sg,sg+P.len));TAP=0;for(int i=P.len+XB;i<SL;i++)ok&=!sg[i];if(f&2)return!ok;
 vector<K>w(uc,uc+XB/8);auto pd=[&](int s,int p){D x=XN[s<<16|p];w.insert(w.end(),x.w,x.w+4);};for(int p=0;p<P.N>>P.ht;p++)pd(P.ht,p);for(int s=P.ht;s>P.ht-DL;s--)for(int p=0;p<P.N>>s;p++)w.push_back(XN.count(s-1<<16|2*p)),pd(s-1,2*p),pd(s-1,2*p+1);w.insert(w.end(),XR.begin(),XR.end());XL.resize(P.l*(LW+1));
 for(int i=0;i<P.l;i++){K*x=&XL[i*(LW+1)];w.insert(w.end(),x+1,x+1+LW);for(int s=0;s<P.ht-DL;s++)pd(s,x[0]>>s^1);}w.insert(w.end(),XA.begin(),XA.end());if(ok&&8*w.size()!=EL)fprintf(stderr,"EL %d %zu\n",EL,8*w.size());w.resize(EL/8);memcpy(o,&w[0],EL);return!ok;}
// HID: u is taken free, with no link constraint on it; gives w and the bytes
extern "C" int ls_hsign(const u8*sec,const u8*u,const u8*m,u8*w,u8*sg){init();K uc[34]={},pb[10];L mu[6];memcpy(uc,u,8*HID);blind(uc,pb,m,mu);u8 pub[80];for(int j=0;j<10;j++)unpack(pb[j],pub+8*j);Bytes v(S.nw),s;S.wit(sec,pub,&v[0],1);auto c=claims(S,&v[0],pub,mu);memcpy(uc+HID,&c[0],16*S.ncl);D hs=blind(uc,pb,m,mu),zc{9},bid{7},rq{},no{};for(int j=0;j<10;j++)unpack(pb[j],pub+8*j);int ok=sign(S,P,gid,bid,zc,sec,pub,m,rq,no,s,mu);memcpy(w,&hs,32);memset(sg,0,SL);memcpy(sg,uc,XB);memcpy(sg+XB,&s[0],P.len);return ok;}
// ls_key: seed 32 B -> pk (packed)
extern "C" void ls_key(const u8*seed,u8*pk){init();D sd,z,zc;u8 b[32];memcpy(&sd,seed,32);keygen(S,sd,net,0,z,zc,b);for(int i=0;i<4;i++)((K*)pk)[i]=pack(b+8*i);}
extern "C" int ls_sign(const u8*seed,const u8*m,u8*sg){init();D sd,z,zc,bid{7},rq{},no{};u8 b[32];memcpy(&sd,seed,32);keygen(S,sd,net,0,z,zc,b);Bytes s;int ok=sign(S,P,gid,bid,zc,(u8*)&z,b,m,rq,no,s);s.resize(SL);memcpy(sg,&s[0],SL);return ok;}
// a proof run on a false witness (wire byte at xor x), honest prover otherwise: negative test
extern "C" int ls_false(const u8*seed,const u8*m,u8*sg,int at,int x){init();D sd,z,zc;u8 b[32];memcpy(&sd,seed,32);keygen(S,sd,net,0,z,zc,b);Bytes v(S.nw),s;S.wit((u8*)&z,b,&v[0],0);v[at]^=x;K pw[4];for(int i=0;i<4;i++)pw[i]=pack(b+8*i);D sid;auto m0=stmt(S,gid,pw,m,sid);vector<u16>c(P.nr*P.D1);K q[8]={1};Hw(T_TAPE,q,64,zc).out(0,&c[0],2*c.size());int ok=prove(S,P,m0,sid,b,&v[0],c,0,s,pw,0);s.resize(SL);memcpy(sg,&s[0],SL);return ok;}
extern "C" void ls_boxes(const u8*z,K*o){init();Bytes v(S.nw);u8 b[32];S.wit(z,b,&v[0],1);for(int u=0;u<S.nw;u++)if(u>=S.ng)*o++=IO[v[u]];else if(S.x[u].size())*o++=IO[LINV[v[u]]];for(int i=0;i<32;i++)*o++=IO[b[i]];}
template<class T>void pa(const char*n,T*a,int q){printf("\"%s\":[",n);for(int i=0;i<q;i++)printf(sizeof(T)==8?"%s%lu":"%s%ld",i?",":"",(long)a[i]);puts("],");}
void pf(const char*n,vector<Form>&v){printf("\"%s\":[",n);for(size_t i=0;i<v.size();i++){printf("%s[",i?",":"");for(size_t j=0;j<v[i].size();j++)printf("%s[%d,%d]",j?",":"",v[i][j].var,v[i][j].c);printf("]");}puts("],");}
#define Q(n,v) printf("\"%s\":%d,",n,(int)(v));
int main(){init();puts("{");pa("IO",IO,256);pa("CB",CB,16);pa("DUAL",DUAL,8);pa("D1",D1,8);pa("D2",D2,8);pa("gid",gid.w,4);pa("LA",&LA[0].a,16);{Mat A(8,vector<u16>(8)),B(4,vector<u16>(4));u16 t[8];auto tr=[&](L x,int n){L s=L0;for(int i=0;i<n;i++)s+=fr(x,16*i);co(s,t);return t[0];};for(int i=0;i<64;i++){A[i/8][i%8]=tr(LA[i/8]*LA[i%8],8);if(i<16)B[i/4][i%4]=tr(LA[i/4]*LA[i%4],4);}A=minv(A);B=minv(B);
 vector<L>d8(8,L0),d4(4,L0),DD,EV;for(int i=0;i<64;i++){d8[i/8]+=LA[i%8]*sk(A[i/8][i%8]);if(i<16)d4[i/4]+=LA[i%4]*sk(B[i/4][i%4]);}for(int c=0;c<P.k;c++)for(int a=0;a<P.m;a++){L s=L0;for(int q=0;q<8;q++)s+=d8[q]*sk(P.I2[c][8*a+q]);DD.push_back(s);}
 for(int u=0;u<4;u++)for(int x=0;x<P.ww;x++){L s=L0;for(int i=0;i<4;i++)s+=fr(P.ev_[4*x%P.j+i][4*x/P.j],128-16*u)*d4[i];EV.push_back(s);}pa("DD",&DD[0].a,2*DD.size());pa("EV",&EV[0].a,2*EV.size());
 vector<K>im(64,0),du;for(int i=0;i<64;i++)for(int j=0;j<64;j++){K x=km(1ull<<i,1ull<<j),s=0;for(int q=0;q<64;q++)s^=x,x=km(x,x);im[i]|=s<<j;}for(int i=0;i<64;i++)du.push_back(solve(im,1ull<<i));pa("du",&du[0],64);}pa("cl",&S.cl[0],S.cl.size());pa("mu_",&S.mu[0],S.mu.size());pf("x",S.x);pf("lin",S.lin);
 Q("N",P.N)Q("hh",P.ht)Q("nc_",P.N>>P.ht)Q("k",P.k)Q("l",P.l)Q("eta",P.eta)Q("g1",P.g1)Q("gq",P.g)Q("nz",P.nz)Q("hb",P.hb)Q("DL",DL)Q("jw",P.j)Q("rm",P.r)Q("rs_",P.rs)Q("mm",P.m)Q("e1",P.e+1)Q("wl",P.wl)Q("D1_",P.D1)Q("ne",P.ne)Q("NG",P.ng_)Q("rw_",P.rw)Q("ww_",P.ww)Q("sh_",P.sh)Q("d",P.d)Q("T",P.T)Q("nt",P.nt)Q("gt",P.gt)Q("rows",P.rows)Q("nr",P.nr)Q("npad",P.npad)Q("ncl",S.ncl)Q("ng",S.ng)Q("nw",S.nw)Q("npub",S.npub)
 Q("siglen",P.len)Q("FMT",P.fmt)Q("HID",HID)Q("nmu",S.nmu)printf("\"EL\":%d}\n",EL);}
