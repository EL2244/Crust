// -DPAR=fmt,N,ht,k,l,eta,g1,g,cap,nz : as a library, the native verifier, expander and signer; as a program, prints the parameter file
#include "relation.h"
#ifndef REL
#define REL relS
#endif
static Rel S;static Par P{PAR};static D gid,net;static int SL,EL;
#ifndef HID
#define HID 0
#endif
// HID: signature bytes = u 160 | c 80 | row (P4: 144, 64); mu, w by tags 10, 14
static D blind(const K*u,K*pb,const u8*m,L*mu){K v[46],y[24]={};int c=2*S.ncl;memcpy(y,u,8*HID);memcpy(y+HID,m,160-8*HID);memcpy(pb,u+HID,8*c);memcpy(pb+c,m,160-8*HID);D q=ch(10,0,0,gid,y,16);xof(adr(10,0,2,0),q,y+16,(K*)mu,8);memcpy(v,u,8*HID);memcpy(v+HID,mu,16*S.nmu);memcpy(v+HID+2*S.nmu,pb,8*c);return ch(14,0,0,gid,v,HID+2*S.nmu+c);}
#define XB (HID?8*HID+16*S.ncl:0)
static void init(){if(SL)return;fields();S=REL();P.init(S);if(char*e=getenv("NET"))for(int i=0;i<32;i++)sscanf(e+2*i,"%2hhx",(u8*)&net+i);gid=P.gid(S,net);SL=XB+P.len+3&~3;EL=XB+8*(4*(P.N>>P.ht)+P.eta*(P.d+1)+2*(P.npad+1+2*P.kap+P.d+1)+!!P.g1+3+P.nz+P.kap+P.l*(P.nr+4*P.ht)+2*P.k*(P.kr+S.npub/8/P.k+1));}
extern "C" void ls_len(u32*n){init();n[0]=SL;n[1]=EL;}
extern "C" int ls_expand(const u8*m,const u8*u,const u8*sg,u8*o,int f){init();XR.clear();XA.clear();XL.clear();XN.clear();LEAST=f&1;K pk[4];memcpy(pk,u,32);K uc[34],pb[10];L mu[6];D hs;if(HID)memcpy(uc,sg,XB),hs=blind(uc,pb,m,mu);bool ok=HID?verify(S,P,gid,pb,m,Bytes(sg+XB,sg+XB+P.len),mu)&&!memcmp(&hs,u,32):verify(S,P,gid,pk,m,Bytes(sg,sg+P.len));for(int i=P.len+XB;i<SL;i++)ok&=!sg[i];if(f&2)return!ok;
 vector<K>w(uc,uc+XB/8);auto pd=[&](int s,int p){D x=XN[s<<16|p];w.insert(w.end(),x.w,x.w+4);};for(int p=0;p<P.N>>P.ht;p++)pd(P.ht,p);w.insert(w.end(),XR.begin(),XR.end());XL.resize(P.l*(P.nr+1));
 for(int i=0;i<P.l;i++){K*x=&XL[i*(P.nr+1)];w.insert(w.end(),x+1,x+1+P.nr);for(int s=0;s<P.ht;s++)pd(s,x[0]>>s^1);}w.insert(w.end(),XA.begin(),XA.end());if(ok&&8*w.size()!=EL)fprintf(stderr,"EL %d %zu\n",EL,8*w.size());w.resize(EL/8);memcpy(o,&w[0],EL);return!ok;}
// signs under a hidden key: u is taken free, with no link constraint on it; gives w and the signature bytes
extern "C" int ls_hsign(const u8*sec,const u8*u,const u8*m,u8*w,u8*sg){init();K uc[34]={},pb[10];L mu[6];memcpy(uc,u,8*HID);blind(uc,pb,m,mu);u8 pub[80];for(int j=0;j<10;j++)unpack(pb[j],pub+8*j);Bytes v(S.nw),s;S.wit(sec,pub,&v[0],1);auto c=claims(S,&v[0],pub,mu);memcpy(uc+HID,&c[0],16*S.ncl);D hs=blind(uc,pb,m,mu),zc{9},bid{7},rq{},no{};for(int j=0;j<10;j++)unpack(pb[j],pub+8*j);int ok=sign(S,P,gid,bid,zc,sec,pub,m,rq,no,s,mu);memcpy(w,&hs,32);memset(sg,0,SL);memcpy(sg,uc,XB);memcpy(sg+XB,&s[0],P.len);return ok;}
// derives the packed public key from a 32-byte seed
extern "C" void ls_key(const u8*seed,u8*pk){init();D sd,z,zc;u8 b[32];memcpy(&sd,seed,32);keygen(S,sd,net,0,z,zc,b);for(int i=0;i<4;i++)((K*)pk)[i]=pack(b+8*i);}
extern "C" int ls_sign(const u8*seed,const u8*m,u8*sg){init();D sd,z,zc,bid{7},rq{},no{};u8 b[32];memcpy(&sd,seed,32);keygen(S,sd,net,0,z,zc,b);Bytes s;int ok=sign(S,P,gid,bid,zc,(u8*)&z,b,m,rq,no,s);s.resize(SL);memcpy(sg,&s[0],SL);return ok;}
// a proof run on a false witness (wire byte at xor x), honest prover otherwise: negative test
extern "C" int ls_false(const u8*seed,const u8*m,u8*sg,int at,int x){init();D sd,z,zc;u8 b[32];memcpy(&sd,seed,32);keygen(S,sd,net,0,z,zc,b);Bytes v(S.nw),s;S.wit((u8*)&z,b,&v[0],0);v[at]^=x;K pw[4];for(int i=0;i<4;i++)pw[i]=pack(b+8*i);D sid;auto m0=stmt(S,gid,pw,m,sid);vector<K>c(P.nr*(P.d+1));K q[8]={1};xof(5,zc,q,&c[0],c.size());int ok=prove(S,P,m0,sid,b,&v[0],c,s);s.resize(SL);memcpy(sg,&s[0],SL);return ok;}
extern "C" void ls_boxes(const u8*z,K*o){init();Bytes v(S.nw);u8 b[32];S.wit(z,b,&v[0],1);for(int u=0;u<S.nw;u++)if(u>=S.ng)*o++=IO[v[u]];else if(S.x[u].size())*o++=IO[LINV[v[u]]];for(int i=0;i<32;i++)*o++=IO[b[i]];}
template<class T>void pa(const char*n,T*a,int q){printf("\"%s\":[",n);for(int i=0;i<q;i++)printf(sizeof(T)==8?"%s%lu":"%s%ld",i?",":"",(long)a[i]);puts("],");}
void pf(const char*n,vector<Form>&v){printf("\"%s\":[",n);for(size_t i=0;i<v.size();i++){printf("%s[",i?",":"");for(size_t j=0;j<v[i].size();j++)printf("%s[%d,%d]",j?",":"",v[i][j].var,v[i][j].c);printf("]");}puts("],");}
#define Q(n,v) printf("\"%s\":%d,",n,(int)(v));
int main(){init();puts("{");pa("IO",IO,256);pa("CB",CB,16);pa("DUAL",DUAL,8);pa("D1",D1,8);pa("D2",D2,8);pa("gid",gid.w,4);pa("pc",&P.pc[0],P.npad);pa("ps",&P.ps[0],P.npad);pa("cl",&S.cl[0],S.cl.size());pa("mu_",&S.mu[0],S.mu.size());pf("x",S.x);pf("lin",S.lin);
 Q("N",P.N)Q("hh",P.ht)Q("nc_",P.N>>P.ht)Q("k",P.k)Q("l",P.l)Q("eta",P.eta)Q("g1",P.g1)Q("gq",P.g)Q("nz",P.nz)Q("hb",P.hb)Q("kap",P.kap)Q("d",P.d)Q("T",P.T)Q("nt",P.nt)Q("gt",P.gt)Q("kr",P.kr)Q("rows",P.rows)Q("nr",P.nr)Q("npad",P.npad)Q("ncl",S.ncl)Q("ng",S.ng)Q("nw",S.nw)Q("npub",S.npub)
 Q("T_SID",T_SID)Q("T_LEAF",T_LEAF)Q("T_NODE",T_NODE)Q("T_ROOT",T_ROOT)Q("T_ABS",T_ABS)Q("T_COIN",T_COIN)Q("PFX",adr(0,0,0,0)>>54)Q("siglen",P.len)Q("FMT",P.fmt)Q("HID",HID)Q("nmu",S.nmu)printf("\"EL\":%d}\n",EL);}
