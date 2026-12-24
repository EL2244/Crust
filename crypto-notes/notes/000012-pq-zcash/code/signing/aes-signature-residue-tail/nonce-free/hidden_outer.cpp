// Outer bytes of the hidden row P5: derivation, pin, word, and the checker
#include "relation.h"
struct Hid{Rel R,S;Par P;int b;D net,gid;vector<L>nu;   // b = 5 blocks
  Hid(Rel r,Par p,D n):R(r),S(relS()),P(p),b(r.ncl),net(n){if(b!=5)abort();P.init(R);FMT=0;K k[5]={n.w[0],n.w[1],n.w[2],n.w[3],R.id};nu.resize(b+4);X(T_NU,0,0,k,40,&nu[0],16*b+64);gid=P.gid(R,net);}
  vector<L>mu(vector<K>u){u.insert(u.begin(),gid.w,gid.w+4);vector<L>o(4);X(T_PIN,0,0,&u[0],192,&o[0],64);return o;}
  D word(vector<K>u,const vector<L>&m,const K*c){u.insert(u.end(),&m[0].a,&m[0].a+2*b-2);u.insert(u.end(),c,c+2*b);return dg(T_WRD,0,0,&u[0],8*u.size());}
  bool sign(D seed,u64 idx,D bid,D m,D sg,D om,D rest,D noise,vector<K>&u,vector<K>&c,D&w,Bytes&sig){D z,zc;u8 q[32],pub[80]={0};keygen(S,seed,net,idx,z,zc,q);FMT=P.fmt;D in[2]={{},m},sr[2],sec[2];for(int i=0;i<4;i++)in[0].w[i]=pack(q+8*i);
    D d4[4]={gid,sg,in[0],m};X(T_DER,0,0,d4,128,sr,64);sec[0]=z;sec[1]=sr[1];D r4[4]={gid,sg,rest,om},req=dg(T_REQ,0,0,r4,128);
    Bytes v(R.nw);R.wit((u8*)sec,pub,&v[0],1);vector<L>zero(4,L0),g=claims(R,&v[0],pub,&zero[0]);for(int j=0;j<2;j++)g[j]+=L{in[0].w[2*j],in[0].w[2*j+1]};
    for(int j=0;j<5;j++){L s=L0;for(int i=0;i<b;i++)s+=nu[i+j]*g[i];g.push_back(s);}u.assign(20,0);K zb[8]={0};for(int i=0;i<5;i++){memcpy(zb,sr,32);zb[4]=i;D t=dg(T_PAD,0,0,zb,40);memcpy(&u[4*i],t.w,32);}u.resize(2*b+10);for(size_t i=0;i<u.size();i++)u[i]^=(&g[0].a)[i];
    auto M=mu(u),cl=claims(R,&v[0],pub,&M[0]);c.assign(&cl[0].a,&cl[0].a+2*b);for(int i=0;i<2*b;i++)unpack(c[i],pub+8*i);w=word(u,M,&c[0]);
    lg("pk",&in[0],32);lg("nu",&nu[0],16*nu.size());lg("s",&sr[0],32);lg("rho",&sr[1],R.nsec-32);lg("req",&req,32);lg("g",&g[0],16*b);lg("u",&u[0],8*u.size());lg("mu",&M[0],16*M.size());lg("c",&c[0],16*b);lg("w",&w,32);
    FILE*l=LOG;LOG=0;bool ok=::sign(R,P,gid,bid,zc,(u8*)sec,pub,(u8*)&m,req,noise,sig,&M[0]);LOG=l;lg("sig",&sig[0],sig.size());return ok;}
  bool check(D m,const vector<K>&u,vector<K>c,const D&w,const Bytes&sig){if((int)u.size()!=2*b+10||(int)c.size()!=2*b)return 0;FMT=P.fmt;auto M=mu(u);if(!(word(u,M,&c[0])==w))return 0;return verify(R,P,gid,&c[0],(u8*)&m,sig,&M[0]);}};
int main(){fields();FILE*f=fopen("build/vector-hidden.json","w");fputs("[",f);for(int t=0;t<2;t++){Par p=t&1?Par{73,1536,6,16,24,7,0,0,144,7,1}:Par{72,928,5,16,29,7,0,0,145,7,1};D net{5},seed{1,2,3,4},bid{7},m{0x1111,0x2222,3,4},sg{9,9},om{10},rest{11},no{},w;
  Hid H(relP5(),p,net);vector<K>u,c;Bytes s;LOG=f;fprintf(f,"%s{\"fmt\": %d, \"idx\": 0",t?",\n":"",p.fmt);lg("net",&net,32);lg("seed",&seed,32);lg("bid",&bid,32);lg("m",&m,32);lg("sigma",&sg,32);lg("om",&om,32);lg("rest",&rest,32);lg("noise",&no,32);
  bool ok=H.sign(seed,0,bid,m,sg,om,rest,no,u,c,w,s);LOG=0;fputs("}",f);nH=0;ok&=H.check(m,u,c,w,s);u64 n=nH;int rej=0,all=0;
  for(auto*x:{&u,&c})for(auto&y:*x){y^=4;rej+=!H.check(m,u,c,w,s);auto M=H.mu(u);rej+=!H.check(m,u,c,H.word(u,M,&c[0]),s);y^=4;all+=2;}for(int i=0;i<4;i++){m.w[i]^=1;rej+=!H.check(m,u,c,w,s);m.w[i]^=1;all++;}
  {auto x=u;x.push_back(0);rej+=!H.check(m,x,c,H.word(x,H.mu(x),&c[0]),s);x.resize(1);rej+=!H.check(m,x,c,w,s);rej+=!H.check(m,u,{c[0]},w,s);all+=3;}   // other lengths
  printf("fmt %d ok %d rides %zu B, check %lu calls, rejected %d/%d\n",p.fmt,ok,8*(u.size()+c.size())+s.size(),n,rej,all);}fputs("]\n",f);}
