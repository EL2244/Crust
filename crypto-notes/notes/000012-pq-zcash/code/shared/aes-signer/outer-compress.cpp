// Outer bytes of the hidden rows P5, P4: derivation, pin, word, and the checker (suite C)
#include "relation.h"
enum{T_PIN=10,T_DER,T_NU,T_PAD,T_WRD};
struct Hid{Rel R,S;Par P;int b;D net,gid;vector<L>nu;   // b blocks: 5 or 4
  Hid(Rel r,Par p,D n):R(r),S(relS()),P(p),b(r.ncl),net(n){P.init(R);FMT=0;K k[8]={R.id};nu.resize(b+4);xof(adr(T_NU,0,0,0),net,k,&nu[0].a,2*b+8);gid=P.gid(R,net);}
  vector<L>mu(const vector<K>&u,const K*d){K t[8]={u[16],u[17],b>4?u[18]:d[0],b>4?u[19]:d[1]};vector<L>o(b-1);xof(adr(T_PIN,0,2,0),ch(T_PIN,0,0,gid,&u[0],16),t,&o[0].a,2*b-2);return o;}
  D word(vector<K>u,const vector<L>&m,const K*c){u.insert(u.end(),&m[0].a,&m[0].a+2*b-2);u.insert(u.end(),c,c+2*b);return ch(T_WRD,0,0,gid,&u[0],u.size());}
  bool sign(D seed,u64 idx,D bid,D m,D sg,D om,D rest,D noise,vector<K>&u,vector<K>&c,D&w,Bytes&sig){D z,zc;u8 q[32],pub[80]={0};keygen(S,seed,net,idx,z,zc,q);FMT=P.fmt;D in[2]={{},m},sr[2],sec[2];for(int i=0;i<4;i++)in[0].w[i]=pack(q+8*i);
    xof(adr(T_DER,0,0,0),sg,in[0].w,sr[0].w,8);sec[0]=z;sec[1]=sr[1];D r2[2]={rest,om},req=h(adr(T_DER,1,0,0),sg,r2[0].w);if(b<5)unpack(m.w[0],pub+64),unpack(m.w[1],pub+72);
    Bytes v(R.nw);R.wit((u8*)sec,pub,&v[0],1);vector<L>zero(4,L0),g=claims(R,&v[0],pub,&zero[0]);for(int j=0;j<2;j++)g[j]+=L{in[0].w[2*j],in[0].w[2*j+1]};
    for(int j=0;j<5;j++){L s=L0;for(int i=0;i<b;i++)s+=nu[i+j]*g[i];g.push_back(s);}u.assign(20,0);K zb[8]={0};for(int i=0;i<5;i++){D t=h(adr(T_PAD,0,0,i),sr[0],zb);memcpy(&u[4*i],t.w,32);}u.resize(2*b+10);for(size_t i=0;i<u.size();i++)u[i]^=(&g[0].a)[i];
    auto M=mu(u,m.w),cl=claims(R,&v[0],pub,&M[0]);c.assign(&cl[0].a,&cl[0].a+2*b);for(int i=0;i<2*b;i++)unpack(c[i],pub+8*i);w=word(u,M,&c[0]);
    lg("pk",&in[0],32);lg("nu",&nu[0],16*nu.size());lg("s",&sr[0],32);lg("rho",&sr[1],R.nsec-32);lg("req",&req,32);lg("g",&g[0],16*b);lg("u",&u[0],8*u.size());lg("mu",&M[0],16*M.size());lg("c",&c[0],16*b);lg("w",&w,32);
    FILE*l=LOG;LOG=0;bool ok=::sign(R,P,gid,bid,zc,(u8*)sec,pub,(u8*)&m,req,noise,sig,&M[0]);LOG=l;lg("sig",&sig[0],sig.size());return ok;}
  bool check(D m,const vector<K>&u,vector<K>c,const D&w,const Bytes&sig){if((int)u.size()!=2*b+10||(int)c.size()!=2*b)return 0;FMT=P.fmt;auto M=mu(u,m.w);if(!(word(u,M,&c[0])==w))return 0;if(b<5)c.push_back(m.w[0]),c.push_back(m.w[1]);return verify(R,P,gid,&c[0],(u8*)&m,sig,&M[0]);}};
int main(){fields();FILE*f=fopen("vec-outer.json","w");fputs("[",f);for(int t=0;t<4;t++){Par p=t&1?Par{t<2?4:8,1536,6,16,20,6,0,1,110,7}:Par{t<2?3:7,3072,7,16,17,6,10,2,113,7};D net{5},seed{1,2,3,4},bid{7},m{0x1111,0x2222,3,4},sg{9,9},om{10},rest{11},no{},w;
  Hid H(t<2?relP5():relP4(),p,net);vector<K>u,c;Bytes s;LOG=f;fprintf(f,"%s{\"fmt\": %d, \"idx\": 0",t?",\n":"",p.fmt);lg("net",&net,32);lg("seed",&seed,32);lg("bid",&bid,32);lg("m",&m,32);lg("sigma",&sg,32);lg("om",&om,32);lg("rest",&rest,32);lg("noise",&no,32);
  bool ok=H.sign(seed,0,bid,m,sg,om,rest,no,u,c,w,s);LOG=0;fputs("}",f);nH=0;ok&=H.check(m,u,c,w,s);u64 n=nH;int rej=0,all=0;
  for(auto*x:{&u,&c})for(auto&y:*x){y^=4;rej+=!H.check(m,u,c,w,s);auto M=H.mu(u,m.w);rej+=!H.check(m,u,c,H.word(u,M,&c[0]),s);y^=4;all+=2;}for(int i=0;i<4;i++){m.w[i]^=1;rej+=!H.check(m,u,c,w,s);m.w[i]^=1;all++;}
  {auto x=u,y=c;x.push_back(0);y.push_back(0);rej+=!H.check(m,x,c,H.word(x,H.mu(x,m.w),&c[0]),s)+!H.check(m,u,y,w,s);all+=2;}   // a word more
  printf("fmt %d ok %d rides %zu B, check %lu calls, rejected %d/%d\n",p.fmt,ok,8*(u.size()+c.size())+s.size(),n,rej,all);}fputs("]\n",f);}
