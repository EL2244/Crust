// Branch relations. Gate u has input v_u, so v_u is 0 or c5; b = v_u / c5. Claim j gains b * beta_j, beta_j = mu[nmu + j] (derived, not hashed).
#pragma once
#include "relation.h"
static Rel branch(Rel R,u64 id,int u,int off=0){R.id=id;R.x[u]={{u,1}};R.secwire.resize(R.nsec+8,-1);R.secwire[R.nsec]=u;R.nsec+=8;
  for(int j=0;j<R.ncl;j++){R.lin.push_back({{u,EINV[0xc5]}});R.lin.resize(R.lin.size()+15);R.cl.push_back(j);R.mu.push_back(R.nmu+off+j);}return R;}
static Rel relP5b(){return branch(relP5(),5,1532);}
static Rel relSb(){Bld b(4,480,520,32,32);for(int i=0;i<32;i++)b.R.secwire[i]=480+i;   // z whole in wires 480..511; 512..519 are zero
  b.place=[](int id,int r,int i){return r==0?416+i:id==0?16*(r-1)+i:r>2?224+16*(r-3)+i:r==2?468+i:472;};
  vector<Bytes>z;for(int i=0;i<32;i++)z.push_back(b.sec(i));auto w=b.keys(z,0);
  for(int q=0;q<2;q++){Bld::Blk c;for(int i=0;i<16;i++)c[i]=b.con(i?0:q);c=b.enc(w,c,q);for(int i=0;i<16;i++)b.eqs.push_back(b.ad(c[i],b.pub(16*q+i)));}return branch(b.done(),4,473);}
// Tag form: pub = (c: 6 words, x_0, x_1: 4 words, t: 1 word); mu[0..3] constant, beta = mu[4..6]; y = wires 1504..1535
static Rel relTag(){Bld b(6,1504,1536,88,32);for(int i=0;i<32;i++)b.R.secwire[i]=1504+i;int nx=1473;
  b.place=[&](int id,int r,int i){return r==0?(id&&i>44?-1:1376+52*id+i):id<5?(r>2?192*id+16*(r-3)+i:id?nx++:1344+16*(r-1)+i):r<13?192*id+16*(r-1)+i:r==13?(i%5?-1:1468+4*id+i/5):i?-1:1491+id;};
  vector<Bytes>y,z;for(int i=0;i<32;i++)y.push_back(b.sec(i));auto w=b.keys(y,0);Bld::Blk o[7];
  for(int q=0;q<5;q++){for(int i=0;i<16;i++)o[q][i]=b.con(i%4||i>8?0:q>>i/4&1);o[q]=b.enc(w,o[q],q);if(q<2)z.insert(z.end(),o[q].begin(),o[q].end());}
  auto u=b.keys(z,1);for(int q=5;q<7;q++){for(int i=0;i<16;i++)o[q][i]=b.pub(16*q-32+i);o[q]=b.enc(u,o[q],q);}
  for(int j=0;j<3;j++)for(int g=0;g<3;g++){for(int i=0;i<16;i++)b.R.lin.push_back(b.sp(g?o[g-1][i]:b.ad(o[2+j][i],b.pub(16*j+i))));b.R.cl.push_back(j);b.R.mu.push_back(g?j+g-1:-1);}
  b.R.ncl=3;auto tg=b.ad(o[5][0],o[6][0]);b.R.pg=1499;b.R.pb=b.sp(b.ad(tg,b.pub(80)));b.in[1499]=b.ad(b.con(1),b.var(1498,EINV[0xc5]));Rel R=branch(b.done(),6,1498,4);return R;}
// own key id: net' binds the relation and the public string; it replaces net in gid and Gen, and KEY calls carry e = id
static D netp(const Rel&R,const D&net,const K*str,int n){FMT=0;vector<K>w{R.id};w.insert(w.end(),str,str+n);return ch(T_NU,2,0,net,&w[0],w.size());}
static void branchkey(const Rel&R,const D&seed,const D&np,u64 idx,u8*z,D&zc){K b[8]={np.w[0],np.w[1],np.w[2],np.w[3],1,idx};D x=h(adr(T_KEY,R.id,0,0),seed,b);memcpy(z,&x,32);zc=h(adr(T_KEY,R.id,1,0),seed,b);}
