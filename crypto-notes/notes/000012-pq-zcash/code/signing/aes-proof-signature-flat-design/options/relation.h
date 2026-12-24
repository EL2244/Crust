// Relation builder: symbolic AES over E-affine forms; equal S-box inputs share one box.
#pragma once
#include "signer.h"
#include <array>
#include <functional>
struct Bld{Rel R;int nv;using F=Bytes;using Blk=std::array<F,16>;std::map<F,int>seen;vector<F>in,eqs;std::function<int(int,int,int)>place;
  Bld(u64 id,int ng,int nw,int npub,int nsec){R.id=id;R.ng=ng;R.nw=nw;R.npub=npub;R.nsec=nsec;nv=nw+npub+1+nsec;in.assign(ng,F(nv,0));R.secwire.assign(nsec,-1);}
  F var(int i,u8 c=1){F f(nv,0);f[i]=c;return f;} F pub(int i){return var(R.nw+i);} F con(u8 c){return var(R.nw+R.npub,c);} F sec(int i){return var(R.secwire[i]>=0?R.secwire[i]:R.nw+R.npub+1+i);}
  static F ad(F a,const F&b,u8 c=1){for(size_t i=0;i<a.size();i++)if(b[i])a[i]^=c==1?b[i]:em(c,b[i]);return a;}
  F sbox(const F&x,int blk,int r,int i){auto q=seen.find(x);int u;if(q!=seen.end())u=q->second;else{u=place(blk,r,i);if(u<0)return con(0);seen[x]=u;in[u]=x;R.order.push_back(u);}return ad(var(u),con(0x63));}
  vector<F>keys(vector<F>w,int id){int nk=w.size()/4,q=0;u8 rc=1;for(int i=nk;i<4*(nk+7);i++){F t[4];for(int j=0;j<4;j++)t[j]=w[4*i-4+j];    // key boxes: place(id, 0, q)
      if(i%nk==0){F s[4];for(int j=0;j<4;j++)s[j]=sbox(t[(j+1)%4],id,0,q++);for(int j=0;j<4;j++)t[j]=s[j];t[0]=ad(t[0],con(rc));rc=em(rc,2);}else if(nk>6&&i%nk==4)for(int j=0;j<4;j++)t[j]=sbox(t[j],id,0,q++);
      for(int j=0;j<4;j++)w.push_back(ad(t[j],w[4*(i-nk)+j]));}return w;}
  Blk enc(const vector<F>&w,Blk s,int id){int n=w.size()/16-1;Blk o,p;for(int i=0;i<16;i++)s[i]=ad(s[i],w[i]);
    for(int r=1;r<=n;r++){for(int i=0;i<16;i++)o[i]=sbox(s[i],id,r,i);for(int i=0;i<16;i++)p[i]=o[(i+4*(i%4))%16];
      for(int i=0;i<16;i++){int c=i&12;s[i]=r==n?ad(w[16*r+i],p[i]):ad(ad(ad(ad(w[16*r+i],p[i],2),p[c+(i+1)%4],3),p[c+(i+2)%4]),p[c+(i+3)%4]);}}return s;}
  static Form sp(const F&f){Form o;for(size_t i=0;i<f.size();i++)if(f[i])o.push_back({(int)i,f[i]});return o;}
  void output(const F&f,int p){R.out.push_back(sp(f));R.outpub.push_back(p);eqs.push_back(ad(f,pub(p)));}
  // secrets that are not wires are solved from the first equations that hold them; the other equations stay, in order, as claims
  Rel done(){for(auto&f:in)R.x0.push_back(sp(f));vector<char>used(eqs.size(),0);
    for(int s=R.nw+R.npub+1;s<nv;s++){size_t p=0;while(p<eqs.size()&&(used[p]||!eqs[p][s]))p++;if(p==eqs.size())continue;used[p]=1;F e=ad(F(nv,0),eqs[p],EINV[eqs[p][s]]);
      for(size_t q=0;q<eqs.size();q++)if(q!=p&&eqs[q][s])eqs[q]=ad(eqs[q],e,eqs[q][s]);for(auto&f:in)if(f[s])f=ad(f,e,f[s]);}
    for(auto&f:in)R.x.push_back(sp(f));for(size_t q=0;q<eqs.size();q++)if(!used[q])R.lin.push_back(sp(eqs[q]));while(R.lin.size()%16)R.lin.push_back({});while(16*R.cl.size()<R.lin.size())R.cl.push_back(R.ncl++),R.mu.push_back(-1);
    for(auto*v:{&R.x,&R.lin})for(auto&f:*v)for(auto t:f)if(t.var>R.nw+R.npub){puts("unsolved secret");exit(1);}return R;}};
static Rel relS(){Bld b(1,480,496,32,32);for(int i=16;i<32;i++)b.R.secwire[i]=464+i;
  b.place=[](int id,int r,int i){return r==0?416+i:id==0?16*(r-1)+i:r>2?224+16*(r-3)+i:r==2?468+i:472;};
  vector<Bytes>z;for(int i=0;i<32;i++)z.push_back(b.sec(i));auto w=b.keys(z,0);
  for(int q=0;q<2;q++){Bld::Blk c;for(int i=0;i<16;i++)c[i]=b.con(i?0:q);c=b.enc(w,c,q);for(int i=0;i<16;i++)b.output(c[i],16*q+i);}return b.done();}
// P5 (packed): c_0 = g_0 + e_0, c_1 = g_1 + e_1, c_(2+j) = g_(2+j) + mu_j e_0 + mu_(j+1) e_1, j < 3; e = F(z), g = G(rho); z, rho are wires 1536..1599
static Rel relP5(){Bld b(2,1536,1600,80,64);for(int i=0;i<64;i++)b.R.secwire[i]=1536+i;int nx=1512;
  b.place=[&](int id,int r,int i){return r==0?1408+52*id+i:r>2?192*id+16*(r-3)+i:id==0||id==2?1344+16*id+16*(r-1)+i:nx++;};
  vector<Bytes>z[2];for(int i=0;i<64;i++)z[i/32].push_back(b.sec(i));auto w=b.keys(z[0],0),u=b.keys(z[1],1);Bld::Blk o[7];
  for(int q=0;q<7;q++){for(int i=0;i<16;i++)o[q][i]=b.con(q<2?(i?0:q):i%4||i>8?0:(q-2)>>i/4&1);o[q]=b.enc(q<2?w:u,o[q],q);}
  for(int j=0;j<5;j++)for(int g=0;g<3;g++){if(j<2&&g==2-j)continue;for(int i=0;i<16;i++)b.R.lin.push_back(b.sp(g?o[g-1][i]:b.ad(o[2+j][i],b.pub(16*j+i))));b.R.cl.push_back(j);b.R.mu.push_back(g&&j>1?j+g-3:-1);}
  b.R.ncl=5;b.R.nmu=4;return b.done();}
// P4 (Section S1 in aes-proof-signature-hiding; not run here): as P5 with AES-128 under rho (16 bytes), four blocks offset by the public d = q_64..79, two mu rows; z, rho are wires 1088..1135
static Rel relP4(){Bld b(3,1088,1136,80,48);for(int i=0;i<48;i++)b.R.secwire[i]=1088+i;int nx=1052;
  b.place=[&](int id,int r,int i){return r==0?960+52*id+i:r>2?(id<2?192*id:128+128*id)+16*(r-3)+i:id==0||id==2?896+16*id+16*(r-1)+i:nx++;};
  vector<Bytes>z[2];for(int i=0;i<48;i++)z[i/32].push_back(b.sec(i));auto w=b.keys(z[0],0),u=b.keys(z[1],1);Bld::Blk o[6];
  for(int q=0;q<6;q++){for(int i=0;i<16;i++)o[q][i]=q<2?b.con(i?0:q):b.ad(b.pub(64+i),b.con(i%4||i>4?0:(q-2)>>i/4&1));o[q]=b.enc(q<2?w:u,o[q],q);}
  for(int j=0;j<4;j++)for(int g=0;g<3;g++){if(j<2&&g==2-j)continue;for(int i=0;i<16;i++)b.R.lin.push_back(b.sp(g?o[g-1][i]:b.ad(o[2+j][i],b.pub(16*j+i))));b.R.cl.push_back(j);b.R.mu.push_back(g&&j>1?j+g-3:-1);}
  b.R.ncl=4;b.R.nmu=3;return b.done();}
static void keygen(const Rel&S,const D&seed,const D&net,u64 idx,D&z,D&zc,u8*pk){K b[8]={net.w[0],net.w[1],net.w[2],net.w[3],1,idx};z=h(adr(T_KEY,0,0,0),seed,b);zc=h(adr(T_KEY,0,1,0),seed,b);Bytes v(S.nw);S.wit((u8*)&z,pk,&v[0],1);}
// SignS: everything secret-dependent, pk included, comes from the seed (sign() is the inner step)
static bool SignS(const Rel&S,const Par&P,const D&seed,const D&net,u64 idx,const D&bid,const u8*m,const D&req,const D&noise,Bytes&sig){D z,zc;u8 q[32];keygen(S,seed,net,idx,z,zc,q);return sign(S,P,P.gid(S,net),bid,zc,(u8*)&z,q,m,req,noise,sig);}
