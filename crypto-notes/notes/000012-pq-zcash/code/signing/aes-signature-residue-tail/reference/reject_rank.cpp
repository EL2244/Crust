// reject_rank neg|rank rel fmt N ht k j tb r eta sh l g1 g cap nz
#include "relation.h"
static void rnd(void*p,int n){for(int i=0;i<n;i++)((u8*)p)[i]=rand()>>7;}
static int elim(Mat&M,int w){int r=0;for(int c=0;c<w&&r<(int)M.size();c++){size_t p=r;while(p<M.size()&&!M[p][c])p++;if(p==M.size())continue;M[p].swap(M[r]);vector<u32>g(M[r].size());for(size_t j=c;j<g.size();j++)g[j]=SL[M[r][j]];
  for(size_t i=r+1;i<M.size();i++)if(M[i][c]){const u16*e=SE+(SL[M[i][c]]+65535-g[c])%65535;for(size_t j=c;j<g.size();j++)M[i][j]^=e[g[j]];}r++;}return r;}
static int MODE;static Par P;
int main(int ac,char**av){if(ac<17)return fputs("usage: reject_rank neg|rank rel fmt N ht k j tb r eta sh l g1 g cap nz\n",stderr),2;fields();bool hid=av[2][0]=='2';Rel S=hid?relP5():relS();for(int i=0;i<14;i++)(&P.fmt)[i]=atoi(av[3+i]);P.init(S);D net{},zc,bid{7},req{},no{},sid,g=P.gid(S,net);alignas(8) u8 sec[64],m[32],pub[80]={0};L mu[4];K pw[10];Bytes s,s0,v(S.nw);
 rnd(sec,64);rnd(&zc,32);rnd(mu,64);rnd(m,32);if(av[1][0]=='r')memset(sec,0,16);S.wit(sec,pub,&v[0],1);if(hid){auto c=claims(S,&v[0],pub,mu);memcpy(pw,&c[0],80);for(int j=0;j<10;j++)unpack(pw[j],pub+8*j);}else for(int j=0;j<4;j++)pw[j]=pack(pub+8*j);
 auto V=[&](const Bytes&b){return verify(S,P,g,pw,m,b,mu);};auto m0=stmt(S,g,pw,m,sid,mu);int n=P.nr*P.D1;vector<u16>c(n),cf0,cf;rnd(&c[0],2*n);
 if(av[1][0]=='n'){sign(S,P,g,bid,zc,sec,pub,m,req,no,s,mu);int ok=V(s),a=0,b=0,w=0,q=0;for(size_t i=0;i<s.size();i++){u8 x=1<<rand()%8;s[i]^=x;a+=!V(s);s[i]^=x;}
  for(auto[x,len]:{std::pair<u8*,int>{m,32},{(u8*)pw,S.npub},{(u8*)&g,32},{(u8*)mu,16*S.nmu}})for(int i=0;i<len;i++)x[i]^=16,b+=!V(s),x[i]^=16,q++;for(int d:{-8,-1,1,8}){Bytes t=s;t.resize(P.len+d,0);b+=!V(t);q++;}
  int st=hid?7:2,nw=0;for(int u=0;u<S.nw;u+=st,nw++){v[u]^=1<<rand()%8;prove(S,P,m0,sid,pub,&v[0],c,9,s0,pw,mu);w+=!V(s0);S.wit(sec,pub,&v[0],0);}prove(S,P,m0,sid,pub,&v[0],c,9,s0,pw,mu);
  printf("fmt %d accept %d, true witness %d; byte flips rejected %d/%zu; m, pub, gid, mu, length %d/%d; false wires %d/%d\n",P.fmt,ok,V(s0),a,s.size(),b,q,w,nw);return 0;}
 // rank over the symbol field at fixed coins. Directions: pad coordinates, and coefficients moved with the row's elements held fixed. a_t and p_s are tested on eps and o_s alone.
 FIX=1;int o0=32+8*!!P.sh+(P.g1?3:0);vector<std::array<int,3>>F;auto fld=[&](int len,int kind,int nb){F.push_back({o0,len,kind});o0+=len+nb;};fld(8*P.rw,0,2);fld(48,0,2);for(int i=0;i<P.nz;i++)fld(32,0,1);fld(16,0,0);fld(16*(P.T+7),1,0);fld(8*P.ww-16,0,3);fld(2*P.rows*P.l,2,0);
 for(MODE=0;MODE<4;MODE++){HOOK=[](vector<u16>&a){if(MODE==1)for(auto&x:a)x=0;if(MODE==2)for(auto&x:a)x=1;if(MODE==3)for(size_t i=0;i<a.size();i++)if(i%(P.e+1)==(size_t)P.e)a[i]=i<(size_t)P.k;};   // weights as drawn; zero; equal; top weights on one row
  Out O;prove(S,P,m0,sid,pub,&v[0],c,9,s0,pw,mu,&O,&cf0);Mat M,E;int w=0,leak=0;
  auto dir=[&](int q,vector<u16>dl,int kind){auto x=c;for(size_t i=0;i<dl.size();i++)x[q*P.D1+i]^=dl[i];prove(S,P,m0,sid,pub,&v[0],x,9,s,pw,mu,0,&cf);vector<u16>r;
   for(auto f:F)for(int b=f[0];b<f[0]+f[1];b+=f[2]==2?2:8){u16 t[8];int k=f[2]==2?1:4;if(k==1)t[0]=*(u16*)&s[b]^*(u16*)&s0[b];else co({*(K*)&s[b]^*(K*)&s0[b],0},t);if((f[2]==1)==kind)r.insert(r.end(),t,t+k);else if(!kind)for(int i=0;i<k;i++)leak+=!!t[i];}
   if(kind)return E.push_back(r);w=r.size();for(int i=0;i<n;i++)r.push_back(cf[i]^cf0[i]);M.push_back(r);};
  for(int q=0;q<P.nr;q++){for(int i=q<P.rows?P.k:0;i<=(q<P.rows?P.d0:q<P.n?P.d:P.D1-1);i++){vector<u16>dl(P.D1,0);dl[i]=1;if(q<P.rows){L z[4];for(int a=0;a<P.m;a++)z[a]=P.nz_[a][i];app(P.I1,z,&dl[0]);}dir(q,dl,0);}
   for(int a=0;q<P.rows&&a<P.m;a++){int u=q*P.m+a;if(u<P.ne||u>=P.ne+P.npad)continue;for(int t=0;t<8;t++){vector<u16>dl(P.D1,0);L z[4]={};z[a]=LA[t];app(P.I1,z,&dl[0]);dir(q,dl,u<P.ne+P.T+7);}}}
  int r=elim(M,w),mb=999;for(int p=0;p<P.N;p+=97){if(std::count(O.J.begin(),O.J.end(),p))continue;Mat A;for(size_t i=r;i<M.size();i++){vector<u16>col(P.nr);column(P,&M[i][w],p,P.nr,&col[0]);A.push_back(col);}mb=std::min(mb,elim(A,P.nr));}
  printf("fmt %d weights %d: eps, o %d/%d; rest %d/%d; cross %d; unopened leaf %d bits\n",P.fmt,MODE,elim(E,8*(P.T+7)),8*(P.T+7),r,w,leak,16*mb);fflush(stdout);}}
