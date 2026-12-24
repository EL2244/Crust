// Rank of the view of unsealed rows: ./rank 4|5|6 fmt N ht k l eta g1 g cap nz plain
#include "branch.h"
#include <random>
static std::mt19937_64 rg(1);static void rnd(void*p,int n){for(int i=0;i<n;i++)((u8*)p)[i]=rg();}
struct Fld{std::string n;int o,len;bool nonce;};
static vector<Fld>layout(const Par&P){vector<Fld>f;int o=0;auto a=[&](std::string n,int l,bool q=0){if(q&&P.plain)l=0;if(l)f.push_back({n,o,l,q});o+=l;};
  a("root",32);a("n_gamma",P.g1?3:0,1);a("R",8*P.eta*(P.d+1));a("n_tau",2,1);a("Q",48);a("n_r",2,1);for(int i=0;i<P.nz;i++)a("zc",32),a("n_zc",1,1);a("c'",16);a("eps",16*P.T);a("o",96);
  for(int i=0;i<P.kap;i++)a("col",32),a("n_col",1,1);a("V",16*(P.d+P.plain));a("n_J",3,1);a("rows",8*P.rows*P.l);a("path",32*P.cap);if(o!=P.len){fprintf(stderr,"the fields take %d bytes, the signature %d\n",o,P.len);exit(1);}return f;}
static int elim(vector<vector<K>>&M,int nc){int r=0,q=M.size();for(int c=0;c<nc&&r<q;c++){int p=r;while(p<q&&!M[p][c])p++;if(p==q)continue;M[p].swap(M[r]);K iv=kinv(M[r][c]);for(int i=r+1;i<q;i++)if(M[i][c]){K f=km(M[i][c],iv);for(size_t j=c;j<M[i].size();j++)M[i][j]^=km(f,M[r][j]);}r++;}return r;}
int main(int ac,char**av){if(ac<13){fputs("usage: rank 4|5|6 fmt N ht k l eta g1 g cap nz plain\n",stderr);return 2;}fields();int id=atoi(av[1]);Rel S=id==6?relTag():id==5?relP5b():relSb();Par P{};for(int i=0;i<11;i++)(&P.fmt)[i]=atoi(av[2+i]);P.init(S);D net{};u8 m[32];Bytes s;
   FIX=1;auto F=layout(P);int D1_=P.d+1,n=P.nr*D1_,minleaf=99,minblk=99,full=0,runs=0;
   for(int rho=-3;rho<1<<2*P.kap;rho++){RHO=rho<0?-1:rho;bool zr=0;for(int i=0;i<P.kap;i++)zr|=rho>=0&&!P.plain&&!(rho>>2*i&3);if(zr&&rho!=0&&rho!=20&&rho!=17&&rho!=5)continue;if(rho>5&&(zr||rho%7>1))continue;
    u8 sec[72]={0},pk[88]={0};K pw[11]={0};L mu[9];D sid;rnd(sec,S.nsec-8);rnd(mu,144);rnd(m,32);Bytes v(S.nw),s0;S.wit(sec,pk,&v[0],1);auto e=claims(S,&v[0],pk,mu);pw[8]=pack(pk+64);pw[9]=pack(pk+72);memcpy(pw,&e[0],16*S.ncl);for(int j=0;j<10;j++)unpack(pw[j],pk+8*j);if(S.pg>=0){Bytes a=v;a.insert(a.end(),pk,pk+88);a.push_back(1);pk[80]=ev(S.pb,&a[0]);pw[10]=IO[pk[80]];}
    auto m0=stmt(S,P.gid(S,net),pw,m,sid,mu);vector<K>c(n);rnd(&c[0],8*n);Out O;prove(S,P,m0,sid,pk,&v[0],c,s0,&O,pw,mu);
    vector<int>kind(n,0);auto ci=[&](int cell){return cell/P.k*D1_+P.l+cell%P.k;};for(int w=0;w<S.nw/8;w++)kind[ci(P.wc[w])]=3;for(int t=0;t<P.T+6;t++)kind[ci(P.pc[t])]=kind[ci(P.pc[t]+P.ps[t])]=t<P.T?1:2;
    auto dif=[&](int i,K x,vector<K>*o){c[i]^=x;prove(S,P,m0,sid,pk,&v[0],c,s,0,pw,mu);c[i]^=x;for(auto&f:F){if(f.nonce||f.n=="root"||f.n=="path")continue;int g=f.n=="eps"?1:f.n=="o"?2:0;for(int b=f.o;b<f.o+f.len;b+=8){K a,e;memcpy(&a,&s[b],8);memcpy(&e,&s0[b],8);o[g].push_back(a^e);}}};
    vector<vector<K>>M[3];int leak=0,nonlin=0;for(int i=0;i<n;i++){int g=kind[i];if(g==3)continue;vector<K>o[3],u[3];dif(i,1,o);if(g||i%7==0){K x=rg();dif(i,x,u);for(size_t j=0;j<o[g].size();j++)nonlin+=u[g][j]!=km(x,o[g][j]);}
      for(int e=1;e<3;e++)if(e!=g)for(K x:o[e])leak+=!!x;if(!g){size_t w=o[0].size();o[0].resize(w+n,0);o[0][w+i]=1;}M[g].push_back(o[g]);}
    int w=M[0][0].size()-n,r0=elim(M[0],w),r1=elim(M[1],2*P.T),r2=elim(M[2],12),ml=99,mb=99,xl=0;
    int w1=w-2*P.plain;for(int p=0;p<P.N;p++){if(std::count(O.J.begin(),O.J.end(),p))continue;vector<vector<K>>A,B;for(size_t i=r0;i<M[0].size();i++){vector<K>col(P.nr);column(P,&M[0][i][w],p,P.nr,&col[0]);A.push_back(col);col.resize(4);B.push_back(col);}int a=elim(A,P.nr);ml=std::min(ml,a);xl=std::max(xl,a);mb=std::min(mb,elim(B,4));}
    if(rho<0||zr||r0!=w1)printf("%s rho %d%s: eps %d/%d o %d/12 rest %d/%d words, cross %d nonlinear %d, fibre %zu, leaf %d-%d words, rows0-3 %d\n",av[2],rho,zr?" (has a zero, excluded)":"",r1,2*P.T,r2,r0,w1,leak,nonlin,M[0].size()-r0,ml,xl,mb);
    if(!zr){runs++;full+=r0==w1&&r1==2*P.T&&r2==12&&!leak&&!nonlin;minleaf=std::min(minleaf,ml);minblk=std::min(minblk,mb);}}
   printf("%s: full rank %d/%d runs; least unopened-leaf entropy %d bits, on rows 0-3 alone %d bits\n",av[2],full,runs,64*minleaf,64*minblk);}
