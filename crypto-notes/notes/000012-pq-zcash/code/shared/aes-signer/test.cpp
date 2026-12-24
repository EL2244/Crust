// test.cpp: ./test neg q | rank q | rank 0 relid fmt N ht k l eta g1 g cap nz plain | vec | rel | hash (suite C). FB = format base of the suite
#include "relation.h"
#include <chrono>
#include <random>
#include <openssl/evp.h>
static double now(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}
static std::mt19937_64 rg(1);static void rnd(void*p,int n){for(int i=0;i<n;i++)((u8*)p)[i]=rg();}
#ifdef WALK   // suite K
static vector<Par>SETS={Par{FB+1+6*WALK,864,5,8,27,6,0,0,135,5,1},Par{FB+3+6*WALK,4352,8,8,17,6,0,0,136,5,1},Par{FB+4,928,5,16,29,7,0,0,145,7,1}};static const char*NM[3]={"fast","short","P5"};
#else
static vector<Par>SETS={Par{FB+2,1024,6,8,20,5,0,9,98,5},Par{FB+1,3328,7,8,15,5,10,6,107,5},Par{FB+3,3072,7,16,17,6,10,2,113,7},Par{5,864,5,8,27,6,0,0,135,5,1}};static const char*NM[4]={"fast","short","P5","plain"};   // plain: suite C only
#endif
struct Fld{std::string n;int o,len;bool nonce;};
static vector<Fld>layout(const Par&P){vector<Fld>f;int o=0;auto a=[&](std::string n,int l,bool q=0){if(q&&P.plain)l=0;if(l)f.push_back({n,o,l,q});o+=l;};
  a("root",32);a("n_gamma",P.g1?3:0,1);a("R",8*P.eta*(P.d+1));a("n_tau",2,1);a("Q",48);a("n_r",2,1);for(int i=0;i<P.nz;i++)a("zc",32),a("n_zc",1,1);a("c'",16);a("eps",16*P.T);a("o",96);
  for(int i=0;i<P.kap;i++)a("col",32),a("n_col",1,1);a("V",16*(P.d+P.plain));a("n_J",3,1);a("rows",8*P.rows*P.l);a("path",32*P.cap);if(o!=P.len)puts("LAYOUT BAD");return f;}
static void ossl(const u8*z,u8*o){u8 in[32]={0};in[16]=1;auto*c=EVP_CIPHER_CTX_new();EVP_EncryptInit_ex(c,EVP_aes_256_ecb(),0,z,0);EVP_CIPHER_CTX_set_padding(c,0);int n;EVP_EncryptUpdate(c,o,&n,in,32);EVP_CIPHER_CTX_free(c);}
static int elim(vector<vector<K>>&M,int nc){int r=0,q=M.size();for(int c=0;c<nc&&r<q;c++){int p=r;while(p<q&&!M[p][c])p++;if(p==q)continue;M[p].swap(M[r]);K iv=kinv(M[r][c]);for(int i=r+1;i<q;i++)if(M[i][c]){K f=km(M[i][c],iv);for(size_t j=c;j<M[i].size();j++)M[i][j]^=km(f,M[r][j]);}r++;}return r;}
static void pk4(const u8*pk,K*w){for(int i=0;i<4;i++)w[i]=pack(pk+8*i);}
static int zeros(const Rel&S,const u8*z,const u8*pk){Bytes v(S.nw),p(pk,pk+32);S.wit(z,&p[0],&v[0],0);int n=0;for(int u:S.order)n+=!v[u];return n;}
int main(int ac,char**av){fields();Rel S=relS();std::string md=av[1];if(md=="rank"&&atoi(av[2])==2)S=relP5();if(ac>14){int id=atoi(av[3]);S=id==2?relP5():id==3?relP4():S;int*f=&SETS[0].fmt;for(int i=0;i<11;i++)f[i]=atoi(av[4+i]);NM[0]=av[4];printf("relation %d fmt ",id);}for(auto&P:SETS)P.init(S);D net{},bid{7},req{},no{},seed,z,zc;u8 pk[32],m[32];K pw[4];Bytes s;
#if FB==0
 if(md=="hash"){for(int i=0;i<50;i++){D k;K b[8],o[16];rnd(&k,32);rnd(b,64);FMT=rg()%256;u64 a=adr(rg()%10,rg()%256,rg()%256,(u32)rg()>>9);xof(a,k,b,o,16);printf("%lu ",a);for(int j=0;j<32;j++)printf("%02x",((u8*)&k)[j]);printf(" ");for(int j=0;j<64;j++)printf("%02x",((u8*)b)[j]);printf(" ");for(int j=0;j<128;j++)printf("%02x",((u8*)o)[j]);puts("");}return 0;}
#endif
 if(md=="vec"){LOG=stdout;puts("[");int n=0;for(int q=0;q<2;q++)for(int t=0;t<2;t++){auto&P=SETS[q];for(int i=0;i<32;i++){((u8*)&seed)[i]=i+64*t;((u8*)&net)[i]=t?0x80+i:0;((u8*)&bid)[i]=0xb0+i;((u8*)&req)[i]=t?0xd0+i:0;((u8*)&no)[i]=t?0xff-i:0;m[i]=0x20+i;}
   u64 idx=5*t;keygen(S,seed,net,idx,z,zc,pk);pk4(pk,pw);printf("%s{ \"set\": \"%s\", \"fmt\": %d, \"N\": %d, \"ht\": %d, \"k\": %d, \"l\": %d, \"eta\": %d, \"g1\": %d, \"g\": %d, \"cap\": %d, \"nz\": %d, \"rel\": %lu, \"index\": %lu",n++?",\n":"",NM[q],P.fmt,P.N,P.ht,P.k,P.l,P.eta,P.g1,P.g,P.cap,P.nz,S.id,idx);
   lg("seed",&seed,32);lg("net",&net,32);lg("bid",&bid,32);lg("req",&req,32);lg("noise",&no,32);lg("m",m,32);lg("z",&z,32);lg("zc",&zc,32);lg("F_z",pk,32);lg("pk",pw,32);sign(S,P,P.gid(S,net),bid,zc,(u8*)&z,pk,m,req,no,s);lg("sig",&s[0],s.size());printf("}");}puts("\n]");return 0;}
 if(md=="rel"){printf("{\"nw\":%d,\"npub\":%d,\"x\":[",S.nw,S.npub);auto pf=[&](vector<Form>&F){for(size_t u=0;u<F.size();u++){printf("%s[",u?",\n":"");for(size_t i=0;i<F[u].size();i++)printf("%s[%d,%d]",i?",":"",F[u][i].var,F[u][i].c);printf("]");}};pf(S.x);printf("],\"lin\":[");pf(S.lin);puts("]}");return 0;}
 if(md=="rank"){FIX=1;{int q=atoi(av[2]);bool hid=S.id>1;auto&P=SETS[q];auto F=layout(P);int D1_=P.d+1,n=P.nr*D1_,minleaf=99,minblk=99,full=0,runs=0;
   for(int rho=-3;rho<1<<2*P.kap;rho++){RHO=rho<0?-1:rho;bool zr=0;for(int i=0;i<P.kap;i++)zr|=rho>=0&&!P.plain&&!(rho>>2*i&3);if(zr&&rho!=0&&rho!=20&&rho!=17&&rho!=5)continue;if(hid&&rho>5&&(zr||rho%7>1))continue;
    u8 sec[64],pk[80]={0};K pw[10];L mu[8];D sid;rnd(sec,64);rnd(mu,128);rnd(m,32);Bytes v(S.nw),s0;if(S.id==3)rnd(pk+64,16);S.wit(sec,pk,&v[0],1);if(hid){auto e=claims(S,&v[0],pk,mu);pw[8]=pack(pk+64);pw[9]=pack(pk+72);memcpy(pw,&e[0],16*S.ncl);for(int j=0;j<10;j++)unpack(pw[j],pk+8*j);}else pk4(pk,pw);
    auto m0=stmt(S,P.gid(S,net),pw,m,sid,mu);vector<K>c(n);rnd(&c[0],8*n);Out O;prove(S,P,m0,sid,pk,&v[0],c,s0,&O,pw,mu);
    vector<int>kind(n,0);auto ci=[&](int cell){return cell/P.k*D1_+P.l+cell%P.k;};for(int w=0;w<S.nw/8;w++)kind[ci(P.w0+w)]=3;for(int t=0;t<P.T+6;t++)kind[ci(P.pc[t])]=kind[ci(P.pc[t]+P.ps[t])]=t<P.T?1:2;
    auto dif=[&](int i,K x,vector<K>*o){c[i]^=x;prove(S,P,m0,sid,pk,&v[0],c,s,0,pw,mu);c[i]^=x;for(auto&f:F){if(f.nonce||f.n=="root"||f.n=="path")continue;int g=f.n=="eps"?1:f.n=="o"?2:0;for(int b=f.o;b<f.o+f.len;b+=8){K a,e;memcpy(&a,&s[b],8);memcpy(&e,&s0[b],8);o[g].push_back(a^e);}}};
    vector<vector<K>>M[3];int leak=0,nonlin=0;for(int i=0;i<n;i++){int g=kind[i];if(g==3)continue;vector<K>o[3],u[3];dif(i,1,o);if(g||i%7==0){K x=rg();dif(i,x,u);for(size_t j=0;j<o[g].size();j++)nonlin+=u[g][j]!=km(x,o[g][j]);}
      for(int e=1;e<3;e++)if(e!=g)for(K x:o[e])leak+=!!x;if(!g){size_t w=o[0].size();o[0].resize(w+n,0);o[0][w+i]=1;}M[g].push_back(o[g]);}
    int w=M[0][0].size()-n,r0=elim(M[0],w),r1=elim(M[1],2*P.T),r2=elim(M[2],12),ml=99,mb=99,xl=0;
    int w1=w-2*P.plain;for(int p=0;p<P.N;p++){if(std::count(O.J.begin(),O.J.end(),p))continue;vector<vector<K>>A,B;for(size_t i=r0;i<M[0].size();i++){vector<K>col(P.nr);column(P,&M[0][i][w],p,P.nr,&col[0]);A.push_back(col);col.resize(4);B.push_back(col);}int a=elim(A,P.nr);ml=std::min(ml,a);xl=std::max(xl,a);mb=std::min(mb,elim(B,4));}
    if(rho<0||zr||r0!=w1)printf("%s rho %d%s: eps %d/%d o %d/12 rest %d/%d words, cross %d nonlinear %d, fibre %zu, leaf %d-%d words, rows0-3 %d\n",NM[q],rho,zr?" (has a zero, excluded)":"",r1,2*P.T,r2,r0,w1,leak,nonlin,M[0].size()-r0,ml,xl,mb);
    if(!zr){runs++;full+=r0==w1&&r1==2*P.T&&r2==12&&!leak&&!nonlin;minleaf=std::min(minleaf,ml);minblk=std::min(minblk,mb);}}
   printf("%s: full rank %d/%d runs; least unopened-leaf entropy %d bits, on rows 0-3 alone %d bits\n",NM[q],full,runs,64*minleaf,64*minblk);}return 0;}
 if(av[2][0]=='0'){int ok=0,zk=0,cons=0;for(int i=0;i<2000;i++){rnd(&seed,32);keygen(S,seed,net,i,z,zc,pk);u8 o[32];ossl((u8*)&z,o);ok+=!memcmp(o,pk,32);zk+=zeros(S,(u8*)&z,pk)>0;Bytes a(S.nw);S.wit((u8*)&z,pk,&a[0],0);a.insert(a.end(),pk,pk+32);a.push_back(1);bool g=1;for(int u=0;u<S.ng;u++)g&=(SB[ev(S.x[u],&a[0])]^0x63)==a[u];for(auto&f:S.lin)g&=!ev(f,&a[0]);cons+=g;}
  printf("OpenSSL match %d/2000; gates and claims hold %d/2000; keys with a zero S-box input %d\n",ok,cons,zk);}
 {int q=atoi(av[2]);auto&P=SETS[q];D g=P.gid(S,net);auto F=layout(P);int n=1000,ok=0,zk=0;vector<double>ts,tv;vector<u64>hs,hv;u64 ks=0,kv=0,pad=0;
  for(int i=0;i<n;i++){rnd(&seed,32);rnd(m,32);rnd(&no,32);keygen(S,seed,net,0,z,zc,pk);pk4(pk,pw);zk+=zeros(S,(u8*)&z,pk)>0;nH=nK=0;double t=now();sign(S,P,g,bid,zc,(u8*)&z,pk,m,req,no,s);ts.push_back(now()-t);hs.push_back(nH);ks+=nK;nH=nK=0;t=now();ok+=verify(S,P,g,pw,m,s)&&(int)s.size()==P.len;tv.push_back(now()-t);hv.push_back(nH);kv+=nK;int e=P.len;while(!s[e-1])e--;pad+=(P.len-e)/32;}
  auto st=[&](auto v,double f,const char*u,FILE*o=stdout){double a=0;for(auto x:v)a+=x;std::sort(v.begin(),v.end());fprintf(o," %s min %.3g mean %.5g median %.4g p99 %.5g max %.5g;",u,f*v[0],f*a/n,f*v[n/2],f*v[n*99/100],f*v[n-1]);};
  printf("%s len %d accept %d/%d (zero input in %d):",NM[q],P.len,ok,n,zk);st(ts,1e3,"sign ms",stderr);st(hs,1,"sign calls");st(tv,1e3,"verify ms",stderr);st(hv,1,"verify calls");printf(" clmul sign %lu verify %lu; mean pad nodes %.2f\n",ks/n,kv/n,pad/(double)n);
  int sp=0;for(int t=0;t<3;t++){D y;memset(&y,t==0?0:t==1?0xff:0,32);if(t==2)y.w[0]=1;u8 p[32],o[32];K w[4];Bytes v(S.nw);S.wit((u8*)&y,p,&v[0],1);ossl((u8*)&y,o);pk4(p,w);Bytes b;sign(S,P,g,bid,zc,(u8*)&y,p,m,req,no,b);sp+=verify(S,P,g,w,m,b)&&!memcmp(p,o,32);printf("  key %d: %d zero inputs\n",t,zeros(S,(u8*)&y,p));}printf("  special keys accepted %d/3\n",sp);
  do{rnd(m,32);sign(S,P,g,bid,zc,(u8*)&z,pk,m,req,no,s);}while(!P.plain&&(s[P.len-1]||s[P.len-9]||s[P.len-32]));   // a signature that has padding
  Bytes b;sign(S,P,g,bid,zc,(u8*)&z,pk,m,req,no,b);int det=b==s,dc=0;for(D*x:{&bid,&req,&no,&zc}){x->w[1]^=1;sign(S,P,g,bid,zc,(u8*)&z,pk,m,req,no,b);dc+=memcmp(&b[0],&s[0],32)&&verify(S,P,g,pw,m,b);x->w[1]^=1;}printf("  deterministic %d; bid, req, noise, coin key each change the root and verify %d/4\n",det,dc);
  int rj=0;for(int i=0;i<P.len;i++){b=s;b[i]^=1<<rg()%8;rj+=!verify(S,P,g,pw,m,b);}printf("  one bit flipped in each byte (padding included): rejected %d/%d\n",rj,P.len);
  int tn=0;rj=0;for(auto&f:F)if(f.nonce){u32 x=0;memcpy(&x,&s[f.o],f.len);int lim=f.len==1?255:f.len==2?500:30000;for(int i=1;i<=lim;i++){b=s;u32 y=x+i;memcpy(&b[f.o],&y,f.len);tn++;rj+=!verify(S,P,g,pw,m,b);}}printf("  other nonces (all 1-byte, next 500, next 30,000): rejected %d/%d\n",rj,tn);
  rj=0;for(int i=0;i<256;i++){m[i/8]^=1<<i%8;rj+=!verify(S,P,g,pw,m,s);m[i/8]^=1<<i%8;pw[i/64]^=1ull<<i%64;rj+=!verify(S,P,g,pw,m,s);pw[i/64]^=1ull<<i%64;g.w[i/64]^=1ull<<i%64;rj+=!verify(S,P,g,pw,m,s);g.w[i/64]^=1ull<<i%64;}printf("  each bit of m, pk, gid: rejected %d/768\n",rj);
  rj=0;for(int dl:{-32,-1,1,32,-P.len+1}){b=s;b.resize(P.len+dl,0);rj+=!verify(S,P,g,pw,m,b);}rj+=!verify(S,SETS[!q],SETS[!q].gid(S,net),pw,m,s);rj+=!verify(S,P,g,(K*)pk,m,s);b.assign(P.len,0);rj+=!verify(S,P,g,pw,m,b);
  for(auto&f:F)if(f.n=="rows"){b=s;std::swap_ranges(&b[f.o],&b[f.o+8*P.rows],&b[f.o+8*P.rows]);rj+=!verify(S,P,g,pw,m,b);}else if(f.n=="path"){b=s;std::swap_ranges(&b[f.o],&b[f.o+32],&b[f.o+32]);rj+=!verify(S,P,g,pw,m,b);}printf("  lengths, other set, unpacked pk, zeros, swapped columns, swapped nodes: rejected %d/10\n",rj);
  Bytes v(S.nw);S.wit((u8*)&z,pk,&v[0],0);vector<K>c(P.nr*(P.d+1));D sid;auto m0=stmt(S,g,pw,m,sid);rnd(&c[0],8*c.size());prove(S,P,m0,sid,pk,&v[0],c,b);int base=verify(S,P,g,pw,m,b);rj=0;
  for(int u=0;u<S.nw;u++){u8 e=1+rg()%255;v[u]^=e;prove(S,P,m0,sid,pk,&v[0],c,b);rj+=!verify(S,P,g,pw,m,b);v[u]^=e;}int r2=0,r3=0;
  for(int i=0;i<32;i++){pk[i]^=1<<rg()%8;K w[4];pk4(pk,w);m0=stmt(S,g,w,m,sid);prove(S,P,m0,sid,pk,&v[0],c,b);r2+=!verify(S,P,g,w,m,b);r3+=!sign(S,P,g,bid,zc,(u8*)&z,pk,m,req,no,b);S.wit((u8*)&z,pk,&v[0],1);}
  printf("  prove() on the true witness %d/1; each wire byte altered: rejected %d/%d; each byte of F(z) altered: rejected %d/32, sign refuses %d/32\n",base,rj,S.nw,r2,r3);}}
