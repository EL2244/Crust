// program.cpp beta out : the rows of Check and Tie as a program. Writes out and out.fam, the family of each row
#include <stdlib.h>
#include <string.h>
#include <map>
#include <array>
#include <string>
#include <immintrin.h>
#include "program.h"
#include "words.h"
using std::vector; typedef uint32_t u32; typedef uint64_t u64;
static K tk(GF_ x){return (K)x[1]<<64|x[0];} static K km(K a,K b){K r=0;for(;b;b>>=1,a=a<<1^(a>>127)*0x87)if(b&1)r^=a;return r;}
static Prog G;static std::map<K,u32>kix;static u32 kx(K c){auto i=kix.find(c);if(i!=kix.end())return i->second;G.kc.push_back(c);return kix[c]=G.kc.size()-1;}
template<class F>static int nmap(F f){for(int i=0;i<128;i++)G.mp.push_back(f(i));return G.mp.size()/128-1;}
struct E{K k=0;vector<std::pair<u32,K>>l;vector<PT>p;E(){}E(K c):k(c){}bool c()const{return l.empty()&&p.empty();}};
static E put(Wire w){G.w.push_back(w);E e;e.l.push_back({G.w.size()-1,1});return e;}
static u32 fz(E&a,int f=0){if(!f&&!a.k&&a.p.empty()&&a.l.size()==1&&a.l[0].second==1)return a.l[0].first;Wire w={1};w.k=kx(a.k);w.x0=G.X.size();w.l0=G.L.size();w.p0=G.P.size();for(auto&t:a.l)if(t.second==1)G.X.push_back(t.first),w.nx++;else G.L.push_back({t.first,kx(t.second)}),w.nl++;for(auto&t:a.p)G.P.push_back(t),w.np++;a=put(w);return G.w.size()-1;}
static void fx(E&a){if(!a.c())fz(a);}
static E&operator^=(E&a,const E&b){a.k^=b.k;a.l.insert(a.l.end(),b.l.begin(),b.l.end());a.p.insert(a.p.end(),b.p.begin(),b.p.end());return a;}static E operator^(E a,const E&b){return a^=b;}
static E operator*(E a,E b){if(b.c())std::swap(a,b);if(a.c()){if(b.c())return km(a.k,b.k);fz(b);b.l[0].second=a.k;return b;}E r;r.p.push_back({fz(a),fz(b)});return r;}
#include "ring_symbols.h"
static std::string fam;static std::map<std::string,int>cnt;
static void az(E a,const char*s){cnt[s]++;G.az.push_back(fz(a,1));fam+=s;fam+="\n";}
struct Ln{u32 a=NOL,b=NOL;};static std::map<std::array<u32,5>,u32>vix;static E vw(Ln x,Ln y,int m){std::array<u32,5>q={x.a,x.b,y.a,y.b,(u32)m};auto i=vix.find(q);E e;if(i!=vix.end()){e.l.push_back({i->second,1});return e;}Wire w={0};w.map=m;memcpy(w.ln,&q,16);vix[q]=G.w.size();return put(w);}
static vector<E>pb;static E pub(int k){if(pb[k].c()){Wire w={2};w.k=k;pb[k]=put(w);}return pb[k];}
static int sc,fo;static long BO;static u32 il(int s,int l){return(s*25+l)*2;}static u32 ol(int s,int l){return il(s,l)+1;}
static void hop(u32 t,u32 d,u32 a,u32 b,u64 c){G.h.push_back({t,d,a,b,c});}
static void tie(u32 d,u32 a,u32 b,u64 c,const char*s){hop(1,d,a,b,c);cnt[s]++;if(fo^=1)G.fx.push_back({{d,a,NOL,NOL,b,NOL},{},c});else{Fx&f=G.fx.back();f.ln[2]=d;f.ln[3]=a;f.ln[5]=b;f.c^=(K)c<<64;}}
static u64 PAD(u64 t,u64 w){return w|t<<51|0x9FULL<<56;}static int mhi[5],mlo4,mK,mB[4],mA[2],mZ[4],mbit,mn0,mn1,m7;
struct Src{long o;u32 l;const char*s;};// o >= 0: 8 body bytes; else the lane l
static void body(vector<Src>&v,long o,long n){for(long i=0;i<n;i+=8)v.push_back({o+i,NOL,0});}static void outs(vector<Src>&v,int s,const char*f){for(int l=0;l<8;l++)v.push_back({-1,ol(s,l),f});}
static void cap(int s,int first){for(int l=17;l<25;l++)tie(il(s,l),NOL,first?NOL:ol(s-1,l),0,first?"cap0":"cap");hop(2,s,0,0,0);}
static vector<Ln>dig(vector<Src>v,int i,int M3){vector<Ln>m;int nb=v.size()/17+1;for(int b=0;b<nb;b++){int s=sc++;for(int l=0;l<17;l++){size_t j=17*b+l;u32 d=il(s,l),p=b?ol(s-1,l):NOL;if(j<v.size()){if(v[j].o>=0)hop(0,d,BO+v[j].o,p,8);else tie(d,v[j].l,p,0,v[j].s);m.push_back({d,p});}else if(l<16)tie(d,NOL,p,0,"fill");else{u64 c=PAD(29,(u64)(i+1)<<32);hop(0,d,BO+B_N(M3)+4*i,p,4);hop(1,d,d,NOL,c);az(vw({d,p},{},mhi[4])^E((K)c),"noncepad");}}cap(s,!b);}
 int s=sc-1;for(int k=0;k<4;k++)az((k<3?vw({ol(s,2*k)},{ol(s,2*k+1)},0):vw({ol(s,6)},{},mlo4))^pub(PD_+4*i+k),"digest");return m;}
int main(int c,char**a){pw_init();int be=atoi(a[1]),M3=m3(be),NP=npub(M3),D=dlt(M3);long AO=16L*NP,RO=AO+1024*(be+1),XO=RO+2L*RS*(be+1);BO=XO+320;pb.resize(NP);kx(0);
 auto im=[](int b){return tk(pw_img[b]);};nmap([](int i){return (K)1<<i;});for(int n:{2,4})mhi[n]=nmap([&](int i){return i<8*n||i>63?0:(K)1<<i;});mlo4=nmap([](int i){return i<32?(K)1<<i:0;});mK=nmap(im);
 for(int j=0;j<4;j++)mB[j]=nmap([&](int i){return i/16==j?im(i%16):0;}),mZ[j]=nmap([&](int i){return i/16%4==j?im((i<64?96:112)+i%16):0;});for(int j=0;j<2;j++)mA[j]=nmap([&](int i){return i<64?im(i):i/32==2+j?im(64+i%32):0;});
 mbit=nmap([](int i){return (K)(i==48);});mn0=nmap([](int i){return i?(K)1<<i:0;});mn1=nmap([](int i){return i<127?(K)1<<i:0;});m7=nmap([&](int i){return i<16?im(SD>7?i:112+i):0;});if(SD>7)for(int j=0;j<4;j++)mZ[j]=nmap([&](int i){return i/16==j?im(i%16):0;});
 vector<Src>v;body(v,0,B_G);vector<E>late;
 for(int q=0;q<TQ;q++){long o=BO+B_C(be,q);E row;for(int b=0;b<=be;b++){int s=sc++;for(int l=0;l<17;l++){u32 d=il(s,l),p=b?ol(s-1,l):NOL;if(l==16||!b&&l>11){tie(d,NOL,p,l==16&&b==be?PAD(27,0):0,l==16&&b==be?"colpad":"colzero");continue;}int n=!b&&l==11?C0-88:8;hop(0,d,o,p,n);o+=n;if(n<8)late.push_back(vw({d},{},mhi[n]));
    for(int j=0;j<n/2;j++)if(b||l>3){Wire w={3};w.k=64*b+4*l+j;w.src=RS*b+64*q+4*l+j;w.map=m7;row^=vw({d,p},{},mB[j])*put(w);}}cap(s,!b);}
  G.az.push_back(fz(row,1));fam+="column\n";
  for(int l=1;l<10;l++){int s=sc++;for(int i=0;i<8;i++)hop(1,il(s,i),ol(s-1,i),NOL,0),hop(0,il(s,8+i),o,NOL,8),o+=8;hop(3,il(s,0),XO+2*q,il(s,8),l-1);tie(il(s,16),NOL,NOL,PAD(28,l),"nodepad");cap(s,1);}outs(v,sc-1,"subroot");}
 for(auto&x:late)az(x,"colpart");
 for(int q=0;q<TQ;q++)for(int l=1;l<10;l++){int s=q*(be+10)+be+l;for(int i=0;i<8;i+=2)az(vw({ol(s-1,i),il(s,i)},{ol(s-1,i+1),il(s,i+1)},0)^pub(PB_+9*q+l-1)*vw({il(s,i),il(s,8+i)},{il(s,i+1),il(s,9+i)},0),"path");}
 long of[7]={0,B_G,B_P2,B_P3,B_V(M3),B_Z(M3),B_N(M3)};vector<Ln>m[6];for(int i=0;i<6;i++){if(i)v.clear(),outs(v,sc-1,"chain"),body(v,of[i],of[i+1]-of[i]);m[i]=dig(v,i,M3);if(i)m[i].erase(m[i].begin(),m[i].begin()+8);}
 auto kw=[&](int i,long j){return vw(m[i][2*j],m[i][2*j+1],mK);};
 for(int t=0;t<5;t++){int s=sc++;for(int l=0;l<17;l++)if(l<8)tie(il(s,l),m[0][4+8*t+l].a,m[0][4+8*t+l].b,0,"tiecopy");else tie(il(s,l),NOL,NOL,l<16?0:PAD(12,0),"tiepad");cap(s,1);
  for(int k=0;k<2;k++){E x=vw({ol(s,2*k)},{ol(s,2*k+1)},k?mn1:mn0)^E((K)!k)^pub(t<4?PN_+2*t+k:PA_+k);if(t/2==1)az(pub(PP_)*x,"name1");else az(x,t<4?"name0":"namea");}if(t/2==1)for(int k=0;k<4;k++){E y=vw(m[0][4+8*t+2*k],m[0][5+8*t+2*k],0);az(y^pub(PP_)*y,"y1zero");}}
 long p1=(B_P1-B_G)/16;{E r=kw(1,p1+63)^pub(PY_);for(int i=0;i<NPORT;i++)r^=kw(0,2+i)*pub(PL_+i);az(r,"check1");r=kw(2,31);for(int i=0;i<316;i++)r^=kw(1,p1+i)*pub(PX1+i);az(r,"check2a");r=kw(3,M3-1);for(int i=0;i<156;i++)r^=kw(2,i)*pub(PX2+i);az(r,"check2b");}
 {vector<E>x(K0),rc(192),S(23*64);for(int i=0;i<K0;i++)x[i]=kw(4,i);for(int i=0;i<192;i++)rc[i]=pub(PRC+i);Sym<E>y;for(int u=0;u<8;u++)y.g[u]=im(u);y.run(x.data(),rc.data(),S.data());E r,q;for(int i=0;i<n3(M3);i++)r^=kw(3,i)*pub(PX3+i);for(int i=0;i<K0;i++)r^=x[i]*pub(PAL+i);for(int i=0;i<D;i++)r^=kw(4,K0+i)*pub(PS_(M3)+i);
  for(int i=0;i<23*64;i++){E w=pub(PW_+i);if(i/64==14)q^=w;else r^=(i/64==12?w*x[63]:i/64==13?w*x[62]:w)*S[i];}r^=q*(x[62]*x[63]);az(r,"check3");
  r=E();for(int i=0;i<1792;i++){E b=vw(m[5][2*i+1],{},mbit);r^=(i<K0?b^x[i]:b)*pub(PT_+i);}for(int i=0;i<D;i++)r^=kw(4,K0+i)*pub(PU_(M3)+i);az(r,"check4");}
 {E r;for(int i=0;i<KZ;i++){E g=SD>7?vw(m[5][i/4],{},mZ[i%4]):vw(i<KK?m[1][KK+KK/2+i/4]:Ln(),m[5][i/4],mZ[i%4]);if(i<KK)g^=SD>7?vw(m[1][i],m[1][KK+i],mK):vw(m[1][i],m[1][KK+i/2],mA[i%2]);Wire w={4};w.k=i;r^=g*put(w);}G.az.push_back(fz(r,1));fam+="message\n";}
 G.ncall=sc;G.npub=NP;G.rec=BO+blen(be)+7&-8;G.beta=be;G.file(a[2],1);FILE*f=fopen((std::string(a[2])+".fam").c_str(),"w");fputs(fam.c_str(),f);fclose(f);
 printf("calls %d wires %ld rows %ld lane rows %ld pub %d rec %d body %ld |",sc,G.w.size(),G.az.size(),G.fx.size(),NP,G.rec,blen(be));for(auto&x:cnt)printf(" %s %d",x.first.c_str(),x.second);puts("");}
