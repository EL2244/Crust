// program.cpp beta out : the rows of Check and Tie as a program. Writes out, out.fam (family of each row)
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
static u64 PAD(u64 t,u64 w){return w|t<<51|0x9FULL<<56;}static int mhi[9],mlo4,mK,mB[4],mbit,mn0;
struct Src{long o;u32 l;const char*s;};// o >= 0: 8 body bytes; else the lane l, or 0
static void body(vector<Src>&v,long o,long n){for(long i=0;i<n;i+=8)v.push_back({o+i,NOL,0});}static void zero(vector<Src>&v,long n,const char*f){for(long i=0;i<n;i+=8)v.push_back({-1,NOL,f});}static void outs(vector<Src>&v,int s,const char*f){for(int l=0;l<8;l++)v.push_back({-1,ol(s,l),f});}
static void cap(int s,int first){for(int l=17;l<25;l++)tie(il(s,l),NOL,first?NOL:ol(s-1,l),0,first?"cap0":"cap");hop(2,s,0,0,0);}
static vector<Ln>dig(vector<Src>v,int i,int M3){vector<Ln>m;int nb=v.size()/17+1;for(int b=0;b<nb;b++){int s=sc++;for(int l=0;l<17;l++){size_t j=17*b+l;u32 d=il(s,l),p=b?ol(s-1,l):NOL;if(j<v.size()){if(v[j].o>=0)hop(0,d,BO+v[j].o,p,8);else tie(d,v[j].l,p,0,v[j].s);m.push_back({d,p});}else if(l<16)tie(d,NOL,p,0,"fill");else{u64 c=PAD(29,(u64)(i+1)<<32);hop(0,d,BO+B_N(M3)+4*i,p,4);hop(1,d,d,NOL,c);az(vw({d,p},{},mhi[4])^E((K)c),"noncepad");}}cap(s,!b);}
 int s=sc-1;for(int k=0;k<4;k++)az(vw({ol(s,2*k)},{k<3||C_WD>56?ol(s,2*k+1):NOL},k<3?0:mlo4)^pub(PD_+4*i+k),"digest");return m;}
int main(int c,char**a){pw_init();int be=atoi(a[1]),M3=m3(be),NP=npub(M3),D=dlt(M3);long XO=16L*NP+sizeof(Ent)*64L*nb(be);BO=XO+320;pb.resize(NP);kx(0);
 auto im=[](int b){return tk(pw_img[b]);};nmap([](int i){return (K)1<<i;});for(int n:{4})mhi[n]=nmap([&](int i){return i<8*n||i>63?0:(K)1<<i;});mlo4=nmap([](int i){return i<8*C_WD-384?(K)1<<i:0;});mK=nmap(im);
 for(int j=0;j<4;j++)mB[j]=nmap([&](int i){return i/16==j?im(i%16):0;});
 mbit=nmap([](int i){return (K)(i==48);});mn0=nmap([](int i){return i>1?(K)1<<i:3*i;});
 vector<Src>v;body(v,0,B_G);body(v,B_S(be),4096);std::map<int,vector<Ln>>part;int NB=nb(be),CC=NB+10+!!XS;vector<E>om(TQ);int adv=TQ*CC;auto al=[&](int i){return Ln{il(adv+i/25,i%25)};};
 for(int q=0;q<TQ;q++){long o=BO+B_C(be,q);E row;if(XS){int s=sc++;for(int l=0;l<17;l++)if(l<SM/4+XS/8)hop(0,il(s,l),l<SM/4?o+8*l:o+C0+128*(NB-1)+8*l-2*SM,NOL,8);else tie(il(s,l),NOL,NOL,0,"saltzero");cap(s,1);}
  for(int b=0;b<NB;b++){int s=sc++;Ln y[16];for(int l=0;l<17;l++){u32 d=il(s,l),p=b||XS?ol(s-1,l):NOL;int z=l>15||XS&&!b&&l<SM/4?15:idle(b)>>4*l&15;o+=l<(b?16:C0/8)?8:0;if(z==15){tie(d,NOL,p,l==16&&b==NB-1?PAD(27,0):0,l==16&&b==NB-1?"colpad":"colzero");continue;}hop(0,d,o-8,p,8);y[l]={d,p};if(z)part[z].push_back(y[l]);
    for(int j=0;j<4;j++)if((b||4*l+j==SM||4*l+j>=SW)&&!(z>>j&1)){Wire w={3};w.k=b<<12|q<<6|4*l+j;w.map=mB[0];E x=vw(y[l],{},mB[j]);if(!b&&4*l+j==SM)x^=vw(al(2*q),{},mB[0]);row^=x*put(w);}}
   for(int a=0;a<8;a++)if(groups(b)>>a&1&&(idle(b)>>8*a&255)<255){Wire w={5};w.k=b<<9|q<<3|a;om[q]^=vw(y[2*a],y[2*a+1],mK)*put(w);}cap(s,!b&&!XS);}o+=XS;
  G.az.push_back(fz(row,1));fam+="column\n";
  for(int l=1;l<11;l++){int s=sc++;for(int i=0;i<8;i++)hop(1,il(s,i),ol(s-1,i),NOL,0),hop(0,il(s,8+i),o,NOL,8),o+=8;hop(3,il(s,0),XO+2*q,il(s,8),l-1);tie(il(s,16),NOL,NOL,PAD(28,l),"nodepad");cap(s,1);}}
 for(int q=0;q<TQ;q++)om[q]^=vw(al(2*q),al(2*q+1),mK),G.az.push_back(fz(om[q],1)),fam+="omega\n";
 for(int i=0;i<(2*TQ+24)/25*25;i++){if(i<2*TQ)hop(0,al(i).a,BO+B_W(be)+8*i,NOL,8);else tie(al(i).a,NOL,NOL,0,"advzero");if(i%25==24)hop(2,sc++,0,0,0);} // calls that only carry omega
 for(auto&[z,y]:part){int m=nmap([&](int j){return z>>j%64/16&1?(K)1<<j:0;});for(size_t i=0;i<y.size();i+=2)az(vw(y[i],i+1<y.size()?y[i+1]:Ln(),m),"idle");}
 for(int q=0;q<TQ;q++)for(int l=1;l<11;l++){int s=q*CC+CC-11+l;for(int i=0;i<8;i+=2)az(vw({ol(s-1,i),il(s,i)},{ol(s-1,i+1),il(s,i+1)},0)^pub(PB_+10*q+l-1)*vw({il(s,i),il(s,8+i)},{il(s,i+1),il(s,9+i)},0),"path");}
 long of[8]={0,B_G,B_P1,B_P2,B_P3,B_V(M3),B_Z(M3),B_N(M3)};vector<Ln>m[7];for(int i=0;i<7;i++){if(i)v.clear(),outs(v,sc-1,"chain"),body(v,of[i],i==5?16*(K0-KD):i==6?2*KY:of[i+1]-of[i]);if(i==5)zero(v,16*KD,"vzero"),body(v,of[5]+16*K0,16*D);if(i==6)zero(v,2*MU*KD,"zzero");m[i]=dig(v,i,M3);if(i)m[i].erase(m[i].begin(),m[i].begin()+8);}
 for(int q=0;q<TQ;q++)for(int i=0;i<8;i+=2){int s=q*CC+CC-1;E r=vw({ol(s,i)},{ol(s,i+1)},0);for(int d=0;d<NSEL;d++)r^=pub(PE_+NSEL*q+d)*vw(m[0][B_G/8+8*(q+d)+i],m[0][B_G/8+8*(q+d)+i+1],0);az(r,"subroot");}
 auto kw=[&](int i,long j){return vw(m[i][2*j],m[i][2*j+1],mK);};
 for(int t=0;t<5;t++){int s=sc++;for(int l=0;l<17;l++)if(l<8)tie(il(s,l),m[0][4+8*t+l].a,m[0][4+8*t+l].b,0,"tiecopy");else tie(il(s,l),NOL,NOL,l<16?0:PAD(12,0),"tiepad");cap(s,1);
  for(int k=0;k<2;k++){E x=vw({ol(s,2*k)},{ol(s,2*k+1)},k?0:mn0)^E((K)!k)^pub(t<4?PN_+2*t+k:PA_+k);if(t/2==1)az(pub(PP_)*x,"name1");else az(x,t<4?"name0":"namea");}if(t/2==1)for(int k=0;k<4;k++){E y=vw(m[0][4+8*t+2*k],m[0][5+8*t+2*k],0);az(y^pub(PP_)*y,"y1zero");}}
 {E r=kw(2,63)^pub(PY_);for(int i=0;i<NPORT;i++)r^=kw(0,2+i)*pub(PL_+i);az(r,"check1");r=kw(3,31);for(int i=0;i<316;i++)r^=kw(2,i)*pub(PX1+i);az(r,"check2a");GF_ s3[128];pw_sum3(M3,s3);r=E();for(int i=0;i<128&&i<n3(M3);i++)if(tk(s3[i]))r^=E(tk(s3[i]))*kw(4,i);for(int i=0;i<156;i++)r^=kw(3,i)*pub(PX2+i);az(r,"check2b");}
 {vector<E>x(K0),rc(192),S(23*64);for(int i=0;i<K0;i++)if(i<=TH||i>TH+KD)x[i]=kw(5,i<K0-KD?i:i-K0+KD+TH+1);for(int i=0;i<192;i++)rc[i]=pub(PRC+i);Sym<E>y;for(int u=0;u<8;u++)y.g[u]=im(u);y.run(x.data(),rc.data(),S.data());E r,q;for(int i=0;i<n3(M3);i++)r^=kw(4,i)*pub(PX3+i);for(int i=0;i<K0;i++)if(!x[i].c())r^=x[i]*pub(PAL+i);for(int i=0;i<D;i++)r^=kw(5,K0+i)*pub(PS_(M3)+i);
  for(int i=0;i<23*64;i++){E w=pub(PW_+i);if(i/64==14)q^=w;else r^=(i/64==12?w*x[63]:i/64==13?w*x[62]:w)*S[i];}if(NSY>24){E t;for(int i=0;i<64;i++)t^=pub(PW_+1536+i);fz(t);q^=t;r^=t*(y.g[1]*x[62]^y.g[2]*x[63]);}r^=q*(x[62]*x[63]);az(r,"check3");
  r=E();for(int i=0;i<KY/MU;i++){E b=vw(m[6][MU/4*(i+1)-1],{},mbit);r^=(i<K0-KD?b^kw(5,i):b)*pub(PT_+i);}for(int i=0;i<D;i++)r^=kw(5,K0+i)*pub(PU_(M3)+i);az(r,"check4");}
 {E r;for(int i=0;i<KY+MD;i++){Wire w={4};w.k=i<KY?i:YK+i-KY;r^=(i<KY?vw(m[6][i/4],{},mB[i%4]):kw(1,i-KY))*put(w);}G.az.push_back(fz(r,1));fam+="message\n";}
 G.ncall=sc;G.npub=NP;G.rec=BO+blen(be)+7&-8;G.beta=be;G.file(a[2],1);FILE*f=fopen((std::string(a[2])+".fam").c_str(),"w");fputs(fam.c_str(),f);fclose(f);
 printf("calls %d wires %ld rows %ld lane rows %ld pub %d rec %d body %ld |",sc,G.w.size(),G.az.size(),G.fx.size(),NP,G.rec,blen(be));for(auto&x:cnt)printf(" %s %d",x.first.c_str(),x.second);puts("");}
