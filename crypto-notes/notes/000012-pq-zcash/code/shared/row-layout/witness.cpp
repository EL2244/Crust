// libwitness.so: DIR/text.wit = operation text with shadow (prover) lines, DIR/program.bin, DIR/expander.so = ls_len, ls_expand (native verifier and expander)
#include "ops.h"
#include <dlfcn.h>
#include <sstream>
#include <fstream>
enum{HV=NOPS,HB,RD,KINV,LINV,LROOT,GRIND,NX};
struct O{u32 k,j,n,a0,z,v;u64 c,d;};static vector<O>op;static vector<u32>ar,live;static vector<u64>r,e,q,x;static Prog p;static u32 G,SL,EL,nv;static vector<u8>buf;
static int(*ex)(const u8*,const u8*,const u8*,u8*,int);
static void sq(u64*y){u64 h=kmul(y[1],y[1]);y[0]=kmul(y[0],y[0])^kmul(h,1ull<<61);y[1]=h;}
static u64 kinv2(u64 a){auto s=[](u64 y,int n){while(n--)y=kmul(y,y);return y;};u64 a2=kmul(s(a,1),a),a3=kmul(s(a2,1),a),a6=kmul(s(a3,3),a3),a12=kmul(s(a6,6),a6),a15=kmul(s(a12,3),a3),a30=kmul(s(a15,15),a15),a60=kmul(s(a30,30),a30),a63=kmul(s(a60,3),a3);return s(a63,1);}
extern "C" int e_open(const char*d,u64*o){string D=d,l;if(!load(p,(D+"/program.bin").c_str()))return 0;std::ifstream in(D+"/text.wit");getline(in,l);if(sscanf(l.c_str(),"# %u %u",&G,&SL)<2)return 0;EL=SL;void*h=dlopen((D+"/expander.so").c_str(),2);if(h){*(void**)&ex=dlsym(h,"ls_expand");u32 n[2];((void(*)(u32*))dlsym(h,"ls_len"))(n);SL=n[0];EL=n[1];}
 const char*nm[]={"var","bit","cst","xor","sc","dot","gate","not","isz","tst","call","node","alu","out","-","zero","pub","fdot","bits","hv","hb","rd","kinv","linv","lroot","grind"};u32 ne=0;
 while(getline(in,l)){std::istringstream s(l.c_str()+(l[0]=='~'));string w;s>>w;u32 k=0;while(k<NX&&w!=nm[k])k++;if(k==NX||k<=BIT)return fprintf(stderr,"wit: op %s\n",w.c_str()),0;O y={k,0,0,(u32)ar.size(),0,0,0,0};u64 n,f,hh;
  if(k==CST||k==SC)s>>std::hex>>y.c>>std::dec;if(k==TST||k==OUT||k==PUB||k==LINV||k==LROOT)s>>y.j;if(k==LROOT)s>>y.c;if(k==CALL)s>>n>>f>>hh,y.c=n|f<<32|1ull<<56|hh<<63;if(k==NODE)s>>f,y.c=64|f<<32|0x19ull<<56;if(k==GRIND)s>>n>>f>>y.j>>std::hex>>y.d>>std::dec,y.c=n|f<<32|1ull<<56;if(k==RD)s>>y.j>>y.c>>y.d;if(k==HV||k==HB)y.v=nv++;
  if(k!=RD&&k!=CST)for(u32 a;s>>a;y.n++){if(a>=op.size())return fprintf(stderr,"wit: order %zu\n",op.size()),0;ar.push_back(a);}for(;y.n<(k==CALL||k==GRIND?13:k==NODE?14:k==ALU?3:0);y.n++)ar.push_back(~0u);if(k==CALL||k==NODE||k==FDOT||k==ALU)y.z=ne,ne+=8;if(k==RD&&(y.j>=G||y.d>8||y.c+y.d>72+EL))return fprintf(stderr,"wit: rd\n"),0;op.push_back(y);}
 u32 N=op.size();for(auto&a:ar)if(!~a)a=N;vector<u8>m(N+1);for(u32 i=N;i--;){if(op[i].k==HV||op[i].k==HB)m[i]=1;if(m[i])for(u32 j=0;j<op[i].n;j++)m[ar[op[i].a0+j]]=1;}for(u32 i=0;i<N;i++)if(m[i])live.push_back(i);
 q.resize(N+1);e.resize(ne);r.resize(p.nreg);x.resize(p.nvar+6);buf.resize(G*(80+EL));o[0]=G,o[1]=SL,o[2]=p.NB*p.nw;return 1;}
static std::map<u32,u64>lie;static int ug;
static int wit(const u8*in,u32 st,u64*W){for(u32 g=0;g<G;g++){const u8*s=in+g*st;u8*b=&buf[g*(80+EL)];memcpy(b,s,72);if(g&&!memcmp(s+8,s-st+8,64+SL))memcpy(b+72,b-8-EL,EL);else if(ex)ex(s+8,s+40,s+72,b+72,0);else memcpy(b+72,s+72,EL);}
 u64*r_=q.data();for(u32 i:live){O&o=op[i];u32*a=&ar[o.a0];u64 v=0,*t=&e[o.z];
#define A(j) r_[a[j]]
  switch(o.k){case HV:case HB:v=A(0);if(lie.size()&&lie.count(o.v))v^=lie[o.v];x[o.v]=v;break;case RD:memcpy(&v,&buf[o.j*(80+EL)+o.c],o.d);break;case KINV:v=kinv2(A(0));break;
  case LINV:{u64 n=kinv2(kmul(A(0),A(0)^A(1))^kmul(kmul(A(1),A(1)),1ull<<61));v=kmul(n,o.j?A(1):A(0)^A(1));break;}case LROOT:{u64 y[2]={A(0),A(1)};for(int k=o.c%128;k&&k<128;k++)sq(y);v=y[o.j];break;}
  case GRIND:{u64 k[4],m[8],z[8];for(int j=0;j<4;j++)k[j]=A(1+j);for(int j=0;j<8;j++)m[j]=A(5+j);for(;;v++){b3(k,m,A(0)^v,o.c,z);if(!(z[o.j]&o.d)!=ug)break;}break;}
  case CST:v=o.c;break;case XOR:for(u32 j=0;j<o.n;j++)v^=A(j);break;case SC:v=kmul(o.c,A(0));break;case GATE:v=kmul(A(0),A(1));break;case NOT:v=1^A(0);break;case ISZ:v=!A(0);break;case TST:v=A(0)>>o.j&1;break;case BITS:v=A(0)&1;break;
  case DOT:{__m128i s={};for(u32 j=0;j+1<o.n;j+=2)s^=cl(A(j),A(j+1));v=red(s)^(o.n&1?A(o.n-1):0);break;}
  case FDOT:{__m128i s[5]={};u32 j=0;for(;j+6<=o.n;j+=6)for(int u=0;u<9;u++)s[u/3+u%3]^=cl(A(j+u/3),A(j+3+u%3));auto y=[&](u32 u){return j+u<o.n?A(j+u):0;};v=t[0]=red(s[0]^s[3])^y(0);t[1]=red(s[1]^s[3]^s[4])^y(1);t[2]=red(s[2]^s[4])^y(2);break;}
  case CALL:case NODE:{u64 k[4],m[8],lf=o.c;for(int j=0;j<4;j++)k[j]=A(1+j);if(o.k==CALL)for(int j=0;j<8;j++)m[j]=A(5+j);else{u64 b=-(A(5)&1);for(int j=0;j<4;j++){u64 c=A(6+j),s=A(10+j),d=(c^s)&b;m[j]=c^d,m[4+j]=s^d;}}b3(k,m,A(0),lf,t);v=t[0];break;}
  case ALU:{u64 X=A(0),Y=A(1),c=A(2)&1;unsigned __int128 s=(unsigned __int128)X+Y+c;v=t[0]=s;t[1]=s>>64;t[2]=X&Y;break;}
  case OUT:{O&s=op[a[0]];v=s.k==BITS?r_[ar[s.a0]]>>o.j&1:s.k==CALL||s.k==NODE||s.k==FDOT||s.k==ALU?e[s.z+o.j]:A(0);break;}default:;}r_[i]=v;}
 int bad=eval(p,x.data(),r.data(),W);hosts(p,r.data(),W);return bad;}
extern "C" int e_ver(const u8*s,u64*,int l){if(ex)return ex(s,s+32,s+64,buf.data(),l|2);vector<u8>b(72+SL);memcpy(&b[8],s,64+SL);vector<u64>W(p.NB*p.nw);lie.clear();ug=0;return wit(b.data(),0,W.data());} // label | u | signature
// tests: m & 1 file LIEF holds (variable, xor hex) pairs; m & 4 unground; m & 8 the first listed variable pair is fitted to the first false pair of checks; m > 0 prints the false checks
extern "C" int e_wit(const u8*s,u64*W,int m){lie.clear();ug=m>>2&1;if(m&1){std::ifstream f(getenv("LIEF"));u64 a,b;while(f>>std::dec>>a>>std::hex>>b)lie[a]=b;}if(m&8){u32 v=lie.begin()->first;vector<u32>z;u64 y[2][2];for(int k=0;k<2;k++){lie[v]=k;wit(s,72+SL,W);if(!k)for(u32 i=0;i<p.nop;i++)if(p.op[i].k==ZERO&&r[p.arg[p.op[i].a0]])z.push_back(p.arg[p.op[i].a0]);y[k][0]=r[z[0]],y[k][1]=r[z[1]];}u64 a=y[1][0]^y[0][0],c=y[1][1]^y[0][1],n=kinv2(kmul(a,a^c)^kmul(kmul(c,c),1ull<<61)),i0=kmul(n,a^c),i1=kmul(n,c),l=kmul(i0,y[0][0]),h=kmul(i1,y[0][1]);lie[v]=l^kmul(h,1ull<<61);lie[v+1]=kmul(i0^i1,y[0][0]^y[0][1])^l;}
 int b=wit(s,72+SL,W);if(m){string z;for(u32 i=0;i<p.nop;i++)if(p.op[i].k==ZERO&&r[p.arg[p.op[i].a0]]&&z.find(p.nm[p.op[i].c]+" ")==string::npos)z+=p.nm[p.op[i].c]+" ";fprintf(stderr,"false checks (mode %d): %s\n",m,z.c_str());}return b;}
