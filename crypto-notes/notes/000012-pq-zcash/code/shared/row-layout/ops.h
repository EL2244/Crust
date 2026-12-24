// Operation list, field, BLAKE3 compression and the witness program.
#pragma once
#include <vector>
#include <map>
#include <string>
#include <algorithm>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
using std::vector; using std::string; typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
enum{JT=166,JLF=167,JM=168,JK=176,JCUR=180,JOUT=184,JX=188,JY=189,JC=190,JCO=191,JAND=192,JAUX=193,ONE=168};
static inline u64 kmul(u64 a,u64 b){__m128i p=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);u64 lo=_mm_cvtsi128_si64(p),hi=_mm_extract_epi64(p,1);hi^=hi>>60^hi>>61^hi>>63;return lo^hi^hi<<1^hi<<3^hi<<4;}
static u64 kinv(u64 a){u64 r=1;for(int i=1;i<64;i++){a=kmul(a,a);r=kmul(r,a);}return r;} // a^(2^64-2); 0 -> 0
static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
static const u8 SCH[7][16]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},{2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},{3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1},{10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6},{12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4},{9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7},{11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13}};
// the block's compression: o[0..3] low half, o[4..7] high half; lf = the block's LF word (bit 56 switches the IV on)
static inline void b3(const u64*k,const u64*mw,u64 t,u64 lf,u64*o){u32 m[16],v[16],one=-(u32)(lf>>56&1);memcpy(m,mw,64);memcpy(v,k,32);for(int i=0;i<4;i++)v[8+i]=IV[i]&one;v[12]=t;v[13]=t>>32;v[14]=lf&255;v[15]=lf>>32&255;
#define RR_(x,n) ((x)>>(n)|(x)<<(32-(n)))
#define G_(a,b,c,d,x,y) v[a]+=v[b]+m[s[x]];v[d]=RR_(v[d]^v[a],16);v[c]+=v[d];v[b]=RR_(v[b]^v[c],12);v[a]+=v[b]+m[s[y]];v[d]=RR_(v[d]^v[a],8);v[c]+=v[d];v[b]=RR_(v[b]^v[c],7);
_Pragma("GCC unroll 7") for(int r=0;r<7;r++){const u8*s=SCH[r];G_(0,4,8,12,0,1)G_(1,5,9,13,2,3)G_(2,6,10,14,4,5)G_(3,7,11,15,6,7)G_(0,5,10,15,8,9)G_(1,6,11,12,10,11)G_(2,7,8,13,12,13)G_(3,4,9,14,14,15)}
 u32 w[16],*kk=(u32*)k;for(int i=0;i<8;i++)w[i]=v[i]^v[i+8],w[8+i]=v[i+8]^kk[i];memcpy(o,w,64);}
enum{VAR,BIT,CST,XOR,SC,DOT,GATE,NOT,ISZ,TST,CALL,NODE,ALU,OUT,OUTA,ZERO,PUB,FDOT,BITS,NOPS};
// call: c = LF word, a = t cv0..3 m0..7. node: c = LF word at b = 0, a = t cv0..3 b cur0..3 sib0..3. alu: a = x y cin. out: j; OUTA (of an adder): a = cin
struct Op{u32 k,j,n,a0,blk,z;u64 c;};
static const u64 SELB=0x78ull<<56;
struct Prog{u32 id,NB,nw,nvar,nop,nreg; // blocks, words a block, variables, ops, registers
 vector<Op>op;vector<u32>arg;vector<string>nm; // names of zero ops: op.c indexes nm
 vector<u32>host;}; // (position, reg, kind) kind 0 value, 1 inverse, 2 + j bit j of the argument
template<class T>static void wv(FILE*f,const vector<T>&v){u64 n=v.size();fwrite(&n,8,1,f);fwrite(v.data(),sizeof(T),n,f);}
template<class T>static int rv(FILE*f,vector<T>&v){u64 n;if(fread(&n,8,1,f)!=1||n>1<<28)return 0;v.resize(n);return fread(v.data(),sizeof(T),n,f)==n;}
static void save(const Prog&p,const char*fn){FILE*f=fopen(fn,"wb");vector<u32>h={p.id,p.NB,p.nw,p.nvar,p.nop,p.nreg};wv(f,h);wv(f,p.op);wv(f,p.arg);wv(f,p.host);vector<char>s;for(auto&x:p.nm)s.insert(s.end(),x.c_str(),x.c_str()+x.size()+1);wv(f,s);fclose(f);}
static int load(Prog&p,const char*fn){FILE*f=fopen(fn,"rb");if(!f)return 0;vector<u32>h;vector<char>s;int ok=rv(f,h)&&rv(f,p.op)&&rv(f,p.arg)&&rv(f,p.host)&&rv(f,s);fclose(f);if(!ok)return 0;p.id=h[0],p.NB=h[1],p.nw=h[2],p.nvar=h[3],p.nop=h[4],p.nreg=h[5];for(size_t i=0;i<s.size();i+=strlen(&s[i])+1)p.nm.push_back(&s[i]);return 1;}
static inline __m128i cl(u64 a,u64 b){return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);}
static inline u64 red(__m128i p){u64 lo=_mm_cvtsi128_si64(p),hi=_mm_extract_epi64(p,1);hi^=hi>>60^hi>>61^hi>>63;return lo^hi^hi<<1^hi<<3^hi<<4;}
// evaluates the ops on x, fills W (NB nw words) and r (registers); returns the number of false checks
static int eval(const Prog&p,const u64*x,u64*r,u64*W){int nb=0;u32 nw=p.nw;memset(W,0,8ul*p.NB*nw),W[ONE-JT]=1,W[ONE+5-JT]=p.id;const u32*A=p.arg.data();
 for(u32 i=0;i<p.nop;i++){const Op&o=p.op[i];const u32*a=A+o.a0;u64 v=0,*w=W+(size_t)o.blk*nw-JT;switch(o.k){
  case VAR:v=x[o.c];break;case BIT:v=x[o.c];nb+=v>1;break;case CST:v=o.c;break;case XOR:for(u32 j=0;j<o.n;j++)v^=r[a[j]];break;case SC:v=kmul(o.c,r[a[0]]);break;case GATE:v=kmul(r[a[0]],r[a[1]]);break;case NOT:v=1^r[a[0]];break;
  case DOT:{__m128i s={};for(u32 j=0;j+1<o.n;j+=2)s^=cl(r[a[j]],r[a[j+1]]);v=red(s)^(o.n&1?r[a[o.n-1]]:0);break;}case BITS:v=r[a[0]]>>o.j&1;break;
  case FDOT:{__m128i s[5]={};u32 j=0;for(;j+6<=o.n;j+=6)for(int u=0;u<9;u++)s[u/3+u%3]^=cl(r[a[j+u/3]],r[a[j+3+u%3]]);auto t=[&](u32 u){return j+u<o.n?r[a[j+u]]:0;};v=red(s[0]^s[3])^t(0);r[o.z]=red(s[1]^s[3]^s[4])^t(1);r[o.z+1]=red(s[2]^s[4])^t(2);break;}case ISZ:v=!r[a[0]];break;
  case CALL:{u64 t[8];w[JT]=r[a[0]];w[JLF]=o.c;for(int j=0;j<4;j++)w[JK+j]=r[a[1+j]];for(int j=0;j<8;j++)w[JM+j]=r[a[5+j]];b3(w+JK,w+JM,w[JT],o.c,t);memcpy(w+JOUT,t,32);if(o.c>>63)memcpy(w+JCUR,t+4,32);v=t[0];break;}
  case NODE:{u64 t[8],b=r[a[5]],m=-(b&1);w[JT]=r[a[0]];w[JLF]=o.c^kmul(b,SELB);for(int j=0;j<4;j++){u64 c=r[a[6+j]],s=r[a[10+j]],d=(c^s)&m;w[JK+j]=r[a[1+j]];w[JCUR+j]=c;w[JM+j]=c^d;w[JM+4+j]=s^d;}b3(w+JK,w+JM,w[JT],w[JLF],t);memcpy(w+JOUT,t,32);v=t[0];break;}
  case TST:case ALU:{u64 X=r[a[0]],Y=o.k==TST?1ull<<o.j:r[a[1]],c=o.k==TST?0:kmul(r[a[2]],2)>>1&1;unsigned __int128 s=(unsigned __int128)X+Y+c;w[JX]=X;w[JY]=Y;w[JC]=(u64)s^X^Y;w[JCO]=(u64)(s>>64)|c<<1;w[JAND]=X&Y;v=o.k==TST?X>>o.j&1:(u64)s;break;}
  case OUT:v=o.j<4?w[JOUT+o.j]:w[JCUR+o.j-4];break;case OUTA:v=o.j==0?w[JX]^w[JY]^w[JC]:o.j==1?w[JCO]^kmul(r[a[0]],2):w[JAND];break;
  case ZERO:nb+=!!r[a[0]];break;case PUB:W[ONE-JT+o.j]=r[a[0]];break;default:;}r[i]=v;}return nb;}
static void hosts(const Prog&p,const u64*r,u64*W){for(size_t i=0;i<p.host.size();i+=3){u32 q=p.host[i+1],k=p.host[i+2];u64 v=r[k?p.arg[p.op[q].a0]:q];W[p.host[i]]=k>1?v>>k-2&1:k?kinv(v):v;}}
