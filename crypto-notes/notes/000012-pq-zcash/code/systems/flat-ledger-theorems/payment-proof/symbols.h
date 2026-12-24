// symbols.h: the symbols (23, or 50 under -DSHA2) as one formal circuit. O: type T, add(a,b), mul(a,b), one(), zero(), cst(a,u) = a * 2^u in GF(256)
// x[l][z], l < 25 lanes, 25 auxiliary; rc[j][z]; y[symbol][z]. Products have depth 2.
#include <vector>
#include <array>
#ifdef SHA2
#include "sha_symbols.h"
template<class O> struct SW_{typename O::T v; int k; static inline O*o; static inline typename O::T z; static SW_ zero(){return{z,0};} static SW_ one(){return{o->one(),1};} // k: 0 zero, 1 one, 2 else
 SW_ operator^(const SW_&b)const{return !k?b:!b.k?*this:k+b.k==2?zero():SW_{o->add(v,b.v),2};} SW_ operator*(const SW_&b)const{return !k||b.k==1?*this:!b.k||k==1?b:SW_{o->mul(v,b.v),2};}};
#endif
template<class O> struct Sym{typedef typename O::T T; typedef std::array<std::array<T,64>,25> St; O&o; Sym(O&p):o(p){}
 static constexpr int RH[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14}; static int pi(int x,int y){return y+5*((2*x+3*y)%5);} static int n(int i,int k){return i/5*5+(i+k)%5;}
 T a3(T a,T b,T c){return o.add(o.add(a,b),c);} T np(T a,T b){return o.mul(o.add(a,o.one()),b);}
 void par(const St&A,T(*C)[64]){for(int x=0;x<5;x++)for(int z=0;z<64;z++)C[x][z]=a3(a3(A[x][z],A[x+5][z],A[x+10][z]),A[x+15][z],A[x+20][z]);}
 void lin(const St&A,St&B){static T C[5][64]; par(A,C); for(int x=0;x<5;x++)for(int z=0;z<64;z++){T D=o.add(C[(x+4)%5][z],C[(x+1)%5][(z+63)&63]); for(int y=0;y<5;y++)B[pi(x,y)][(z+RH[x+5*y])&63]=o.add(A[x+5*y][z],D);}}
 void linv(const St&B,St&A){static T P[5][64],C[5][64],D[5][64]; for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<64;z++)A[x+5*y][z]=B[pi(x,y)][(z+RH[x+5*y])&63]; par(A,P); for(int x=0;x<5;x++)for(int z=0;z<64;z++)C[x][z]=a3(P[x][z],P[(x+2)%5][z],P[(x+3)%5][z]);
  for(int i=0;i<6;i++){for(int x=0;x<5;x++)for(int z=0;z<64;z++)D[x][z]=a3(C[x][z],C[(x+80-(1<<i))%5][z],C[(x+(1<<i))%5][(z-(1<<i))&63]); for(int x=0;x<5;x++)for(int z=0;z<64;z++)C[x][z]=D[x][z];} for(int x=0;x<5;x++)for(int z=0;z<64;z++){T t=o.add(C[x][z],P[x][z]); for(int y=0;y<25;y+=5)A[x+y][z]=o.add(A[x+y][z],t);}}
 void chi(const St&B,St&A){for(int i=0;i<25;i++)for(int z=0;z<64;z++)A[i][z]=o.add(B[i][z],np(B[n(i,1)][z],B[n(i,2)][z]));}
 T pk(const St&A,int lo,int hi,int z,int off=0){T r=o.cst(A[lo][z],(lo-off)&7); for(int l=lo+1;l<hi;l++)r=o.add(r,o.cst(A[l][z],(l-off)&7)); return r;}
 void p4(const St&A,T(*y)[64]){for(int z=0;z<64;z++){for(int g=0;g<3;g++)y[g][z]=pk(A,8*g,8*g+8,z); y[3][z]=A[24][z];}}
 void run(const T(*x)[64],const T(*rc)[64],T(*y)[64]){static St A,B,c,X; for(int l=0;l<25;l++)for(int z=0;z<64;z++)X[l][z]=A[l][z]=x[l][z]; chi(X,c); // c = chi(x)
  for(int j=0;j<3;j++){for(int z=0;z<64;z++)A[0][z]=o.add(A[0][z],rc[j][z]); lin(A,B); if(j<2)chi(B,A);} p4(B,y); static const int ob[8]={0,2,4,8,16,17,24,25}; for(int g=0;g<7;g++)for(int z=0;z<64;z++)y[15+g][z]=pk(A,ob[g],ob[g+1],z);
  for(int i=0;i<25;i++)for(int z=0;z<64;z++)B[i][z]=o.add(X[i][z],np(X[n(i,1)][z],c[n(i,2)][z])); p4(B,y+4); linv(B,A); p4(A,y+8);
  for(int k=0;k<2;k++){T s=x[25][63-k]; for(int i=0;i<25;i++)for(int z=0;z<64;z++)A[i][z]=o.mul(s,X[i][z]); for(int i=0;i<25;i++)for(int z=0;z<64;z++)B[i][z]=o.add(A[i][z],o.mul(o.add(A[n(i,1)][z],s),c[n(i,2)][z])); linv(B,A); for(int z=0;z<64;z++)y[12+k][z]=o.add(pk(A,0,8,z),k?pk(A,4,12,z,4):pk(A,8,16,z));}
  T q=o.mul(x[25][63],x[25][62]); for(int z=0;z<64;z++){y[14][z]=q; T r=o.mul(x[0][z],x[8][z]); for(int u=1;u<8;u++)r=o.add(r,o.cst(o.mul(x[u][z],x[8+u][z]),u)); y[22][z]=r;}
#ifdef SHA2
  typedef SW_<O> W; W::o=&o; W::z=o.add(o.one(),o.one()); static sh::LW<W,1> w[26]; static sh::OU<sh::LW<W,1>> t; for(int l=0;l<26;l++)for(int z=0;z<64;z++)w[l].v[z]={x[l][z],2}; sh::syms(w,t,127); for(int s=0;s<sh::NS;s++)for(int z=0;z<64;z++){W r=W::zero(); for(int u=0;u<t.n[s];u++){W a=t.y[s][u].v[z]; if(a.k)r=r^W{o.cst(a.v,u),2};} y[23+s][z]=r.v;}
#endif
 }};
