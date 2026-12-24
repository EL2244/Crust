// ring_symbols.h: the 23 symbols of the record format on any ring E (operators ^, *; fx(E&) may freeze a sum). S[y][z] for y != 12, 13, 14; there S holds the part without selectors: MX = s1 S[12], M2 = s2 S[13], Q = s1 s2 (S[14] unused)
#pragma once
#include <vector>
template<class E>struct Sym{typedef std::vector<E>T; E g[8],one;
 static int rho(int i){return "\0\1>\34\33$,\6\67\24\3\n+\31\')-\17\25\b\22\2=8\16"[i];} static int pi(int i){return i/5+(2*(i%5)+i/5*3)%5*5;}
 T par(T&a){T c(320);for(int i=0;i<320;i++){for(int y=0;y<5;y++)c[i]^=a[320*y+i];fx(c[i]);}return c;}
 T L(T&a){T c=par(a),d(320),b(1600);for(int x=0;x<5;x++)for(int z=0;z<64;z++)fx(d[64*x+z]=c[(x+4)%5*64+z]^c[(x+1)%5*64+(z+63&63)]);for(int i=0;i<25;i++)for(int z=0;z<64;z++)fx(b[64*pi(i)+(z+rho(i)&63)]=a[64*i+z]^d[i%5*64+z]);return b;}
 T Li(T&b){T a(1600);for(int i=0;i<25;i++)for(int z=0;z<64;z++)a[64*i+z]=b[64*pi(i)+(z+rho(i)&63)];T c=par(a),p=c;for(int k:{1,2,4,8,16,32,128}){T q(320);for(int x=0;x<5;x++)for(int z=0;z<64;z++){E&o=q[64*x+z];o=p[64*x+z]^p[(x+4*k)%5*64+z];o^=p[(x+k)%5*64+(z-k&63)];fx(o);}p=q;}for(int i=0;i<320;i++)fx(p[i]^=c[i]);for(int i=0;i<1600;i++)fx(a[i]^=p[i%320]);return a;}
 static int nb(int i,int k){return i/320*320+(i+64*k)%320;}
 T chi(T&a){T o(1600);for(int i=0;i<1600;i++){o[i]=a[nb(i,1)]*a[nb(i,2)];o[i]^=a[i];o[i]^=a[nb(i,2)];fx(o[i]);}return o;}
 T chv(T&a){T c=chi(a),o(1600);for(int i=0;i<1600;i++){o[i]=a[nb(i,1)]*c[nb(i,2)];o[i]^=a[i];o[i]^=c[nb(i,2)];fx(o[i]);}return o;}
 void pk(E*o,T&a,int l0,int l1,int sh=0){for(int z=0;z<64;z++){E s=E();for(int l=l0;l<l1;l++)s^=g[l-sh&7]*a[64*l+z];fx(o[z]=s);}}
 void p4(E*o,T&a){for(int i=0;i<4;i++)pk(o+64*i,a,8*i,i<3?8*i+8:25);}
 void run(E*v,E*rc,E*S){T x(v+64,v+1664),a=x;for(int j=0;j<3;j++){for(int z=0;z<64;z++)fx(a[z]^=rc[64*j+z]);if(j<2){T t=L(a);a=chi(t);}}T f=L(a),c=chv(x),in=Li(c);p4(S,f);p4(S+256,c);p4(S+512,in);pk(S+832,in,4,12,4);
  for(int z=0;z<64;z++)fx(S[768+z]=S[512+z]^S[576+z]),fx(S[832+z]^=S[512+z]);int e[8]={0,2,4,8,16,17,24,25};for(int i=0;i<7;i++)pk(S+960+64*i,a,e[i],e[i+1]);T n(512);for(int i=0;i<512;i++)fx(n[i]=x[i]*x[512+i]);pk(S+1408,n,0,8);}};
