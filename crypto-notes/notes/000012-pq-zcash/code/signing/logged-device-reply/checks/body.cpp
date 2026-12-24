// reads pid hm, then g m stub wire key+rk lf nd subroots m2 m3 a line (g decimal, the rest hex); prints the wire verdict and body bits
#include "short_proof.h"
#include <iostream>
static Bytes H(){std::string s;std::cin>>s;Bytes b;for(size_t i=0;i+1<s.size();i+=2)b.push_back(std::stoi(s.substr(i,2),0,16));return b;}
int main(){init();Rel R=relAes(3,7,2112);PX P(32,5,29,23,129,255);Bytes pid=H(),hm=H();P.init(R,&pid[0],&hm[0]);CX C(P);for(u32 g;std::cin>>g;){Bytes m=H(),st=H(),w=H(),k=H();Bd B;memcpy(B.key,&k[0],144);B.lf=H();B.nd=H();B.top=H();B.m2=H();B.m3=H();RX r;DeriveX(P,&m[0],g,&st[0],r);printf("%d %d\n",C(r,w),C.body(r,B));}}
