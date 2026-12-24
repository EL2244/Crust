// Reads lines "fmt name verdict pk sig" (hex; net = 5, m = 7) and prints the verifier's answer
#include "relation.h"
#include <iostream>
static Bytes hx(std::string s){Bytes b;for(size_t i=0;i+1<s.size();i+=2)b.push_back(std::stoi(s.substr(i,2),0,16));return b;}
int main(){fields();Rel S=relS();std::map<int,Par>M{{FB+1,{FB+1,3328,7,8,15,5,10,6,107,5}},{FB+2,{FB+2,1024,6,8,20,5,0,9,98,5}},{5,{5,864,5,8,27,6,0,0,135,5,1}},{6,{6,4352,8,8,17,6,0,0,136,5,1}}};for(auto&p:M)p.second.init(S);   // plain sets 5, 6: suite C only
int f;std::string n,v,pk,sg;while(std::cin>>f>>n>>v>>pk>>sg){D net{5},m{7};auto k=hx(pk);auto&P=M.at(f);printf("%d %s %s -> %d\n",f,n.c_str(),v.c_str(),verify(S,P,P.gid(S,net),(K*)&k[0],(u8*)&m,hx(sg)));}}
