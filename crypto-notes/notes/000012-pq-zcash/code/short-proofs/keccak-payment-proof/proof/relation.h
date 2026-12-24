// scalar verifier, with its own text of the constraints and the cell layout of statement.h; reads (x, own context: table, td, nat, par, code id; buffer)
typedef std::vector<std::pair<int,K>> Fm;struct Eq{Fm A,B,L;};
static Fm operator+(Fm a,const Fm&b){a.insert(a.end(),b.begin(),b.end());return a;}
static void relV(const Pub&x,K gm,const K*al,std::vector<Eq>&E){E.assign(640,Eq());std::vector<int> fr;for(int i=448;i<512;i++)fr.push_back(i);for(int g:{0,1,2,3,4,5,8,9})for(int i=VB+(g==2);i<64;i++)fr.push_back(64*g+i);size_t k=0;
 auto B=[](int t){return Fm{{t,one}};};Fm I=B(-1),O;auto C=[](int c){return Fm{{4000+c,one}};};auto D=[&](int c,int q){return Fm{{4000+mp[c][q],one},{4000+mp[c][q+1],gm}};};auto H=[&](int c,int q){return Fm{{4000+OC(c,q),one},{4000+OC(c,q+1),gm}};};
 auto Y=[&](int c){return Fm{{4000+c,one},{4001+c,gm}};};auto P=[&](const K*p){return Fm{{-1,p[0]^mul(p[1],gm)}};};auto W=[](int t,int n,int s){Fm f;for(int i=0;i<n;i++)f.push_back({t+i,XP[s+i]});return f;};auto S=[](int t,int n){Fm f;for(int i=0;i<n;i++)f.push_back({t+i,one});return f;};
 auto q=[&](Fm a,Fm b,Fm l=Fm()){E[fr.at(k++)]={a,b,l};};auto lin=[&](Fm l){q(O,O,l);};Fm t=B(57),ck=B(121);int nc=8*NCO;
 for(int l=0;l<2;l++){int c=12*l,s=1024+64*l,g=52+64*l,v=1280+256*l;Fm side=B(s+28),src=B(s+29),cur=B(s+30),f=B(s+31),sp=B(g),ee=B(g+1),md=B(g+2),qm=B(g+6),re=l?sp+ck:sp,y=Y(cY+4*l),m=Y(cY+4*l+2),meta=D(c+10,2),val=C(mp[c+1][6]),amt=W(64*(28+l),VB,0),ev=W(64*l,VB,0)+W(64*(4+l),VB,0);
  for(int i=0;i<7;i++)for(int d=0;d<5;d++)q(d<4?B(s+4*i+d):S(s+4*i,4)+I,D(c+3+i,2*d)+H(c+2+i,0));
  q(side+I,D(c+2,0)+y);q(side,D(c+2,2)+y);q(side+I,D(c+2,4)+m);q(side,D(c+2,6)+m);
  q(src+I,y+H(c+1,0));q(src+I,m+meta);q(f,y+H(c+10,2));q(f+src,y+H(c+11,2));q(src,cur,f);q(cur+I,re,ee);
  q(ee,C(OC(c+11,1))+Fm{{-1,x.bk[l]}}+W(s+32,32,0));q(re+I,meta+P(l?x.fr[0]:x.b));q(sp,D(c,2)+D(26,2));
  q(re,C(mp[c+10][2])+Fm{{g+2,XP[63]}}+amt+W(64*(18+l),64,64));q(src,C(cY+4*l+2)+W(896+64*l,64,64));q(md,val);q(md,D(c+1,2)+P(x.nat));q(sp,md,qm);q(sp+qm,val+ev+amt+W(64*(30+l),VB+1,0));q(qm,ev+amt);lin(B(64*(30+l)));
  Fm a1,a2,a3;for(int i=0;i<nc;i++){K z=mul(al[i],al[i]);a1.push_back({v+i,al[i]});a2.push_back({v+i,z});a3.push_back({v+i,mul(z,al[i])});}q(a1,a2,a3);
  lin(S(832+32*l,32)+re);lin(S(v,nc/2)+cur+I);lin(S(v+nc/2,nc/2)+cur);Fm z=C(mp[c+10][8])+Fm{{-1,tg(4)}};for(auto&r:re)z.push_back({r.first,tg(4)^tg(1,x.j)});lin(z);
  q(B(g+7),C(mp[26][2]),C(mp[24+l][7]));q(B(g+7),C(mp[26][3]),C(mp[24+l][9]));
  for(int p=0;p<32;p++){Fm b=H(c+9,0);for(int i=0;i<nc;i++)b.push_back({v+i,tb(p,i,0)^mul(tb(p,i,1),gm)});E[384+32*l+p]={B(832+32*l+p),b,O};}}
 for(int i=0;i<4;i++){int c=i<2?12*i+1:22+i;Fm n=B(52+64*(i&1)+(i<2?3:4)),m=n+(i<2?B(52+64*i):i==2?I:ck+I);q(n,D(c,2)+P(x.nat));q(m,D(c,2)+Y(cS));if(i<2)q(n+I,W(64*i,VB,0)),q(m+I,W(256+64*i,VB,0));else q(n,C(mp[c][6]),W(64*i,VB,0)),q(m,C(mp[c][6]),W(256+64*i,VB,0));if(i!=2)q(m,n);else lin(n+I);}
 q(t+I,H(26,0)+P(x.rk));q(t,H(26,0)+P(x.td));q(t+I,H(10,0)+P(x.fr[0]));q(t+I,H(24,0)+P(x.x[0]));q(t+I,Fm{{-1,tg(x.fee)}}+W(768,VB,0));q(t+I,B(704+VB-1));q(t+I,x.nb?B(52)+I:O);
 q(ck,H(25,0)+P(x.fr[1]));q(ck,H(22,2)+P(x.x[1]));q(ck,D(25,2)+P(x.fr[0]));q(ck+t+I,H(22,0)+P(x.fr[1]));q(ck+t+I,H(25,0)+P(x.x[1]));q(ck,B(116));q(ck,t);lin(C(mp[25][8])+Fm{{-1,tg(2)},{121,tg(2)^tg(4)}});
 auto w=[&](int a,int i){return i<0||i>=VB?O:B(64*a+i);};auto sm=[&](int a,int c,int i){return w(a,i)+w(a+1,i)+w(c,i-1);};auto maj=[&](int n,Fm a,Fm b,Fm ci,Fm co){E[n]={a+ci,b+ci,ci+co};};
 auto k2=[&](int i){return sm(0,8,i)+sm(2,9,i)+w(12,i);};auto k4=[&](int i){return sm(4,10,i)+w(6,i)+w(7,i);};lin(k2(0));lin(k4(0));
 for(int i=0;i<=VB;i++){maj(128+i,x.sg?sm(0,8,i):sm(2,9,i),w(12,i),k2(i),k2(i+1));if(i==VB)break;maj(i,w(0,i),w(1,i),w(8,i-1),w(8,i));maj(64+i,w(2,i),w(3,i),w(9,i-1),w(9,i));maj(192+i,w(4,i),w(5,i),w(10,i-1),w(10,i));
  maj(256+i,w(6,i),w(7,i),k4(i),k4(i+1));Fm cp=x.cap>>i&1?I:O;maj(320+i,cp,w(2,i)+cp+w(11,i-1),w(11,i-1),w(11,i));for(int l=0;l<2;l++)maj(512+64*l+i,w(l,i)+w(4+l,i),w(28+l,i),B(64*(30+l)+i),B(64*(30+l)+i+1));}}
#include "verifier.h"
