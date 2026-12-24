// Tag form: ./tag fmt N ht k l eta g1 g cap nz plain [vector.json]; counts on stdout, times on stderr
#include "branch.h"
#include <chrono>
#include <openssl/aes.h>
enum{T_TGR=16,T_TGK,T_TGX};
static double now(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}
static void rnd(void*p,int n){for(int i=0;i<n;i++)((u8*)p)[i]=rand()>>7;}
int main(int ac,char**av){if(ac<12){fputs("usage: tag fmt N ht k l eta g1 g cap nz plain [vector.json]\n",stderr);return 2;}fields();Rel S=relTag();Par P{};for(int i=0;i<11;i++)(&P.fmt)[i]=atoi(av[1+i]);P.init(S);int q=100,ok=0,ok1=0,aes=0,rej=0,all=0;D net{5},zc{},bid{7},req{3},no{},m,e,r;alignas(8) u8 sec[40],s1[40],pub[88],t;L mu[7],con[7],tau[3];K zb[8]={S.id},pw[11],c[8]={0};
FMT=0;xof(adr(T_NU,1,0,0),net,zb,&con[0].a,14);D seed,np=netp(S,net,&con[0].a,14),g=P.gid(S,np);memcpy(mu,con,64);Bytes s,v(S.nw);double ts=0,tv=0;u64 h1=0,hv=0;
auto key=[&]{u64 f=FMT;FMT=0;D o=h(adr(T_TGK,0,0,0),np,c);FMT=f;return o;};
auto st=[&]{D b[2]={e,m},x=h(adr(T_TGX,0,0,0),r,b[0].w);x.w[1]&=~0ull>>1;x.w[3]|=1ull<<63;memcpy(pw,c,48);memcpy(pw+6,&x,32);pw[10]=IO[t];for(int j=0;j<3;j++)mu[4+j]=L{c[2*j],c[2*j+1]}+tau[j];};
auto V=[&](const Bytes&b){st();return key()==e&&verify(S,P,g,pw,(u8*)&m,b,mu);};auto up=[&]{for(int j=0;j<11;j++)unpack(pw[j],pub+8*j);};
auto img=[&](u8*y){u8 z[88]={0};S.wit(y,z,&v[0],1);return claims(S,&v[0],z,mu);};
for(int i=0;i<q;i++){memset(sec,0,40);memset(s1,0,40);rnd(sec,32);rnd(s1,32);rnd(&seed,32);branchkey(S,seed,np,0,sec,zc);rnd(&m,32);memcpy(tau,con+4,48);nH=0;auto cc=img(sec);memcpy(c,&cc[0],48);e=key();D b[2]={m,{}};r=h(adr(T_TGR,0,0,0),zc,b[0].w);t=0;st();up();S.wit(sec,pub,&v[0],1);{Bytes a=v;a.insert(a.end(),pub,pub+88);a.push_back(1);t=ev(S.pb,&a[0]);}st();nH--;up();
 {AES_KEY a;AES_set_encrypt_key(sec,256,&a);u8 G[80],y[32];L E[5];for(int j=0;j<5;j++){u8 x[16]={0};x[0]=j&1;x[4]=j>>1&1;x[8]=j>>2;AES_encrypt(x,G+16*j,&a);E[j]={pack(G+16*j),pack(G+16*j+8)};}AES_set_encrypt_key(G,256,&a);AES_encrypt(pub+48,y,&a);AES_encrypt(pub+64,y+16,&a);bool o=(y[0]^y[16])==t;for(int j=0;j<3;j++)o&=cc[j]==E[2+j]+mu[j]*E[0]+mu[j+1]*E[1];aes+=o;}
 if(!i&&ac>12){if(!(LOG=fopen(av[12],"w"))){perror(av[12]);return 1;}fprintf(LOG,"{\n  \"rel\": 6, \"par\": [");for(int j=0;j<11;j++)fprintf(LOG,"%d%s",(&P.fmt)[j],j<10?",":"]");lg("net",&net,32);lg("netp",&np,32);lg("seed",&seed,32);lg("sec",sec,40);lg("zc",&zc,32);lg("bid",&bid,32);lg("req",&req,32);lg("noise",&no,32);lg("m",&m,32);lg("mu",mu,64);lg("tau",tau,48);lg("e",&e,32);lg("r",&r,32);lg("t",&t,1);lg("pub",pw,88);}
 double a=now();sign(S,P,g,bid,zc,sec,pub,(u8*)&m,req,no,s,mu);ts+=now()-a;h1+=nH;if(LOG){lg("sig",&s[0],s.size());fputs("\n}\n",LOG);fclose(LOG);LOG=0;}nH=0;a=now();ok+=V(s);tv+=now()-a;hv+=nH;
 for(int f=0;f<20;f++){Bytes b=s;b[rand()%b.size()]^=1<<rand()%8;rej+=!V(b);all++;}for(u8*x:{(u8*)&m+rand()%32,(u8*)c+rand()%48,(u8*)&r+rand()%32,(u8*)&e+rand()%32,&t}){*x^=2;rej+=!V(s);*x^=2;all++;}
 for(int f=0;f<4;f++){if(f>1)t^=1+i;st();up();D sid;auto m0=stmt(S,g,pw,(u8*)&m,sid,mu);vector<K>cf(P.nr*(P.d+1));rnd(&cf[0],8*cf.size());S.wit(sec,pub,&v[0],1);Bytes w=v,b;if(f&1)w[1498]=0xc5;if(!f){int u;do u=rand()%S.nw;while(u==1499);w[u]^=1<<rand()%8;}prove(S,P,m0,sid,pub,&w[0],cf,b,0,pw,mu);rej+=!V(b);all++;if(f>1)t^=1+i;}   // false wire; b = 1; wrong t; both
 auto pl=img(s1);memcpy(tau,&pl[0],48);t^=i;st();up();s1[32]=0xc5;ok1+=sign(S,P,g,bid,zc,s1,pub,(u8*)&m,req,no,s,mu)&&V(s);}   // as in the security proof, set the public string tau to the image of a known key: the simulator's witness then passes for any tag t
printf("tag boxes %zu N %d rows %d nr %d row %d total %d ok %d/%d aes %d branch ok %d rejected %d/%d sign %lu calls verify %lu calls\n",S.order.size(),P.N,P.rows,P.nr,P.len,P.len+81,ok,q,aes,ok1,rej,all,h1/q,hv/q);fprintf(stderr,"sign %.2f ms verify %.3f ms\n",ts*1e3/q,tv*1e3/q);}
