// sign_verify rel fmt N ht k j tb r eta sh l g1 g cap nz [vector.json] : Q signatures (env, default 50): acceptance, rejection, bytes, hash calls; TIME=1 adds least times
#include "relation.h"
#include <chrono>
#include <openssl/aes.h>
static void rnd(void*p,int n){for(int i=0;i<n;i++)((u8*)p)[i]=rand()>>7;}
int main(int ac,char**av){if(ac<16)return fputs("usage: sign_verify rel fmt N ht k j tb r eta sh l g1 g cap nz [vector.json]\n",stderr),2;fields();Rel S=atoi(av[1])==2?relP5():atoi(av[1])==3?relP4():relS();bool hid=S.id>1,p4=S.id==3;size_t nz=0;for(auto&f:S.x)nz+=f.size();for(auto&f:S.lin)nz+=f.size();
static Par P;for(int i=0;i<14;i++)(&P.fmt)[i]=atoi(av[2+i]);P.init(S);
D net{},zc,bid{7},req{},no{},hs;alignas(8) u8 sec[64],m[32]={0},pub[80];L mu[6];K pw[10];D g=P.gid(S,net);Bytes s,v(S.nw);double ts=0,tv=0;int ok=0,aes=0,rej=0,nrej=0;u64 h1=0,hv=0,kv=0;int q=getenv("Q")?atoi(getenv("Q")):50;if(q<1)return fputs("Q: at least 1\n",stderr),2;
for(int i=0;i<q;i++){rnd(sec,64);rnd(&zc,32);rnd(mu,96);rnd(&hs,32);rnd(m,32);{static Rel S0=relS();D z;keygen(S0,hs,net,0,z,zc,pub);memcpy(sec,&z,32);}memset(pub,0,80);if(p4)rnd(pub+64,16);S.wit(sec,pub,&v[0],1);
 if(hid){auto c=claims(S,&v[0],pub,mu);pw[8]=pack(pub+64);pw[9]=pack(pub+72);memcpy(pw,&c[0],16*S.ncl);for(int j=0;j<10;j++)unpack(pw[j],pub+8*j);AES_KEY a,b;AES_set_encrypt_key(sec,256,&a);AES_set_encrypt_key(sec+32,p4?128:256,&b);L e[7];for(int t=0;t<7;t++){u8 x[16]={0},y[16];if(t<2)x[0]=t;else x[0]=(t-2)&1,x[4]=(t-2)>>1&1,x[8]=(t-2)>>2;if(p4&&t>1)for(int j=0;j<16;j++)x[j]^=pub[64+j];AES_encrypt(x,y,t<2?&a:&b);e[t]={pack(y),pack(y+8)};}bool o=1;for(int j=0;j<S.ncl;j++)o&=c[j]==e[2+j]+(j<2?e[j]:mu[j-2]*e[0]+mu[j-1]*e[1]);aes+=o;}
 else{for(int j=0;j<4;j++)pw[j]=pack(pub+8*j);AES_KEY a;AES_set_encrypt_key(sec,256,&a);u8 x[16]={0},y[32];AES_encrypt(x,y,&a);x[0]=1;AES_encrypt(x,y+16,&a);aes+=!memcmp(y,pub,32);}
 if(i==0&&ac>16){LOG=fopen(av[16],"w");if(!LOG)return perror(av[16]),1;fprintf(LOG,"{\n  \"rel\": %lu, \"par\": [",S.id);for(int j=0;j<14;j++)fprintf(LOG,"%d%s",(&P.fmt)[j],j<13?",":"]");lg("seed",&hs,32);lg("net",&net,32);lg("sec",sec,S.nsec);lg("zc",&zc,32);lg("bid",&bid,32);lg("req",&req,32);lg("noise",&no,32);lg("m",m,32);lg("pub",pw,S.npub);if(hid)lg("mu",mu,16*S.nmu);}
 nH=0;sign(S,P,g,bid,zc,sec,pub,m,req,no,s,mu);h1+=nH;if(LOG){lg("sig",&s[0],s.size());fputs("\n}\n",LOG);fclose(LOG);LOG=0;}
 if(getenv("TIME")){auto best=[&](int n,auto f){double b=1e9;while(n--){auto t=std::chrono::steady_clock::now();f();b=std::min(b,std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count());}return b;};ts+=best(7,[&]{sign(S,P,g,bid,zc,sec,pub,m,req,no,s,mu);});tv+=best(30,[&]{verify(S,P,g,pw,m,s,mu);});}
 nH=nK=0;ok+=verify(S,P,g,pw,m,s,mu);hv+=nH;kv+=nK;
 for(int f=0;f<20;f++){Bytes b=s;b[rand()%b.size()]^=1<<rand()%8;rej+=!verify(S,P,g,pw,m,b,mu);nrej++;}
 for(int f=0;f<(hid?3:2);f++){u8*x=f==0?m+rand()%32:f==1?(u8*)pw+rand()%S.npub:f==2?(u8*)mu+rand()%(16*S.nmu):(u8*)&hs+rand()%32;*x^=2;rej+=!verify(S,P,g,pw,m,s,mu);*x^=2;nrej++;}
 {D sid;auto m0=stmt(S,g,pw,m,sid,mu);vector<u16>c(P.nr*P.D1);rnd(&c[0],2*c.size());Bytes w=v,b;w[rand()%S.nw]^=1<<rand()%8;prove(S,P,m0,sid,pub,&w[0],c,5,b,pw,mu);rej+=!verify(S,P,g,pw,m,b,mu);nrej++;}}
printf("fmt %d ",P.fmt);printf("rel %lu boxes %zu nnz %zu N %d k %d l %d rows %d nr %d len %d ok %d/%d aes %d rejected %d/%d sign %lu calls verify %lu calls clmul %lu\n",S.id,S.order.size(),nz,P.N,P.k,P.l,P.rows,P.nr,P.len,ok,q,aes,rej,nrej,h1/q,hv/q,kv/q);if(ts)printf("sign %.2f ms verify %.3f ms\n",ts*1e3/q,tv*1e3/q);}
