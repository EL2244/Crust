#ifdef ADV
#include "cheater.h"
#endif
#include "privacy.h"
// evaluates the constraints on the witness directly
static int relchk(){static K cl_[4000];static char set[4000];memset(set,0,4000);int bad=0;auto nz=[](K a){return !!(a[0]|a[1]);};for(int c=0;c<27;c++){H(w,c);for(int q=0;q<4;q++)cl_[OC(c,q)]=Ot[c][q],set[OC(c,q)]=1;}
 for(int c=0;c<27;c++)for(int q=0;q<10;q++){int k=mp[c][q];if(k<0)bad|=nz(w.in[c][q]^pubc(x,c,q));else if(set[k])bad|=nz(cl_[k]^w.in[c][q]);else cl_[k]=w.in[c][q],set[k]=1;}memcpy(cl_+cY,w.y,416);
 VK al(256);for(K&a:al)a=rk();std::vector<Eq> E;relV(x,rk(),al.data(),E);auto ev=[&](const Fm&f){K s=zero;for(auto&t:f)s^=t.first<0?t.second:t.first<4000?(((u64*)w.aux)[t.first/64]>>t.first%64&1?t.second:zero):mul(t.second,cl_[t.first-4000]);return s;};for(auto&e:E)bad|=nz(mul(ev(e.A),ev(e.B))^ev(e.L));return !bad;}
static int flips(int md){int n[2][2][2]={};for(int c=0;c<27;c++)for(int q=0;q<10;q++){mkw(w,x,mode(md));w.in[c][q]^=XP[rn()%128];int sf=0,a=go(sf),r=relchk();n[a][r][sf]++;}mkw(w,x,mode(md));printf("mode %d, honest witness satisfies constraints %d; 270 input flips: accepted and true %d, accepted and false %d, rejected and true %d, rejected and false %d (released though false %d)\n",md,relchk(),n[1][1][0]+n[1][1][1],n[1][0][0]+n[1][0][1],n[0][1][0]+n[0][1][1],n[0][0][0]+n[0][0][1],n[0][0][0]+n[1][0][0]);return 1;}
// equal nonce, statement and witness under different grinding parameters: the opened columns add up in file f
extern "C"{extern const char*lcv_dump;int lcv_solve(const char*,void*);}
static int replay(const char*f){mkw(w,x,mode(0));os[2]++;client(w,x,os);lcv_dump=f;int v=verify(x,pf,LEN);static K o[4000];int n=lcv_solve(f,o),e=0;for(int i=0;i<NC;i++)e+=!memcmp(o+i,cell+i,16);printf("verifier %d, distinct columns %d, cells recovered %d/%d, binding key %d, spend key %d\n",v,n,n<176?0:e,NC,!memcmp(o+mp[RK][0],w.in[RK],64),!memcmp(o+mp[0][0],w.in[0],64));return 1;}
// a malicious host replays one request eight times, each time altering some table columns by a vector orthogonal to the c of the first proof; the refusals locate a column that holds an input's root
static int locate(){const u8*vb=(u8*)w.aux+160;int ok=0,N=10;for(int t=0;t<N;t++){mkw(w,x,mode(0));os[2]++;client(w,x,os);K u=cB[424],v=cB[416];int lo=0;
  for(int n=128;n;n/=2){int rel=0;for(int k=0;k<2;k++){for(int j=lo;j<lo+n;j++){int o=j/8,l=j%8;put(Tb[o][0][0],l,get(Tb[o][0][0],l)^u);put(Tb[o][8][0],l,get(Tb[o][8][0],l)^v);put(eta[o],l,get(eta[o],l)^mul2(u,get(Tb[o][0][1],l),v,get(Tb[o][8][1],l)));}if(!k)rel=!!client(w,x,os);}if(rel)lo+=n;}
  ok+=(vb[lo/8]|vb[32+lo/8])>>lo%8&1;}printf("column of an input located in eight replays %d/%d\n",ok,N);return 1;}
// lists the verifier's constraints and the wiring of the calls for predicate.py. LIST=sign,spend,cap; every public word is a distinct random constant
static int list(){sscanf(getenv("LIST"),"%lu,%lu,%lu",&x.sg,&x.nb,&x.cap);for(K*p=x.b;p<x.tab;p++)*p=rk();x.fee=rn()>>(64-VB);auto pk=[](K a){printf(" %016llx%016llx",a[1],a[0]);};
 printf("bits %d fee %lu era %lu\npublic",VB,x.fee,x.j);for(K*p=x.b;p<x.tab;p++)pk(*p);printf("\ncells %d %d %d\n",cY,cS,cOUT);for(int c=0;c<27;c++){printf("call %lu",dom(c)&255);for(int q=0;q<10;q++)if(mp[c][q]<0)pk(pubc(x,c,q));else printf(" %d",mp[c][q]);puts("");}
 printf("table");for(int p=0;p<32;p++)for(int i=0;i<256;i++)pk(tb(p,i,0)),pk(tb(p,i,1));VK al(256);printf("\nupsilon");for(K&a:al)pk(a=rk());puts("");
 for(K gm:{zero,one}){std::vector<Eq> E;relV(x,gm,al.data(),E);for(auto&e:E){for(Fm*f:{&e.A,&e.B,&e.L}){for(auto&t:*f)printf(" %d",t.first),pk(t.second);printf(" |");}puts("");}}return 0;}
static int pre_tests(){
#ifdef ADV
 return adv_tests(atoi(getenv("STEP")),atoi(getenv("TRIALS")));
#endif
 if(getenv("FLIPS"))return flips(atoi(getenv("FLIPS")));if(getenv("REPLAY"))return replay(getenv("REPLAY"));if(getenv("ZK"))return zk_test(atoi(getenv("ZK")));if(getenv("TABLE"))return fp_test();if(getenv("LOCATE"))return locate();return 0;}
