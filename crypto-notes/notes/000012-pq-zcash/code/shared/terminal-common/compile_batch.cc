// compile_batch.cc: compiles the batch verifier (batch_verifier.h) to the byte program of the node layer.  compile-batch child out [la tagfile [k [cut [list words [calls]]]]]; calls: the program ends with idle calls on zeros, up to that number
// la = 0: the list is public (words 1, 2 = D; then the 64-bit halves of the slots). la > 0: k batches of cells, public (live, D, itemS) a cell, item V = H(D, A), A in a table of 2^la anchors (views 1..2^(la-6), filled by V). cut: live bits and list indices hidden, the list is a second table, public words = bits [j < n]. cut = s: the program of ONE batch for up to k batches, list room 128 nl cells (last argument); these words are hidden and summed over the batches by V
// -DTAGS=1: the program ends with its image (for matched tags), and lift rows are padded to 21 products instead of 12
// -DHOOKS: for control tests, the environment variable DEL deletes or weakens one numbered check (40 to 45 in this file); other builds ignore it
#ifndef TAGS
#define TAGS 0
#endif
#include "builder.h"
#include "node_verifier.h"
static u8 PRE[560]; static void b3h(u8*o,long n,const void*p,long l){if(l==496)memcpy(PRE,p,l); b3(o,n,p,l);} // preimage of the child's FD: name, net, branch, shape, digests of program and cover; then the tag block
#define b3 b3h
#include "batch_verifier.h"
#undef b3
extern "C"{
#include "blake3.h"
}
static vector<u8> O; static void vi(u64 x){for(;x>127;x>>=7)O.push_back(x|128); O.push_back(x);} static void zz(long x){vi(x<0?-2*x-1:2*x);} static void raw(const void*p,long n){O.insert(O.end(),(u8*)p,(u8*)p+n);}
int main(int c,char**v){dsl_init(); vf_init(); static Fm f; if(*v[1]!=45)fm_load(&f,v[1]); nosplit=1;
#ifndef HOOKS
 DEL=-1; if(*v[1]==45)abort();
#endif
 int la=c>3?atoi(v[3]):0,kc=c>5?atoi(v[5]):1,np_,tv=0,nv=0,cut=c>6,sh=cut&&*v[6]==115,km=kc; auto pub=[]{return Wd(nw(PUB|NPUB++));};
 if(*v[1]==45){f.g=-3; np_=4; LV p; R(i,6)p.push_back(pub()); L w[6]; int n=4,h=0,m=1; sscanf(v[1],"-%d,%d,%d",&n,&h,&m); R(i,n){R(j,4)w[2+j]=in(); L y=w[2]*frob(w[3],1)*p[2+i%4]; auto o=call(1|1<<16,w); R(j,h){PV s{{y,o[j%4]}}; R(e,m-1)s.push_back({frob(o[e%4],1+e/4),w[2+(e+j)%4]}); y=dot(s);} w[0]=o[0]+y; w[1]=o[1];}} else // toy: "-" has four calls, "-n,h,m" has n calls, each with h more words that are sums of m products
 if(!la){kc=1; Vk a(f,f.sh); np_=a.G.npub; R(i,2)a.D[i]=pub(); R(i,2*f.ns)a.PS.push_back(pub()); a.run();}
 else{long n=f.ns/4; int nt=1<<la-7; int nl=n*kc/128; if(sh)kc=1,nl=atoi(v[7]); LV p,s; vector<PV> pr(nl); R(i,cut?nl:5*n*kc)p.push_back(pub()); R(y,kc){Vk a(f,f.sh); a.run(); np_=a.G.npub; if(np_!=8||la<8||la>14)abort(); s.insert(s.end(),a.S.begin(),a.S.end());} sec="lift"; u32 t[16],h[16]; fread(t,1,64,fopen(v[4],"rb")); b3c(B3IV,t,0,64,1,h); memcpy(PRE+496,t,64); tv=VW.size(); R(k,nv=2*nt+4*nl*cut)VW.push_back(Im()); if(cut&&(nl<1||nl>128))abort();
  L x,y; auto oh=[&](L x,int a,int m,LV e){R(j,m)e.push_back(sc(bit(x,a+j),(u128)1<<(1<<j)|1)+1); for(;e.size()>1;e.erase(e.begin(),e.begin()+2))e.push_back(e[0]*e[1]); return e[0];}; // X^index, times the live bit
  auto look=[&](L x,int a,int lb,L lv,LV w,int t0,PV*pr){L u=oh(x,a,7,{}),z=oh(x,a+7,lb,{lv}); R(j,w.size()){PV r{{lv,w[j]}}; R(k,pr?nl:1<<lb){L y; y.push_back({u[0].w,(u32)(t0+w.size()*k+j),1}); r.push_back({bit(z,k),y});} if(DEL!=(pr?42:41))az(r,0);} if(pr)R(k,nl)pr[k].push_back({bit(z,k),u});};
  R(i,n*kc){long r0=RW.size(); L w[6]={*(u128*)h,*(u128*)(h+4),in(),in(),in(),in()}; auto o=call(0,w,0,64,10); if(i%8==0){x=in(); if(cut)y=in();} L lv=cut?bit(x,i%8*16+15):p[5*i]; LV d{w[2],w[3],s[4*i+2],s[4*i+3]}; if(DEL!=40)R(j,2)az(o[j]+s[4*i+j]);
   if(cut)look(y,i%8*16,lg(nl),lv,d,tv+2*nt,&pr[0]); else if(DEL!=42)R(j,4)az({{lv,d[j]}},p[5*i+1+j]); look(x,i%8*16,la-7,lv,{w[4],w[5]},tv,0); long z=0; for(;r0<RW.size();r0++)z+=RW[r0].a.size(); for(;z%(TAGS?21:12);z++)RW.back().a.push_back(0),RW.back().b.push_back(0);} if(cut&&DEL!=43)R(k,nl)row(pr[k],sh?L():p[k],sh?p[k][0].w:FREE); while(c>8&&CA.size()<atol(v[8])){L w[6]; call(KD_K|1<<16,w);}} if(CL_.size())abort();
 vector<u32> fl; if(TAGS){L pk; int n=0; for(u32*p=&OPS[0],*e=p+OPS.size();p<e;p+=*p==1?4:*p==5?6:*p==6?9:5){if(*p==1&&p[2]<16){if(p[2]>4)abort(); if(n+p[2]>16)fl.push_back(fid(pk)),pk=L(),n=0; pk+=sc(Wd(p[1])+L(p[3]==FREE?0:CO[p[3]]),(u128)1<<8*n); n+=p[2];} else if(*p==1){if(p[3]!=FREE)abort(); if(WS_[p[1]]!="lift"||LOC[p[1]]==FREE)fl.push_back(fid(Wd(p[1])));} if(*p==5)R(j,2){L c=FO[p[3+j]]; fl.push_back(fid(Wd(p[1]+j)+Wd(p[1]+2+j)+c));}} if(n)fl.push_back(fid(pk)); if(DEL==44)fl.pop_back(); if(DEL==45)fl[9]=fl[8];} // the image: inputs, siblings, short inputs packed; not a cell's D', A
 map<u32,u32> vm{{0,0}}; vector<u32> uv{0}; R(k,nv)vm[tv+k]=uv.size(),uv.push_back(tv+k); map<array<u32,4>,u32> cm_; vector<array<u32,4>> ct; for(auto&x:FO)for(auto&t:x){cid(t.c); if(vm.emplace(t.v,uv.size()).second)uv.push_back(t.v);} for(auto&x:CA)if(cm_.emplace(x.ct,ct.size()).second)ct.push_back(x.ct);
 long np=0,ne=0,nh=0; for(auto&r:RW)np+=r.a.size(); for(auto&x:FO)ne+=x.size(); u32 h[16]={0x3142504bu+(cut+sh<<24),(u32)LOC.size(),NPUB,(u32)CA.size(),(u32)FO.size(),(u32)ne,(u32)RW.size(),(u32)np,(u32)uv.size(),(u32)CO.size(),(u32)ct.size(),NIN,(u32)f.g+3,(u32)np_,(u32)la,(u32)(la?km:1)}; raw(h,64); raw(f.fd,32); raw(PRE,560); raw(&ct[0],16*ct.size()); raw(&CO[0],16*CO.size());
 for(u32 x:uv){u128 m=0; R(i,128)m|=(u128)(VW[x][i]!=0)<<i; raw(&m,16); R(i,128)if(VW[x][i])raw(&VW[x][i],16);} long s0=O.size();
 long w=0; for(size_t i=1;i<FO.size();i++){vi(FO[i].size()); long p=w; int fst=1; for(long j=FO[i].size();j--;){auto&t=FO[i][j]; long d=(long)t.w-p; vi((!t.w?0:d<0?-2*d:2*d+1)<<2|!!t.v<<1|t.c!=1); if(t.v)vi(vm[t.v]); if(t.c!=1)vi(cid(t.c)); if(t.w)p=t.w; if(fst)w=p,fst=0;}} long s1=O.size();
 long pa=0,pb=0,pc=0; for(auto&r:RW){vi(r.a.size()); auto z0=[&](long x,long&p){long d=x-p; vi(!x?0:d<0?-2*d:2*d+1); if(x)p=x;}; z0(r.c,pc); R(i,r.a.size())z0(r.a[i],pa),z0(r.b[i],pb);} long s2=O.size(); w=0; for(auto&x:CA){vi(cm_[x.ct]); zz(x.s-w); w=x.s; R(g,6)zz(x.w[g]-w);} if(TAGS){vi(fl.size()); w=0; for(u32 x:fl)zz(x-w),w=x; printf("free %ld ",fl.size());} long s3=O.size();
 {vector<u8> a(O.begin()+656,O.end()); O.resize(656); long n=a.size(),l0=0; vi(n); a.resize(n+8); vector<int> hd(1<<22,-1),nx(n); auto hs=[&](long i){return (*(u64*)&a[i]<<16)*0x9E3779B97F4A7C15ul>>42;}; for(long i=0;i<=n;){long bl=0,bd=0; if(i<n)for(long j=hd[hs(i)],k=0;j>=0&&k<24;j=nx[j],k++){long l=0; while(i+l<n&&a[j+l]==a[i+l])l++; if(l>bl)bl=l,bd=i-j;} if(bl<7&&i<n)bl=1; else{vi(i-l0); raw(&a[l0],i-l0); if(i==n)break; vi(bl); vi(bd); l0=i+bl;} for(;bl--;i++)nx[i]=hd[hs(i)],hd[hs(i)]=i;}} // literals and copies
 FILE*g=fopen(v[2],"wb"); fwrite(&O[0],1,O.size(),g); fclose(g); OPS.push_back(0); g=fopen((string(v[2])+".ops").c_str(),"wb"); fwrite(&OPS[0],4,OPS.size(),g); fclose(g); // .ops: the prover's order of evaluation, read by no verifier
 R(i,LOC.size())if(LOC[i]==FREE)nh++,ST[WS_[i]][2]++; printf("calls %ld hints %ld rows %ld products %ld forms %ld entries %ld views %ld coefs %ld pub %d in %d | bytes %ld (tables %ld forms %ld rows %ld calls %ld)\n",CA.size(),nh,RW.size(),np,FO.size(),ne,uv.size(),CO.size(),NPUB,NIN,O.size(),s0,s1-s0,s2-s1,s3-s2); for(auto&x:ST)printf(" %s %ld/%ld",x.first.c_str(),x.second[0],x.second[2]); puts("");}
