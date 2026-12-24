// sha_deletions.cpp: asks whether each family of signature constraints is needed. A run injects one fault, at a random site from a hand-picked list for that family, and a signer that holds the key re-signs above it. The verdicts come from the constraint checker, with and without the family, and from OpenSSL on the signature read out of ct.
// sha_deletions base trials part parts [forced]; trials 0: bit flips; else base has dummy inputs only, as the key is replaced. With -DFORCE -DTEST and prover.cpp linked, forced = also prove (forcing 1-4 refused; passes with the family left out)
#include "circuit.cpp"
#include "prover.h"
#include <openssl/evp.h>
#include <openssl/core_names.h>
#include <set>
static void ld(const char*b,const char*x,void*p,size_t n){std::string s=std::string(b)+x; FILE*f=fopen(s.c_str(),"rb"); if(!f||fread(p,1,n,f)!=n)DIE("file %s",s.c_str()) fclose(f);}
static int ver(const u8*pk,const u8*ctx,const u8*m,const u8*s){const char*a_="SLH-DSA-SHA2-128f"; EVP_PKEY*k=EVP_PKEY_new_raw_public_key_ex(0,a_,0,pk,32); EVP_PKEY_CTX*c=EVP_PKEY_CTX_new_from_pkey(0,k,0); EVP_SIGNATURE*a=EVP_SIGNATURE_fetch(0,a_,0); OSSL_PARAM p[2]={OSSL_PARAM_construct_octet_string("context-string",(void*)ctx,31),OSSL_PARAM_construct_end()}; int r=EVP_PKEY_verify_message_init(c,a,p)>0&&EVP_PKEY_verify(c,s,17088,m,32)==1; EVP_SIGNATURE_free(a);EVP_PKEY_CTX_free(c);EVP_PKEY_free(k); return r;}
static u32 MID[8]; static void cmp_(u32*s,const u8*b){u32 W[64],v[8]; for(int t=0;t<64;t++)W[t]=t<16?__builtin_bswap32(((u32*)b)[t]):(sh::rr(W[t-2],17)^sh::rr(W[t-2],19)^W[t-2]>>10)+W[t-7]+(sh::rr(W[t-15],7)^sh::rr(W[t-15],18)^W[t-15]>>3)+W[t-16]; memcpy(v,s,32);
 for(int t=0;t<64;t++){u32 T=v[7]+(sh::rr(v[4],6)^sh::rr(v[4],11)^sh::rr(v[4],25))+(v[6]^(v[4]&(v[5]^v[6])))+sh::KK[t]+W[t],U=(sh::rr(v[0],2)^sh::rr(v[0],13)^sh::rr(v[0],22))+((v[0]&v[1])^(v[0]&v[2])^(v[1]&v[2])); memmove(v+1,v,28); v[4]+=T; v[0]=T+U;} for(int i=0;i<8;i++)s[i]+=v[i];}
static void Th(const u8*A,int ty,u32 a,u32 b,u32 c,const u8*d,int n,u8*o){u8 m[704]={}; memcpy(m,A,9); m[9]=ty; u32 t[3]={__builtin_bswap32(a),__builtin_bswap32(b),__builtin_bswap32(c)}; memcpy(m+10,t,12); memcpy(m+22,d,n); n+=22; m[n]=0x80; int e=(n+72)/64*64; m[e-2]=8*(n+64)>>8; m[e-1]=8*(n+64); u32 s[8]; memcpy(s,MID,32); for(int i=0;i<e;i+=64)cmp_(s,m+i); for(int i=0;i<4;i++)((u32*)o)[i]=__builtin_bswap32(s[i]);}
static u8 SKS[16]={7,1}; static void wc(const u8*A,int k,int i,int d,u8*o){Th(A,5,k,i,0,SKS,16,o); for(int s=0;s<d;s++)Th(A,0,k,i,s,o,16,o);}
static void tree(const u8*A,int ty,int k,int base,int ht,int ix,u8(*n)[16],u8*au){for(int j=0;j<ht;j++){if(au)memcpy(au+16*j,n[ix>>j^1],16); for(int i=0;i<1<<(ht-j-1);i++)Th(A,ty,k,j+1,(base>>(j+1))+i,n[2*i],32,n[i]);}}
static void xm(const u8*A,int lf,u8*au,u8*rt){u8 n[8][16],e[560]; for(int k=0;k<8;k++){for(int i=0;i<35;i++)wc(A,k,i,15,e+16*i); Th(A,1,k,0,0,e,560,n[k]);} tree(A,2,0,0,3,lf,n,au); memcpy(rt,n[0],16);}
static Stm s; static Wit w; static Ports p; static u64 STR[2136]; static u32 HE=-1; static u128 HX; static int GQ=-1,GM_;
static void adr(int l,u8*A){for(int b=0;b<16;b++)A[b]=BY_(Lc(l),b);}
static void make(){u8*g=(u8*)w.sig,A[16]={21},rt[16]; fill(&s,&w,&p); for(int j=0;j<8;j++)MID[j]=WD_(Gp(0),17+2*j); xm(A,0,0,(u8*)(w.vk+2)); fill(&s,&w,&p); adr(0,A); int dg[770];
 for(int t=0;t<33;t++){int I=LN(Fi(t),0)&4095,b=I&~63; u8 n[64][16]; for(int i=0;i<64;i++){Th(A,6,A[13],0,b+i,SKS,16,n[i]); if(b+i==I)memcpy(g+16+112*t,n[i],16); Th(A,3,A[13],0,b+i,n[i],16,n[i]);} tree(A,3,A[13],b,6,I&63,n,g+32+112*t);}
 for(int l=0;l<22;l++){adr(l,A); int c=0; for(int i=0;i<35;i++){int d=dg[35*l+i]=!l?0:i<32?rt[i>>1]>>(4-4*(i&1))&15:c>>4*(34-i)&15; if(i<32)c+=15-d; wc(A,A[13],i,d,g+16*(232+38*l+i));} xm(A,A[13]&7,g+16*(232+38*l+35),rt);}
 for(int it=0;it<6;it++){fill(&s,&w,&p); int l=0,f=0; for(;l<22&&!f;l++)for(int i=0;i<35;i++){int d=15^(LN(Cp(35*l+i),9)&15); if(d!=dg[35*l+i])f=1,adr(l,A),wc(A,A[13],i,dg[35*l+i]=d,g+16*(232+38*l+i));} if(!f)return;}}
static int valid(){u64 g[2136]; for(int i=0;i<2136;i++)g[i]=p.ct[i]^STR[i]; return ver((u8*)w.vk,(u8*)s.pid,(u8*)s.m,(u8*)g);}
struct St_{int n,idle,alone,pass,fp,fd;}; static std::map<std::string,St_> RS; static int forced; static const char*SUF="";
static void trial(const char*f){make(); St_&r=RS[std::string(f)+SUF]; r.n++; std::vector<int> bad; chk(&s,&p,&bad); if(valid()){r.idle++;return;} int k=fam(f); if(bad.size()==1&&bad[0]==k)r.alone++; else{printf("  %s:",f); for(int b:bad)printf(" [%s]",CI.fam[b]); puts("");} DELF=k; r.pass+=!chk(&s,&p,0); DELF=-1;
#ifdef FORCE
 if(r.fd<forced&&bad.size()==1){static u8 st[312],ck[32],*B=(u8*)aligned_alloc(64,1<<20); for(int pt=1;pt<5;pt++){pay_prove(&s,&w,ck,st,B,pt); r.fp+=!!pay_check(&s,st,B);} pay_del(k); pay_prove(&s,&w,ck,st,B,1); r.fd+=!pay_check(&s,st,B); pay_del(-1);}
#endif
}
int main(int c,char**v){if(c<5||atoi(v[2])<0||atoi(v[3])<0||atoi(v[3])>=atoi(v[4]))return fputs("usage: sha_deletions base trials part parts [forced], with part below parts\n",stderr),2;
#ifdef FORCE
 pay_init();
#else
 circ_init();
#endif
 ld(v[1],".stm",&s,sizeof s);ld(v[1],".wit",&w,sizeof w); int N=atoi(v[2]),part=atoi(v[3]),np=atoi(v[4]),z=0; forced=c>5; srand(part+1); fill(&s,&w,&p); for(int i=0;i<2136;i++)STR[i]=p.ct[i]^w.sig[i];
 if(!N){int n=0,d=0,a=0; auto fl=[&](u8*b){u8 x=1<<rand()%8; *b^=x; fill(&s,&w,&p); std::vector<int> f; chk(&s,&p,&f); int r=std::count(f.begin(),f.end(),fam("sig root")),o=valid(); n++; d+=r==o; a+=o; *b^=x;}; printf("as given: false %d, OpenSSL %d\n",chk(&s,&p,0),valid());
  for(int i=part;i<1068;i+=np)fl((u8*)w.sig+16*i+rand()%16); for(int i=part;i<32;i+=np){fl((u8*)w.vk+i); fl((u8*)s.m+i); if(i<31)fl((u8*)s.pid+i);} return !printf("flips in signature words, key, message, context: %d, OpenSSL took %d, verdicts differ %d\n",n,a,d);}
 make(); printf("honest: false %d, OpenSSL %d\n",chk(&s,&p,0),valid());
 HEAL=[](u32 e,u128 x){return e==HE?x^HX:x;}; GATE=[](int q,u64 t)->u64{if(q!=GQ)return t; int d=__builtin_ctz(t|1<<15); if(d<4||d>12||d&1)return t; return (t&t-1)|(GM_?4:0);};
 auto R=[](int n){return rand()%n;}; std::map<int,std::vector<u32>> ce; int f0=fam("stream key"),f1=fam("sig root"); for(u32 e=0;e<CI.ne;e++){End&x=CI.E[e0[e]]; int f=CI.efam[e],top=x.h==12?x.a<2||(x.a==aF+21&&(x.i<26||x.i>27))||(x.a>=aF+15&&x.a<aF+22&&x.i==31&&x.s==1)||(x.a==aF+38&&x.i*4+x.s>118&&x.i*4+x.s<126):x.h==11&&x.a>=31; if(f>=f0&&f<f1&&!top)ce[f].push_back(e);}
 for(auto&[f,l]:ce)if(z++%np==part)for(int k=0;k<N;k++){HE=l[R(l.size())]; Pat&q=CI.xp[CI.E[e0[HE]].pat]; Piece x=q[R(q.size())]; int b=x.dst+R(x.len); if(f==fam("layer address"))b=R(2)?112+R(3):88+R(3); if(f==fam("acc link")||f==fam("acc start"))b=0; HX=(u128)1<<b; trial(CI.fam[f]); HE=-1;}
 struct{const char*f;int a,n,st,g,car;}L[]={{"schedule",16,48,1,3},{"Z",68,60,1,3},{"P Z",64,4,1,7},{"round a carry",132,60,1,3,3},{"P a carry",128,4,1,7,3},{"round T e",196,60,1,3},{"P T e",192,4,1,7},{"round a carry",260,60,1,3},{"P a carry",256,4,1,7},{"round T e",325,6,10,3},{"round a carry",328,5,10,3},{"round a carry",324,6,10,3,3},{"round a carry",333,5,10,3,3},{"P a carry",320,1,1,7,3},{"P T e",321,3,1,7},
  {"prefix",392,8,1,3},{"state",400,40,1,3},{"P out d",448,1,1,7},{"final",456,4,1,1},{"P out d",464,4,1,1},{"W copy",536,16,1,3},{"K carry",580,60,1,3,4},{"K carry",576,4,1,7,4},{"side mux",701,1,1,9},{"chain a",456,4,1,2},{"chain y",464,4,1,2},{"chain x",700,4,1,2},{"chain in",720,6,1,2},{"chain in",714,1,1,2},{"chain gate",730,1,1,18},{"chain sig",731,1,1,18},{"chain mid",732,1,1,18},{"acc sum",740,1,1,34},{"acc in",741,1,1,34},{"chain and",742,1,1,66},{"mono in",743,1,1,66},{"mono",999,1,1,66},{"readout",999,1,1,130}};
 for(auto&l:L)if(z++%np==part)for(int k=0;k<N;k++){int ch=(l.g&3)==3?k&1:l.g>>1&1,q=35*R(21)+R(32); FS.all=l.g&4; FS.id=l.a+l.st*R(l.n); FS.x=l.car?1u<<(l.car+3*R(9)):1u<<R(32); FS.n=ch?546+15*q+(l.g<4?13+R(2):0):R(519);
  if(l.g&8){FS.n=-1; int n=7+7*R(33)+R(6); for(u32 e:ce[fam("child")]){End&x=CI.E[e0[e]]; Cell g=Gp(n); if(x.a==g.a&&x.i==g.i&&x.s==g.s)HE=e;} HX=(u128)FS.x<<32; FS.n=n;} if(l.g&16){FS.n+=4*(1+R(2)); if(l.a==730)FS.x=1u<<((FS.n-546)%15+3);} if(l.g&32)FS.x=1; if(l.g&192){make(); do q=35*R(21)+R(32); while(!(LN(Cp(q),9)&1)||(LN(Cp(q),9)-3&15)>8); GQ=q,GM_=l.g&64,FS.n=546+15*q;} SUF=ch?" (chain)":""; trial(l.f); FS.n=GQ=-1; HE=-1;}
 SUF=""; for(int r=0;r<13;r+=6)if(z++%np==part)for(int k=0;k<N;k++){FL={HB,aL+R(7),k?1+2*R(16):31,r,R(25),1ULL<<R(64)}; trial(r?r>6?"stream out":"junction":"stream in"); FL.h=-1;}
 if(!part){make(); w.sig[2*1067]^=4; fill(&s,&w,&p); std::vector<int> b; chk(&s,&p,&b); printf("sig root: OpenSSL %d, families %zu %s\n",valid(),b.size(),b.empty()?"none":CI.fam[b[0]]);}
 for(auto&[f,r]:RS)printf("%s: runs %d, still valid %d, alone %d, pass when deleted %d; forced refused %d, forced pass when deleted %d\n",f.c_str(),r.n,r.idle,r.alone,r.pass,r.fp,r.fd);}
