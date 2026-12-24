// The signer and verifier of Section 2, for test keys only.
//   signer sign N | flips | mirror      the tests of signer.out
//   signer words N                      vectors for the Lean test
//   signer vector SEED MSG [LEDGER]     prints the public key and the signature, in hex
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
typedef uint64_t W; typedef uint32_t U; typedef uint8_t B;
static const U IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
static const int PM[16]={2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};
static long calls,evals;
#define R(x,n) ((x>>n)|(x<<(32-n)))
#define G(a,b,c,d,x,y) s[a]+=s[b]+x;s[d]^=s[a];s[d]=R(s[d],16);s[c]+=s[d];s[b]^=s[c];s[b]=R(s[b],12);s[a]+=s[b]+y;s[d]^=s[a];s[d]=R(s[d],8);s[c]+=s[d];s[b]^=s[c];s[b]=R(s[b],7);
static void cf(const U*cv,const B*blk,W t,U len,U fl,U*o){U m[16],s[16],q[16];memcpy(m,blk,64);memcpy(s,cv,32);memcpy(s+8,IV,16);s[12]=t;s[13]=t>>32;s[14]=len;s[15]=fl;calls++;
 for(int r=0;r<7;r++){G(0,4,8,12,m[0],m[1])G(1,5,9,13,m[2],m[3])G(2,6,10,14,m[4],m[5])G(3,7,11,15,m[6],m[7])G(0,5,10,15,m[8],m[9])G(1,6,11,12,m[10],m[11])G(2,7,8,13,m[12],m[13])G(3,4,9,14,m[14],m[15])
  for(int i=0;i<16;i++)q[i]=m[PM[i]];memcpy(m,q,64);}
 for(int i=0;i<8;i++){o[i]=s[i]^s[i+8];o[i+8]=s[i+8]^cv[i];}}
// one chunk; start block already absorbed if cv0 given with first=0. out: n bytes from offset 64*t0
static void b3(const U*cv0,int first,U kf,const B*in,int len,W t0,B*out,int n){U cv[8],o[16];B blk[64];memcpy(cv,cv0,32);
 while(len>64){cf(cv,in,0,64,kf|(first?1:0),o);memcpy(cv,o,32);in+=64;len-=64;first=0;}
 memset(blk,0,64);memcpy(blk,in,len);
 for(W t=t0;n>0;t++){cf(cv,blk,t,len,kf|(first?1:0)|2|8,o);int c=n<64?n:64;memcpy(out,o,c);out+=c;n-=c;}}
enum{V=77,D=84,A=8,K=26,Z=11,L=12};
static const int HS[L]={5,5,6,5,5,6,5,5,6,5,5,6}; static int base[D]; static B id[32];
static void mkid(const B*chain){B t[80+D];memset(t,0,sizeof t);memcpy(t,"pq-sig192",9);memcpy(t+16,chain,32);B p[6]={V,15,D,A,K,L};memcpy(t+48,p,6);for(int i=0;i<L;i++)t[54+i]=HS[i];
 B e[6]={Z,24,39,13,4,1};memcpy(t+70,e,6);for(int j=0;j<D;j++){int b=V*(2*j+1)/(2*D)-7;if(b<0)b=0;if(b>V-15)b=V-15;base[j]=b;t[80+j]=b;}b3(IV,1,0,t,80+D,0,id,32);}
typedef struct{U cv[8];}Hk; // state after the block P|id
static void hinit(Hk*h,const W*P){B b[64];U o[16];memcpy(b,P,32);memcpy(b+32,id,32);cf(IV,b,0,64,1,o);memcpy(h->cv,o,32);}
static void H(const Hk*h,const W*w,int n,W*o,int on){evals++;b3(h->cv,0,0,(const B*)w,8*n,0,(B*)o,8*on);}
static void La(const W*k,const W*w,int n,W t0,W*o,int on){W x[9]={0};memcpy(x,w,8*n);x[8]=1;b3((const U*)k,1,16,(const B*)x,72,t0,(B*)o,8*on);}
#define ad(s,l,r) ((W)(s)+16*(W)(l)+((W)(r)<<14))
static void step(const Hk*h,W al,int l,int p,int i,W*x){W w[7]={al,ad(1,l,p),x[0],x[1],x[2],i<64?1ULL<<i:0,i<64?0:1ULL<<(i-64)};H(h,w,7,x,3);}
static void leaf(const Hk*h,W al,int l,W e[V][3],W*o){W w[120];w[0]=al;w[1]=ad(2,l,0);memcpy(w+2,e,39*24);W f[3];H(h,w,2+117,f,3);w[1]=ad(2,l,1);memcpy(w+2,f,24);memcpy(w+5,e[39],38*24);H(h,w,5+114,o,3);}
static void node(const Hk*h,W a,W adw,const W*p,W*o,int on){W w[8]={a,adw};memcpy(w+2,p,48);H(h,w,8,o,on);}
static int digits(const W*y,int*a){int s=0;for(int i=0;i<64;i++)a[i]=(y[0]>>i&1)+2*(y[1]>>i&1);for(int i=0;i<12;i++)a[64+i]=(y[2]>>i&1)+2*(y[2]>>(12+i)&1);for(int i=0;i<76;i++)s+=a[i];a[76]=D-s;return a[76]>=0&&a[76]<=3;}
static int window(const int*a){int s=0;for(int i=0;i<V;i++){s+=a[i];if(a[i]){int o=i-base[s-1];if(o<0||o>14)return 0;}}return 1;}
static int bitsD(const W*d,int lo,int n){int r=0;for(int i=0;i<n;i++)r|=(d[1+(lo+i)/64]>>((lo+i)%64)&1)<<i;return r;}
static int shiftl(int l){int s=0;for(int j=l+1;j<L;j++)s+=HS[j];return s;}
typedef struct{W k1[4],k2[4],P[4],vk[4];Hk h;}Key;
// tree of layer l holding key al: path (h values) and pair
static void tree(const Key*k,int l,W al,W*path,W*pair){int h=HS[l],n=1<<h;static W t[64][3];W b=al>>h<<h;
 for(int j=0;j<n;j++){W e[V][3],w[2]={b+j,ad(9,l,0)};La(k->k1,w,2,0,(W*)e,3*V);for(int i=0;i<V;i++)for(int p=2;p>=0;p--)step(&k->h,b+j,l,p,i,e[i]);leaf(&k->h,b+j,l,e,t[j]);}
 int pos=al&(n-1);for(int j=0;;j++){if(path)memcpy(path+3*j,t[pos^1],24);if(j==h-1)break;for(int c=0;c<n>>(j+1);c++){W o[3];node(&k->h,(b>>(j+1))+c,ad(3,l,j+1),t[2*c],o,3);memcpy(t[c],o,24);}pos>>=1;}
 memcpy(pair,t,48);}
static void keygen(Key*k,const W*seed){W w[8]={0,11,0,0},o[8];memcpy(w+4,id,32);La(seed,w,8,0,o,8);memcpy(k->k1,o,32);memcpy(k->k2,o+4,32);w[1]=ad(11,0,1);La(seed,w,8,0,k->P,4);hinit(&k->h,k->P);W p[6];tree(k,0,0,0,p);node(&k->h,0,ad(3,0,HS[0]),p,k->vk,4);}
#define NW (4+3+1+K*27+L*(1+3*V)+3*64)
static void forskey(const Hk*h,W I,W pr[K][6],W*M){W w[80];w[0]=I;for(int r=0;r<2;r++){w[1]=ad(7,0,r);memcpy(w+2,pr[13*r],13*48);H(h,w,80,M+3*r,3);}}
static long tries8,maxc;
static int sign(const Key*k,const W*m,W*s){W R[3],d[8],w[8];W*o=s;long t;
 for(t=0;;t++){if(t>>24)return 0;if(t%256==0){W x[8]={0,12,0,0,m[0],m[1],m[2],m[3]};La(k->k2,x,8,t/256,R,3);}
  W x[8]={R[0],8+((W)(t%256)<<32),R[1],R[2],m[0],m[1],m[2],m[3]};H(&k->h,x,8,d,8);if(!bitsD(d,A*K,Z))break;}
 tries8+=t+1;memcpy(o,k->P,32);o+=4;memcpy(o,R,24);o+=3;*o++=(W)(t%256)<<32;W I=d[0],pr[K][6],M[6];
 for(int i=0;i<K;i++){static W x[256][3],tt[256][3];int J=bitsD(d,A*i,A);w[0]=I;w[1]=ad(10,0,1024*i);La(k->k1,w,2,0,(W*)x,768);memcpy(o,x[J],24);o+=3;
  for(int j=0;j<256;j++){W q[5]={I,ad(5,0,1024*i+j),x[j][0],x[j][1],x[j][2]};H(&k->h,q,5,tt[j],3);}
  int pos=J;for(int j=0;;j++){memcpy(o,tt[pos^1],24);o+=3;if(j==A-1)break;for(int c=0;c<256>>(j+1);c++){W q[3];node(&k->h,I,ad(6,j+1,1024*i+c),tt[2*c],q,3);memcpy(tt[c],q,24);}pos>>=1;}
  memcpy(pr[i],tt,48);}
 forskey(&k->h,I,pr,M);
 for(int l=L-1;l>=0;l--){W al=I>>shiftl(l),y[3];int a[V];W g;for(g=0;;g++){if(g>>24)return 0;node(&k->h,al,ad(4,l,0)+(g<<32),M,y,3);if(digits(y,a)&&window(a))break;}
  if((long)g>maxc)maxc=g;*o++=g<<32;W e[V][3],q[2]={al,ad(9,l,0)};La(k->k1,q,2,0,(W*)e,3*V);
  for(int i=0;i<V;i++){for(int p=2;p>=a[i];p--)step(&k->h,al,l,p,i,e[i]);memcpy(o,e[i],24);o+=3;}
  tree(k,l,al,o,M);o+=3*HS[l];}
 return o-s==NW;}
static void climb(const W*x,const W*sib,int bit,W*p){memcpy(p+(bit?3:0),x,24);memcpy(p+(bit?0:3),sib,24);}
static int vf(const W*vk,const W*m,const W*s){Hk h;hinit(&h,s);const W*R=s+4;W cw=s[7],d[8];s+=8;if(cw<<32)return 0;
 W x[8]={R[0],8+cw,R[1],R[2],m[0],m[1],m[2],m[3]};H(&h,x,8,d,8);if(bitsD(d,A*K,Z))return 0;W I=d[0],pr[K][6],M[6];
 for(int i=0;i<K;i++){int J=bitsD(d,A*i,A);W q[5]={I,ad(5,0,1024*i+J),s[0],s[1],s[2]},v[3];s+=3;H(&h,q,5,v,3);
  for(int j=0;j<A;j++){climb(v,s,J>>j&1,pr[i]);s+=3;if(j<A-1)node(&h,I,ad(6,j+1,1024*i+(J>>(j+1))),pr[i],v,3);}}
 forskey(&h,I,pr,M);
 for(int l=L-1;l>=0;l--){W al=I>>shiftl(l),y[3],e[V][3],v[3];int a[V];cw=*s++;if(cw<<32)return 0;node(&h,al,ad(4,l,0)+cw,M,y,3);if(!digits(y,a))return 0;
  for(int i=0;i<V;i++){memcpy(e[i],s,24);s+=3;for(int p=a[i]-1;p>=0;p--)step(&h,al,l,p,i,e[i]);}
  leaf(&h,al,l,e,v);for(int j=0;j<HS[l];j++){climb(v,s,al>>j&1,M);s+=3;if(j<HS[l]-1)node(&h,al>>(j+1),ad(3,l,j+1),M,v,3);}}
 W t[4];node(&h,0,ad(3,0,HS[0]),M,t,4);return !memcmp(t,vk,32);}
static int wire(const W*s,B*o){B*p=o;const W*q=s;memcpy(p,q,56);p+=56;q+=7;memcpy(p,(B*)q+4,4);p+=4;q++;memcpy(p,q,K*216);p+=K*216;q+=K*27;
 for(int l=L-1;l>=0;l--){memcpy(p,(B*)q+4,4);p+=4;q++;int n=3*(V+HS[l]);memcpy(p,q,8*n);p+=8*n;q+=n;}return p-o;}
int main(int c,char**v){mkid((const B*)"test chain                      ");static W s[NW];static B wb[32+8*NW];Key k;if(c<2)return 1;
 if(!strcmp(v[1],"words")){for(int i=0;i<atoi(v[2]);i++){W kk[4]={7,0,0,0},w=i,em[8],ch[4];La(kk,&w,1,0,em,8);keygen(&k,em);sign(&k,em+4,s);memcpy(ch,"test chain                      ",32);
  for(int j=0;j<16+NW;j++)printf("%llx%c",(unsigned long long)(j<4?ch[j]:j<12?em[j-4]:j<16?k.vk[j-12]:s[j-16]),j<15+NW?' ':'\n');}}
 if(!strcmp(v[1],"sign")){int n=atoi(v[2]),ok=0;long sc=0;for(int i=0;i<n;i++){W kk[4]={6,0,0,0},w=i,em[8];La(kk,&w,1,0,em,8);keygen(&k,em);calls=0;int r=sign(&k,em+4,s);sc+=calls;int len=wire(s,wb);calls=evals=0;int a=vf(k.vk,em+4,s);if(!i)printf("wire %d Vf calls %ld evals %ld\n",len,calls,evals);ok+=r&&a;}
  printf("accepted %d of %d; sign calls mean %ld; type-8 tries mean %ld; max counter %ld\n",ok,n,sc/n,tries8/n,maxc);}
 if(!strcmp(v[1],"flips")){W e[4]={0x243f6a8885a308d3,0x13198a2e03707344,0xa4093822299f31d0,0x082efa98ec4e6c89},m[4]={1,2,3,4};keygen(&k,e);sign(&k,m,s);printf("signature accepted %d\n",vf(k.vk,m,s));long bad=0,n=0;for(int i=0;i<NW*64;i++){s[i/64]^=1ULL<<(i%64);bad+=vf(k.vk,m,s);n++;s[i/64]^=1ULL<<(i%64);}printf("bit flips accepted %ld of %ld\n",bad,n);}
 if(!strcmp(v[1],"mirror")){W e[4]={1,2,3,4},m[4]={0},nw[6][3]={{7,7,7}},pa[15],pr[6],vs[4],d[8];keygen(&k,e);tree(&k,0,1,pa,pr);for(int j=0;j<5;j++){climb(nw[j],pa+3*j,1>>j&1,pr);if(j<4)node(&k.h,0,ad(3,0,j+1),pr,nw[j+1],3);}node(&k.h,0,ad(3,0,5),pr,vs,4);int ok=0,at=0;for(int i=0;i<128;i++){m[0]=i;sign(&k,m,s);W x[8]={s[4],8+s[7],s[5],s[6],m[0],0,0,0};H(&k.h,x,8,d,8);int b=d[0]>>59,j=4;if(b==1){at++;continue;}while(!((b^1)>>j&1))j--;memcpy(s+NW-15+3*j,nw[j],24);ok+=vf(vs,m,s);}printf("one leaf replaced: converts %d of 128, at that leaf %d\n",ok,at);}
 if(!strcmp(v[1],"vector")&&c>3){W e[8];if(c>4){for(int i=0;i<32;i++)sscanf(v[4]+2*i,"%2hhx",(B*)e+i);mkid((B*)e);}for(int i=0;i<64;i++)sscanf(v[2+i/32]+2*(i%32),"%2hhx",(B*)e+i);keygen(&k,e);if(!sign(&k,e+4,s))return 1;int n=wire(s,wb);for(int i=0;i<32;i++)printf("%02x",((B*)k.vk)[i]);puts("");for(int i=0;i<n;i++)printf("%02x",wb[i]);puts("");}
 return 0;}
