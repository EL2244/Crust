// The one-key memo (format 3): accounts, addresses, entries, and three readers for a wallet of eight accounts.
// The KEM is ../diversified-kem/kem.c. The ledger's hash H_t is tagged BLAKE3, with the tags and inputs of the
// recursive design's specification and of DiversifiedKemMemo.lean.
// FAULT=0 is the scheme. FAULT=1 to 10 each plant one fault, which memo_test.c must catch:
//  1: no re-encryption test; 2: no test of pk; 3: no test of the commitment; 4: the entry key k omits the address word g;
//  5: the shared trial always selects account 0; 6: the first stage omits the test of the position;
//  and the end of a trial omits 7: the format byte; 8: the high words of the position; 9: the index in word 5; 10: the position in word 5.
#include "../diversified-kem/kem.c"
#ifndef FAULT
#define FAULT 0
#endif
enum{NA=8,FORMAT=3,TEXT=2,CT=49,ENTRY=6+TEXT+CT,ADDRESS=3+49}; // accounts; lengths in words
enum{hAK=1,hNK=2,hPK=3,hOWN=4,hCM=5,hKEY=31,hRCM=36,hKEY2=240,hEK,hHR,hFP,hSEED,hCOIN,hCT,hPAD,hTEXT,NH};
typedef struct{u32 w[8];}W;                               // a word
typedef u32 v8 __attribute__((vector_size(32)));          // one 32-bit limb of eight words
typedef struct{v8 w[8];}W8;                               // eight words, one for each account
static W num(u64 a,u64 b,u64 c,u64 d){u64 x[4]={a,b,c,d};W y;memcpy(&y,x,32);return y;}
#define NUM(a) num(a,0,0,0)
static W xor(W a,W b){for(int i=0;i<8;i++)a.w[i]^=b.w[i];return a;}
static u32 same(W a,W b){u32 f=0;for(int i=0;i<8;i++)f|=a.w[i]^b.w[i];return -(u32)(((u64)f-1)>>63);} // all ones if equal

// ---- BLAKE3, on one message or on eight
static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
static const u8 SG[7][16]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},{2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},{3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1},
 {10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6},{12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4},{9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7},{11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13}};
#define RR(x,k) ((x)>>(k)|(x)<<(32-(k)))
#define MIX(a,b,c,d,x,y) v[a]+=v[b]+m[s[x]];v[d]=RR(v[d]^v[a],16);v[c]+=v[d];v[b]=RR(v[b]^v[c],12);v[a]+=v[b]+m[s[y]];v[d]=RR(v[d]^v[a],8);v[c]+=v[d];v[b]=RR(v[b]^v[c],7);
#define COMPRESS(name,T) static void name(T*cv,const T*m,u32 chunk,u32 len,u32 flags){T v[16],o={0};for(int i=0;i<8;i++)v[i]=cv[i];for(int i=0;i<4;i++)v[8+i]=o+IV[i];v[12]=o+chunk;v[13]=o;v[14]=o+len;v[15]=o+flags;\
 _Pragma("GCC unroll 7")for(int r=0;r<7;r++){const u8*s=SG[r];MIX(0,4,8,12,0,1)MIX(1,5,9,13,2,3)MIX(2,6,10,14,4,5)MIX(3,7,11,15,6,7)MIX(0,5,10,15,8,9)MIX(1,6,11,12,10,11)MIX(2,7,8,13,12,13)MIX(3,4,9,14,14,15)}\
 for(int i=0;i<8;i++)cv[i]=v[i]^v[i+8];}
typedef u32 v1 __attribute__((vector_size(4)));
COMPRESS(compress1,v1)COMPRESS(compress8,v8)
enum{START=1,END=2,PARENT=4,ROOT=8};
static W HEAD[NH],PAR; // chaining values after the first block, which holds the tag and the chain's id
static void blocks(W*cv,const W*x,int k,u32 chunk,u32 first,u32 last){for(;k>2;k-=2,x+=2,first=0)compress1((v1*)cv,(const v1*)x,chunk,64,first);W b[2]={x[0]};if(k==2)b[1]=x[1];compress1((v1*)cv,(v1*)b,chunk,32*k,first|last);}
static W H(int t,const W*x,int k){W b[2]={HEAD[t]};if(k<=30){blocks(b,x,k,0,0,END|ROOT);return b[0];} // 1 <= k <= 62
 blocks(b,x,30,0,0,END);memcpy(b+1,IV,32);blocks(b+1,x+30,k-30,1,START,END);W o;memcpy(&o,IV,32);compress1((v1*)&o,(v1*)b,0,64,PARENT|ROOT);return o;}
#define HH(t,...) H(t,(W[]){__VA_ARGS__},sizeof((W[]){__VA_ARGS__})/32)
static W8 all(W a){W8 y;for(int i=0;i<8;i++)y.w[i]=a.w[i]+(v8){0};return y;}
static W8 H8(int t,const W8*x,int k){W8 o=all(HEAD[t]);for(;k>2;k-=2,x+=2)compress8(o.w,x->w,0,64,0);W8 b[2]={x[0]};if(k==2)b[1]=x[1];compress8(o.w,b->w,0,32*k,END|ROOT);return o;}
#define HH8(t,...) H8(t,(W8[]){__VA_ARGS__},sizeof((W8[]){__VA_ARGS__})/256)
static void put(W8*y,int a,W x){for(int i=0;i<8;i++)y->w[i][a]=x.w[i];}
static W get(const W8*y,int a){W x;for(int i=0;i<8;i++)x.w[i]=y->w[i][a];return x;}
void memo_init(u64 network,W chainid){dk_init();u64 p;memcpy(&p,"pq-hash",8);PAR=num(FORMAT,49,TEXT,CT);
 for(int t=0;t<NH;t++){W b[2]={num(p,0,t,network),chainid};memcpy(HEAD+t,IV,32);compress1((v1*)(HEAD+t),(v1*)b,0,64,START);}}
// one of the KEM's oracles on eight short inputs (l < 135 bytes, 32 bytes of output each)
static void oracle8(int tag,u8(*o)[32],u8(*in)[136],int l){for(int g=0;g<NA;g+=LN){vq s[25];u64 w[17][LN];
  for(int j=0;j<LN;j++){u64 x[17]={0};memcpy(x,in[g+j],l);((u8*)x)[l]^=4;x[16]^=1ULL<<63;for(int i=0;i<17;i++)w[i][j]=x[i];}
  for(int i=0;i<25;i++){s[i]=PRE[tag][i]-(vq){0};if(i<17){vq t;memcpy(&t,w[i],8*LN);s[i]^=t;}}kec(s);
  for(int i=0;i<4;i++){memcpy(w[i],s+i,8*LN);for(int j=0;j<LN;j++)memcpy(o[g+j]+8*i,&w[i][j],8);}}}

// ---- keys and addresses
typedef struct{Key kem;W avk,vr,ik,ovk;}Account; // kem.dk is the word sd
typedef struct{Account a[NA];W8 avk,vr,ik;}Wallet;
typedef struct{W j,pk,tau,key[49];}Address;      // key = g, b
typedef struct{W cm,psi;}Pair;
typedef struct{u32 ok,account;u64 value;W j,pk,fp,psi,rcm,text[TEXT];}Found;
static W key(W s,int role,W i){return HH(hKEY2,s,PAR,NUM(role),i);}
static W pad(W k,int role){return HH(hPAD,k,NUM(role));}
static W pk_of(W avk,W vr,W j){return HH(hPK,HH(hAK,avk,HH(hKEY,vr,NUM(1),j)),HH(hNK,HH(hKEY,vr,NUM(2),j)));}
static W tau_of(W ik,W j,W pk){return HH(hKEY2,ik,PAR,NUM(11),j,pk);}
static W hr_of(const W*ek,W pk,W tau){return HH(hHR,H(hEK,ek,49),pk,tau);}
static W fp_of(W j,W pk,W hr){return HH(hFP,PAR,j,pk,hr);}
static W rcm_of(W r,W fp,u64 v,const W*text,W hr,W psi){return HH(hRCM,HH(hSEED,r,fp,NUM(v),H(hTEXT,text,TEXT),hr),psi);}
static W cm_of(W pk,W psi,W rcm,u64 v){return HH(hCM,HH(hOWN,rcm,pk),psi,NUM(v));}
W label(W last_descriptor){return key(last_descriptor,9,NUM(0));}
void account(Account*a,W avk,W vr){a->avk=avk;a->vr=vr;a->ik=key(vr,0,NUM(0));a->ovk=key(vr,1,NUM(0));W sd=key(a->ik,3,NUM(0));dk_key(&a->kem,(u8*)&sd);}
void wallet(Wallet*w){for(int a=0;a<NA;a++)put(&w->avk,a,w->a[a].avk),put(&w->vr,a,w->a[a].vr),put(&w->ik,a,w->a[a].ik);}
W index_of(W x){x.w[3]=(x.w[3]&0xffffff)|FORMAT<<24;memset(x.w+4,0,16);return x;}
NI void address_(Address*y,const Account*a,W j){Mat x;u32 b[M] AL;u8 nm[48];y->j=j;y->pk=pk_of(a->avk,a->vr,j);y->tau=tau_of(a->ik,j,y->pk);y->key[0]=key(a->ik,4,j);
 memcpy(nm,&j,16);memcpy(nm+16,y->key,32);xp(&x,nm);addr(b,&a->kem,&x,nm);pk((u8*)(y->key+1),b,12,M);}
void address(Address*y,const Account*a,W j)API(120000,address_(y,a,j))
static W shared_key(const u8*mu,W ad,W j){u8 t[112]={0};memcpy(t,mu,32);memcpy(t+32,&ad,32);memcpy(t+64,&j,16);W K;O(tK,&K,32,t,112);return K;} // G(mu, ad, j, 0)
static W entry_key(W K,W g,W h){if(FAULT==4)g=NUM(0);return HH(hPAD,K,HH(hEK,g),h,NUM(5));}
// the commitment of the note that pays v to y, and its entry e at position p
W commitment(const Address*y,W r,u64 v,const W*text,W psi){W hr=hr_of(y->key,y->pk,y->tau);return cm_of(y->pk,psi,rcm_of(r,fp_of(y->j,y->pk,hr),v,text,hr,psi),v);}
NI void entry_(W*e,W ovk,W ad,const Address*y,W r,u64 v,const W*text,W cm,u64 p){u8 a[1584],c[LC],P[144];W hr=hr_of(y->key,y->pk,y->tau),mu=HH(hCOIN,ovk,ad,fp_of(y->j,y->pk,hr),cm,NUM(p));
 mu.w[7]&=0x7fffff;memcpy(a,&y->j,16);memcpy(a+16,y->key,32*49);enc_(c,P,a,(u8*)&mu,(u8*)&ad);memcpy(e+6+TEXT,c,32*CT);
 W h=H(hCT,e+6+TEXT,CT),k=entry_key(shared_key((u8*)&mu,ad,y->j),y->key[0],h);u64 j[2];memcpy(j,&y->j,16);
 e[0]=xor(num(0,0,p,0),pad(k,0));memcpy(e,c+32*CT,16);e[1]=xor(r,HH(hPAD,k,cm,NUM(6)));e[2]=xor(k,HH(hPAD,ovk,h,NUM(1)));e[3]=xor(y->pk,HH(hPAD,k,cm,NUM(7)));e[4]=xor(hr,HH(hPAD,ovk,h,cm,NUM(2)));
 e[5]=xor(num(v,j[0],j[1],p),HH(hPAD,r,h,NUM(3)));for(int i=0;i<TEXT;i++)e[6+i]=xor(text[i],HH(hPAD,r,h,NUM(11+8*i)));}
void entry(W*e,W ovk,W ad,const Address*y,W r,u64 v,const W*text,W cm,u64 p)API(155000,entry_(e,ovk,ad,y,r,v,text,cm,p))

// ---- readers. Every step runs on every input; verdicts are masks.
typedef struct{i16 y[4*M] AL;u32 u[M] AL,v[N] AL;W h;}Public; // what all accounts share
static void public(Public*c,const W*e){lift(c->y,c->u,c->v,(u8*)(e+6+TEXT));c->h=H(hCT,e+6+TEXT,CT);}
static void seed_of(u8*mu,const Public*c,const Key*k){u32 z[N] AL;i32 L[N] AL;dot(z,c->y,k->s);
 for(int i=0;i<N;i++){u32 t=(c->v[i]<<27)+(1u<<26)-Tv[i]-z[i],s=(i32)t>>31;L[i]=(i32)((1u<<30)-((t^s)-s))>>10;}decode(mu,L);}
static u32 zero(u32 x){return -(u32)(((u64)x-1)>>63);}
static u32 pick(Pair*g,const Pair*pairs,u32 n,u32 p,u32 high){u32 in=zero(high)&-(u32)(((u64)p-n)>>63);memset(g,0,sizeof*g); // reads all n pairs; the result says whether p < n
 for(u32 i=0;i<n;i++){u32 m=zero(i^p);for(int l=0;l<8;l++)g->cm.w[l]|=pairs[i].cm.w[l]&m,g->psi.w[l]|=pairs[i].psi.w[l]&m;}return in;}
// the rest of a trial, for an account that has decoded mu and j and derived g and k
static void finish(Found*f,const Account*a,const Public*c,const W*e,W ad,const Pair*pairs,u32 n,const u8*mu,W j,W g,W k){Mat x;u32 b[M] AL,u[M] AL,v[N] AL,d=0;u8 P[144];W ek[49]={g};
 memcpy(P,mu,32);memcpy(P+32,&ad,32);memcpy(P+64,&j,16);memcpy(P+80,&g,32);xp(&x,P+64);addr(b,&a->kem,&x,P+64);pk((u8*)(ek+1),b,12,M);O(tH,P+112,32,ek+1,LB);enc(u,v,&x,b,P);
 for(int i=0;i<M;i++)d|=u[i]^c->u[i];for(int i=0;i<N;i++)d|=v[i]^c->v[i];
 u32 ok=(FAULT==1?~0u:zero(d))&(FAULT==7?~0u:zero(j.w[3]>>24^FORMAT));W t=xor(e[0],pad(k,0));Pair p,q;ok&=pick(&p,pairs,n,t.w[4],FAULT==8?0:t.w[5]|t.w[6]|t.w[7]);
 f->pk=pk_of(a->avk,a->vr,j);if(FAULT==2)f->pk=xor(e[3],HH(hPAD,k,p.cm,NUM(7)));ok&=same(f->pk,xor(e[3],HH(hPAD,k,p.cm,NUM(7))));
 W hr=hr_of(ek,f->pk,tau_of(a->ik,j,f->pk)),r=xor(e[1],HH(hPAD,k,p.cm,NUM(6)));t=xor(e[5],HH(hPAD,r,c->h,NUM(3)));for(int i=0;i<TEXT;i++)f->text[i]=xor(e[6+i],HH(hPAD,r,c->h,NUM(11+8*i)));
 ok&=pick(&q,pairs,n,t.w[6],FAULT==10?0:t.w[7]);if(FAULT!=10)ok&=same(q.cm,p.cm);if(FAULT!=9)ok&=zero((t.w[2]^j.w[0])|(t.w[3]^j.w[1])|(t.w[4]^j.w[2])|(t.w[5]^j.w[3]));memcpy(&f->value,&t,8);
 f->j=j;f->psi=q.psi;f->fp=fp_of(j,f->pk,hr);f->rcm=rcm_of(r,f->fp,f->value,f->text,hr,q.psi);if(FAULT!=3)ok&=same(cm_of(f->pk,q.psi,f->rcm,f->value),q.cm);
 f->ok=~0u;f->account=0;for(u32 i=0;i<sizeof*f/4;i++)((u32*)f)[i]&=ok;}
// eight full trials; f[a] is the result of account a
NI void full_(Found*f,const Wallet*w,const W*e,W ad,const Pair*pairs,u32 n){Public c;public(&c,e);for(int a=0;a<NA;a++){u8 P[64];W j={0};seed_of(P,&c,&w->a[a].kem);memcpy(P+32,&ad,32);mask((u8*)&j,(u8*)e,P);
  W g=key(w->a[a].ik,4,j);finish(f+a,w->a+a,&c,e,ad,pairs,n,P,j,g,entry_key(shared_key(P,ad,j),g,c.h));f[a].account=a&f[a].ok;}}
void full_trials(Found*f,const Wallet*w,const W*e,W ad,const Pair*pairs,u32 n)API(175000,full_(f,w,e,ad,pairs,n))
// the shared trial; owner != 0 adds the test pk = pk_j to the first stage; *passed gets the number of accounts that pass (for tests)
NI void shared_(Found*f,const Wallet*w,const W*e,W ad,const Pair*pairs,u32 n,int owner,u32*passed){Public c;u8 in[NA][136]={0},o[NA][32];W8 j,K,mu;public(&c,e);
 for(int a=0;a<NA;a++){seed_of(in[a],&c,&w->a[a].kem);memcpy(in[a]+32,&ad,32);}oracle8(tM,o,in,64);
 for(int a=0;a<NA;a++){W x={0};for(int i=0;i<16;i++)((u8*)&x)[i]=in[a][64+i]=((u8*)e)[i]^o[a][i];put(&j,a,x);memcpy(&x,in[a],32);put(&mu,a,x);}oracle8(tK,o,in,112);
 for(int a=0;a<NA;a++){W x;memcpy(&x,o[a],32);put(&K,a,x);}
 W8 par=all(PAR),g=HH8(hKEY2,w->ik,par,all(NUM(4)),j),k=HH8(hPAD,K,HH8(hEK,FAULT==4?all(NUM(0)):g),all(c.h),all(NUM(5))),t=HH8(hPAD,k,all(NUM(0)));
 v8 p=t.w[4]^e->w[4],pass=(v8)((j.w[3]>>24)==FORMAT);if(FAULT!=6)pass&=(v8)(((t.w[5]^e->w[5])|(t.w[6]^e->w[6])|(t.w[7]^e->w[7]))==0)&(v8)(p<n);
 if(owner){W8 cm={0};for(u32 i=0;i<n;i++){v8 m=(v8)(p==i);for(int l=0;l<8;l++)cm.w[l]|=m&pairs[i].cm.w[l];}
  W8 u=HH8(hPAD,k,cm,all(NUM(7))),q=HH8(hPK,HH8(hAK,w->avk,HH8(hKEY,w->vr,all(NUM(1)),j)),HH8(hNK,HH8(hKEY,w->vr,all(NUM(2)),j)));for(int l=0;l<8;l++)pass&=(v8)((u.w[l]^e[3].w[l])==q.w[l]);}
 u32 m[NA],free=~0u,s=0,cnt=0;for(int a=0;a<NA;a++){cnt+=pass[a]&1;m[a]=free&(a==NA-1?~0u:pass[a]);if(FAULT==5)m[a]=-(a==0);free&=~m[a];s|=a&m[a];} // the first that passes, or else the last
 Account x;W y[4]={0};memset(&x,0,sizeof x);for(int a=0;a<NA;a++){u64 mm=(i64)(i32)m[a];for(u32 i=0;i<sizeof x/8;i++)((u64*)&x)[i]|=((const u64*)(w->a+a))[i]&mm;
  W z[4]={get(&mu,a),get(&j,a),get(&g,a),get(&k,a)};for(int i=0;i<32;i++)((u32*)y)[i]|=((u32*)z)[i]&m[a];}
 finish(f,&x,&c,e,ad,pairs,n,(u8*)y,y[1],y[2],y[3]);f->account=s&f->ok;if(passed)*passed=cnt;}
void shared_trial(Found*f,const Wallet*w,const W*e,W ad,const Pair*pairs,u32 n,int owner,u32*passed)API(190000,shared_(f,w,e,ad,pairs,n,owner,passed))
