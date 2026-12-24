// cap.h: the sixteen rounds. Prover, verifier and wire form.
#pragma once
#include "equations.h"
#include "gradients.h"
#include <functional>
enum{CAP_ROUNDS=16}; static const int BITS[CAP_ROUNDS]={19,18,18,18,18,18,18,18,18,18,13,18,17,21,21,16};
struct Stub{u8 digest[CAP_ROUNDS][64]; u32 nonce[CAP_ROUNDS],ex[LINES]; K ey[LINES][2];};
struct Format{size_t at[CAP_ROUNDS+2]; TableSizes t; int calls;                                   // at[i]: start of message i + 1; then the opening
 Format(const Shape&s,const Array&a){table_init(&t); if(t.groups!=s.groups+2){printf("built for %d groups, the shape has %d\n",t.groups,s.groups+2);exit(1);} auto w=[&](int k){return s.pad_at[k+1]-s.pad_at[k];};
  size_t n[CAP_ROUNDS]={32+64+s.ce,16*RESIDUE,16*(w(0)+w(6)),16*(w(1)+w(7)),16*(w(2)+2),16*w(3),16*w(4),16*(w(5)+w(8)),16*w(9),16*w(10),32,16*NP1,16*NP2,16*a.np3,16*(ROW+a.delta),2*RESPONSE};
  at[0]=0; calls=OPENED*(t.column_calls+10)+4096/136+1; for(int i=0;i<CAP_ROUNDS;i++)at[i+1]=at[i]+n[i],calls+=(n[i]+32+64*!i+7)/136+1+!!i; at[CAP_ROUNDS+1]=at[CAP_ROUNDS]+t.opening;} size_t body()const{return at[CAP_ROUNDS+1];}};
static void sponge(std::vector<u8> m,u64 pad,u8*o){m.resize((m.size()+7)/136*136+136); u64 s[25]={},*p=(u64*)m.data(); p[m.size()/8-1]^=pad; for(size_t i=0;i<m.size()/8;i+=17){for(int j=0;j<17;j++)s[j]^=p[i+j]; kp(s);} memcpy(o,s,64);}
// Digests are chained as a leaf's: the first holds the key, the ports and the root of the table
static void digest(const Statement&x,const Format&f,const u8*body,const u8*subroots,int i,const u8*before,u8*o){const u8*p=body+f.at[i]; std::vector<u8> m(p,p+(i?0:32)); m.insert(m.end(),x.digest,x.digest+32); m.insert(m.end(),p+(i?0:32),body+f.at[i+1]);
 if(!i){u8 r[64]; sponge({subroots,subroots+4096},UT(31,5ULL<<40),r); m.resize(m.size()+7&~7); m.insert(m.end(),r,r+64); return sponge(m,UT(30,1ULL<<32),o);} u8 h[64]; u64 s[25]; sponge(m,UT(31,6ULL<<40|i+1),h); call(before,h,UT(30,(u64)(i+1)<<32),s); memcpy(o,s,64);}
static void cap_query(const Statement&x,const Stub&s,int i,const u8*link,Coin*c){std::vector<u8> d(i?x.type:x.digest,(i?x.type:x.digest)+32); d.insert(d.end(),s.digest[i],s.digest[i]+64);
 if(i==2)for(int k=0;k<LINES;k++)d.insert(d.end(),(u8*)(s.ex+k),(u8*)(s.ex+k)+3),d.insert(d.end(),(u8*)s.ey[k],(u8*)s.ey[k]+32); query(i?link:x.type,i,&d[0],d.size(),c);}
static void statement(const Shape&s,const World&w,const Records&r,Statement&x){x.w=&w; x.r=&r; std::vector<u8> b(33); auto add=[&](const void*p,int n){b.insert(b.end(),(u8*)p,(u8*)p+n);};
 b[32]='C'; add(NODE->pid,32); add(&s,sizeof s); add(BITS,sizeof BITS); int c[6]={LINES,KEY_BITS,24,OPENED,MASKED,ROW}; add(c,24); gh(x.type,&b[0],b.size()); b.assign(33,0); b[32]='W'; add(w.window.data(),64*WINDOW); u8 g[32]; gh(g,&b[0],b.size());
 b.assign(33,0); b[32]='X'; int h[5]={(int)w.contents.size(),(int)w.batches.size(),w.top,(int)w.lo,(int)w.hi}; add(h,20); add(g,32); for(size_t i=0;i<w.contents.size();i++)add(r.content[i].name,32),add(&w.slips[i].named,1+D1*w.slips[i].named); for(auto&e:r.batch)add(e.name,32); gh(x.digest,&b[0],b.size());}
static bool fits(const Shape&s,const World&w,const Records&r){if(w.slips.size()!=w.contents.size())return 0; for(size_t i=0;i<w.slips.size();i++){u8 d[D1]; w.contents[i].d1(d); if(w.slips[i].named>1||memcmp(d,w.slips[i].d1,D1))return 0;} // V copies d1 from the stub
 return r.ok&&(int)w.contents.size()<=s.contents&&(int)w.batches.size()<=s.batches&&(size_t)w.top<w.batches.size()&&!w.batches[w.top].depth&&w.window.size()==WINDOW&&w.lo<=w.hi&&w.hi-w.lo<WINDOW;}
// A key query is one BLAKE2b call: 63 | 0 (7) | link | line, ex | ey
static void key_query(const u8*link,int i,u32 ex,const K*ey,u64*m){memset(m,0,128); m[0]=63; memcpy(m+1,link,32); m[5]=i|(u64)ex<<8; memcpy(m+6,ey,32);}
static bool key_point(const u8*link,int i,u32 ex,const K*ey){u64 m[16],y[8]; key_query(link,i,ex,ey,m); b2c(m,y); return ex&&ex<1<<24&&!(*y&(1<<KEY_BITS)-1);}
NI u32 find_key_point(const u8*link,int i,const K*key,const K*slope,K*ey){K low[8][2]; for(int j=0;j<16;j++)low[j/2][j&1]=sm(slope[j&1],k64(j/2)); u64 m[16]; key_query(link,i,0,key,m); GBV w[16],o[1],z={0},x={0,1,2,3,4,5,6,7},l[4];
 for(int j=0;j<4;j++)for(int u=0;u<8;u++)l[j][u]=((u64*)low[u])[j]; for(int j=0;j<16;j++)w[j]=z+m[j]; K step[24][2],y[2]={key[0],key[1]}; for(int b=0;b<24;b++)for(int h=0;h<2;h++)step[b][h]=sm(slope[h],k64((2ULL<<b)-1&~7ULL));
 for(u32 n=0;n<1<<24;n+=8){w[5]=(x+n)<<8|i; for(int j=0;j<4;j++)w[6+j]=l[j]^((u64*)y)[j]; B2(GBV,1) int q=_mm512_testn_epi64_mask((V)o[0],(V)(z+((1<<KEY_BITS)-1)))&(n?255:254);
  if(q){n+=__builtin_ctz(q); for(int h=0;h<2;h++)ey[h]=kx(key[h],sm(slope[h],k64(n))); return n;} int b=__builtin_ctz(n+8); for(int h=0;h<2;h++)y[h]=kx(y[h],step[b][h]);} return 0;}
static K first_word(const Coin&c,int side,bool*ok){alignas(64) K w[4]; cs(&c,w); for(K x:w){bool in=0; for(int i=0;i<side;i++)in|=kz(kx(x,kfromb(WB[i]))); if(!in)return x;} *ok=0; return K0;} // outside the grid

// ---- what both sides compute from the messages of the side rounds
static void move_claim(Claim&c,K scale,const Vec&w,const K*sent,int pad){c.scale=sm(c.scale,scale); c.constant=kx(sm(c.constant,scale),dot(&w[0],sent,w.size())); for(size_t i=0;i<c.pad.size();i+=64)put(&(const KV&)planes(&c.pad[i]),scale,64,&c.pad[i]); for(size_t i=0;i<w.size();i++)c.pad[pad+i]=w[i];}
static void grid_claim(Claim&c,int side,K s,const K*sent,int pad){Vec l=lagrange(s,2*side-1),w(l.begin()+1,l.end()); for(int i=0;i<side-1;i++)w[i]=kx(w[i],l[0]); move_claim(c,l[0],w,sent,pad);}
static void switch_claim(Claim&c,int k,K s,const K*sent,int pad){int L=LENGTH[k]; if(k>3)return grid_claim(c,L,s,sent,pad); Vec w=powers(s,2*L-1); K mid=w[L-1]; w.erase(w.begin()+L-1); move_claim(c,mid,w,sent,pad);}
struct Rounds{const Shape&s; const Statement&x; Side z; std::vector<FoldPoint> parent; FoldPoint last; // parent: each batch's point, with the vectors so far replaced
 Rounds(const Shape&s,const Statement&x):s(s),x(x),parent(x.batches()){for(size_t b=0;b<parent.size();b++)point_of((Nd*)&x.r->batch[b],&parent[b]); z.gamma.assign(parent.size(),K1); for(Claim*c:{&z.fold,&z.slot,&z.anchor,&z.last})c->pad.assign(s.words+63&~63,K0); memset((void*)&last,0,sizeof last);}
 Matrix window(){Matrix t(SIDE,SIDE,2*SIDE); K r[64]; for(int a=0;a<SIDE;a++){KV acc,u; for(int b=0;b<SIDE;b++)r[b]=x.anchor(SIDE*a+b); aos2kv(r,&u); kms(&u,z.m[4],&acc); for(int k=0;k<4;k++){for(int b=0;b<SIDE;b++)r[b]=x.window(SIDE*a+b,k); aos2kv(r,&u); KV y; kms(&u,z.m[k],&y); ka(&acc,&y);} t.a[a]=acc;} return t;}
 // the challenge of round i + 1, answering the message msg
 void challenge(int i,const Coin&c,const u8*msg,bool replace){alignas(64) K w[192]; const K*m=(const K*)msg; auto len=[&](int k){return s.pad_at[k+1]-s.pad_at[k];};
  if(i==1){cx(&c,w,sizeof w); memcpy(z.ta,w,1024); memcpy(z.tb,w+64,1024); memcpy(z.m,w+128,sizeof z.m); return;} if(i>9){memcpy(z.end+2,m,32); return;} cs(&c,w); cs(&c,w+4,2); K y=z.sigma[i-2]=w[0]; int k=i-2;
  if(k<VECTORS){switch_claim(z.fold,k,y,m,s.pad_at[k]); Vec v=vector_at(k,y); set_vector(last,k,v); for(size_t b=0;b<parent.size();b++){z.gamma[b]=sm(z.gamma[b],tilde(k,vector_of(parent[b],k),y)); if(replace)set_vector(parent[b],k,v);} m+=len(k);}
  if(k<2)grid_claim(z.slot,s.d0,y,m,s.pad_at[6+k]),(k?z.col0:z.row0)=lagrange(y,s.d0); if(k==2)memcpy(z.end,m,32);
  if(k==5){grid_claim(z.anchor,SIDE,y,m,s.pad_at[8]); memcpy(z.chi,w+1,sizeof z.chi); z.window_row=lagrange(y,SIDE); z.window_col=window().contract(z.window_row); final_folds(last,*x.r,z.final);}
  if(k>5)grid_claim(z.last,s.d,y,m,s.pad_at[3+k]),(k>6?z.col:z.row)=lagrange(y,s.d);}};

static double lap_time[24],lap_last; static const char*lap_name[24]; static int laps; static void lap(const char*n){double t=now(); int i=0; while(i<laps&&strcmp(lap_name[i],n))i++; if(i==laps)lap_name[laps++]=n,lap_time[i]=0; lap_time[i]+=t-lap_last; lap_last=t;}
#include "prover.h"

// Bits of a refusal: 1 statement or queries, 2 key points, 4 digests, 8-64 the sums, 128-512 the table
static int verify(const Shape&s,const Format&f,const World&w,const Records&r,const Stub&stub,const u8*body){if(!fits(s,w,r))return 1; Statement x; statement(s,w,r,x); static Array a(s.calls,s.groups); Rounds q(s,x); Coin c[CAP_ROUNDS]; u8 link[32]; int bad=0; bool ok=1; lap_last=now();
 std::vector<K> b(f.at[CAP_ROUNDS]/16+8); auto msg=[&](int i){memcpy(&b[f.at[i]/16+1],body+f.at[i],f.at[i+1]-f.at[i]); return &b[f.at[i]/16+1];}; // aligned copies
 for(int i=0;i<CAP_ROUNDS;i++){if(i==2)for(int k=0;k<LINES;k++)bad|=!key_point(link,k,stub.ex[k],stub.ey[k])<<1; cap_query(x,stub,i,link,c+i); bad|=!answer(c+i,stub.nonce[i],BITS[i],link);}
 lap("v queries"); memcpy(q.z.ex,stub.ex,sizeof stub.ex); memcpy(q.z.ey,stub.ey,sizeof stub.ey); for(int i=1;i<=10;i++){q.challenge(i,c[i],(u8*)msg(i),0); lap(i==7?"v folds":"v side");}
 static Equations e; Builder(s,x,q.z,body+32,c[10],&r.batch[w.top],e); lap("v equations"); K p[3]; int side[3]={64,32,a.m3}; for(int i=0;i<3;i++)p[i]=first_word(c[11+i],side[i],&ok); bad|=!ok;
 K*P1=msg(11),*P2=msg(12),*P3=msg(13),*v=msg(14); bad|=check_sums(a,e,P1,P2,P3,p,v,v+ROW)<<3; lap("v sums");
 Vec la=lagrange(p[0],64),lb=lagrange(p[1],32),lc=lagrange(p[2],a.m3); lc.resize(192); int g=a.wide_group(); K wide=sm(la[0],sm(lb[g&31],lc[g>>5])); TablePoint t={&la[0],&lb[0],&lc[0],&wide,&lc[a.m3-1],p}; u8 roots[4096],d[64];
 bad|=table_check(c[0].m,c[14].m,c[15].m,&t,body+f.at[1],v,v+ROW,a.delta,body+f.at[15],body+f.at[16],roots)<<7; for(int i=0;i<CAP_ROUNDS;i++)digest(x,f,body,roots,i,i?stub.digest[i-1]:0,d),bad|=!!memcmp(d,stub.digest[i],64)<<2; lap("v table"); return bad;}
