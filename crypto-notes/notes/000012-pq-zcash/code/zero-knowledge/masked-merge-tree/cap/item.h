// item.h: the cap's record for a block proof. It is the verifier's work less the body: queries, folds, equations and weights.
#pragma once
#include "cap.h"
#include "item/items.h"
static void cap_form(const Format&f,const Array&a,CapForm&o){for(int i=0;i<CAP_ROUNDS;i++)o.bytes[i]=f.at[i+1]-f.at[i]; o.groups=f.t.groups; o.m3=a.m3; o.np3=a.np3; o.delta=a.delta;
 alignas(64) static K e[1664]; KV row[26]; for(int i=0;i<ROW;i++)e[i]=k64(i+1); table_lanes(e,row); reorder(row[25].p,16,1); for(int i=0;i<1664;i++)o.entry[i]=kget(row+i/64,i%64)[0]-1;}
static int cap_record(const Shape&s,const Format&f,const World&w,const Records&r,const Stub&stub,CapRecord&o){memset((void*)&o,0,sizeof o); if(!fits(s,w,r))return 1; Statement x; statement(s,w,r,x); static Array a(s.calls,s.groups); Rounds q(s,x); Coin c[CAP_ROUNDS]; u8 link[32]; int bad=0; bool ok=1;
 for(int i=0;i<CAP_ROUNDS;i++){if(i==2)for(int k=0;k<LINES;k++)bad|=!key_point(link,k,stub.ex[k],stub.ey[k])<<1; cap_query(x,stub,i,link,c+i); bad|=!answer(c+i,stub.nonce[i],BITS[i],link);}
 memcpy(q.z.ex,stub.ex,sizeof stub.ex); memcpy(q.z.ey,stub.ey,sizeof stub.ey); alignas(64) static u8 zero[1<<16]; for(int i=1;i<=10;i++)q.challenge(i,c[i],zero,0); // the target on zero messages and ports is its constant part
 static Equations e; Builder b(s,x,q.z,zero,c[10],&r.batch[w.top],e); K p[3]; int side[3]={64,32,a.m3}; for(int i=0;i<3;i++)p[i]=first_word(c[11+i],side[i],&ok); bad|=!ok; auto put=[](Word*d,const K*v,int n){memcpy(d,v,16*n);};
 memcpy(o.statement,x.digest,32); memcpy(o.digest,stub.digest,sizeof o.digest); KV G[4],U[26]; K t=sum_weights(a,e,p,G,U),y[1664]; put(&o.target,&t,1); put(o.product,b.l.late,2);
 Word*m=o.sent; auto pads=[&](int k){int n=s.pad_at[k+1]-s.pad_at[k]; put(m,&b.word[s.pad_at[k]],n); m+=n;}; // a value sent weighs what its pad weighs
 for(int k=0;k<VECTORS;k++){pads(k); if(k<2)pads(6+k); if(k==5)pads(8); if(k==2)y[0]=sm(sm(b.l.late[1],q.z.last.scale),q.z.chi[0]),y[1]=b.l.late[2],put(m,y,2),m+=2;} pads(9); pads(10); put(m,b.l.late+3,2);
 for(int i=0;i<s.stream;i++){K rho=sm(b.wa[i%64],e.rounds[s.stream_call+i/64]); for(int k=0;k<9;k++)t=sm(rho,b.l.port[k]),put(o.port+9*i+k,&t,1);}
 put(o.x1,&lagrange(p[0],NP1)[0],NP1); put(o.x2,&lagrange(p[1],NP2)[0],NP2); put(o.x3,&lagrange(p[2],a.np3)[0],a.np3); for(int i=0;i<4;i++)kv2aos(G+i,y),put(o.gate+64*i,y,64); for(int i=0;i<26;i++)kv2aos(U+i,y),put(o.entry+64*i,y,64);
 Vec la=lagrange(p[0],64),lb=lagrange(p[1],32),lc=lagrange(p[2],a.m3); lc.resize(192); Masks k; k.shape(a); K l0[3]={la[0],lb[0],lc[0]};
 for(int i=0;i<3;i++){K g=sm(p[i],p[i]); g=sm(sm(g,g),p[i]); t=sm(l0[(i+1)%3],l0[(i+2)%3]); for(int j=k.from[i];j<k.from[i+1];j++)put(o.psi+j,&t,1),t=sm(t,g);}
 int g=a.wide_group(); K wide=sm(la[0],sm(lb[g&31],lc[g>>5])); TablePoint at={&la[0],&lb[0],&lc[0],&wide,&lc[a.m3-1],p}; return bad|table_weights(c[0].m,c[14].m,c[15].m,&at,&o.table);}
