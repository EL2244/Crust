// equations.h: the static and late equations of Section 5, under the weights lambda of round 11
#pragma once
#include "layout.h"
// The statement, as the equations read it. Only the public part of w is read. formal.h has the same calls on indeterminates.
#ifndef FORMAL
struct Statement{const World*w; const Records*r; u8 type[32],digest[32];
 int batches()const{return w->batches.size();} int contents()const{return w->contents.size();}                       // how far the loops over B and L run
 Bit in_table(int k)const{return k<batches();} Bit past_table(int k)const{return k>=batches();} Bit listed(int i)const{return i<contents();} Bit named(int i)const{return listed(i)&&w->slips[i].named;}
 Bit first(int k,int i)const{return r->first[k]>>i&1;} Bit up_size(int k,int i)const{return up(total(w->batches[k]))>>i&1;} Bit height_1(int k,int i)const{return w->batches[k].height+1>>i&1;} Bit past_depth(int k,int i)const{return i>=w->batches[k].depth;}
 K top()const{return k64(w->top);} K size_height(int k,int c)const{return k64(w->batches[k].size[c]|w->batches[k].height<<16);}
 K root(int k,int p)const{return kfromb(((u16*)w->batches[k].root[0])[p]);} K d1(int i,int p)const{return kfromb(((u16*)w->slips[i].d1)[p]);}
 K batch_label(int k,int h)const{return load16(r->batch[k].name+16*h);} K content_label(int i,int h)const{return load16(r->content[i].name+16*h);}
 K window(int e,int k)const{return load16(w->window[e].data()+16*k);} K anchor(int e)const{return k64(w->lo+e);}};
static K port_word(const u8*port,int p,int n){K t=K0; memcpy(&t,port+2*p,2*n); return t;} // n symbols from p
static K key_abscissa(u32 ex){return k64(ex);}
#endif
struct Claim{K scale=K1,constant=K0; Vec pad;};                               // scale * (first value) + constant + <pad, pads>
// The challenges of rounds 2 to 10, and what follows from them and from the messages
struct Side{K ta[64],tb[64],m[TUPLE],sigma[8],chi[6],end[4]; Claim fold,slot,anchor,last; Vec gamma,row0,col0,row,col,window_row,window_col; FinalFolds final; u32 ex[LINES]; K ey[LINES][2];
 K theta_content(int i)const{return sm(ta[i%64],tb[i/64]);} K theta_card(int n)const{return n?sm(ta[n%64],tb[32+n/64]):K0;}
 K at0(int p,int d0)const{return sm(row0[p/d0],col0[p%d0]);} K at(int p,int d)const{return sm(row[p/d],col[p%d]);}};
enum Part{SLOT=1,CARD_HASH=2,CARD_BITS=4,CONTENT_BITS=8,OCTETS=16,STREAM=32,LATE_SLOTS=64,LATE_LAST=128,ENDS=256,KEYS=512,EVERY=1023};
struct Lambda{KV call[4],data; K product[2][4],linear[2][4],zero[2][4],misc[8],position[PATH],port[12],late[8],key[LINES][2],fill[54];};

struct Builder{const Shape&s; const Statement&x; const Side&z; const u8*port; Equations&q; Lambda l; K wa[64],uf[2][64],wa_sum; Vec word; int parts;
 struct Form{Pattern p[2]; void a(int i,K w){p[i/512].add(i%512/64,i%64,w);} void b(int i,K w){p[i/512].add(8+i%512/64,i%64,w);} void word(int k,K w){p[k/4].word(16+2*(k%4),w);} void small(int i,K w){p[0].add(24,i,w);}};
 struct Placed{int p[2];}; Placed place(Form&f){Placed o; for(int r=0;r<2;r++){o.p[r]=f.p[r].lanes?q.patterns.size():-1; if(f.p[r].lanes)f.p[r].close(),q.patterns.push_back(f.p[r]);} return o;}
 void put(int group,const Placed&f,const KV&rho){for(int r=0;r<2;r++)if(f.p[r]>=0)q.lin.push_back({group+r,rho,f.p[r]});}
 template<class Fn> void cards(Form&f,Fn weight){Placed p=place(f); for(int b=0;b<s.cb;b++){K r[64]; for(int a=0;a<64;a++)r[a]=weight(64*b+a); KV rho=planes(r); if(knz(&rho))put(s.card_row+2*b,p,rho);}}
 template<class Fn> void contents(Form&f,Fn weight){Placed p=place(f); for(int b=0;b<s.lb;b++){K r[64]; for(int a=0;a<64;a++)r[a]=weight(64*b+a); put(s.content_row+s.content_rows*b,p,planes(r));}}
 static K at(const K(*c)[4],int p){return sm(c[p/512][p%64/16],kg(tau(p&15),1<<p%512/64));} // the weight of place p within its quarter of a row
 void constant(K c){q.target=kx(q.target,c);}
 K coin(int i){return SC(&q.coins,i);} K call_weight(int J){return q.rounds[J];}
 void io(int J,int out,const K*w,const KV*rho=0){if(!rho)for(auto&f:q.io)if(f.common&&f.call==J&&f.out==out){for(int p=0;p<72;p++)f.w[p]=kx(f.w[p],w[p]); return;} Equations::Io f={J,out,rho?*rho:q.coins.wa,!rho}; memcpy(f.w,w,sizeof f.w); q.io.push_back(f);}
 // the block absorbed by call J is zero on symbols [zero, 64), lane 16 is pad from symbol mid on, and the capacity is carried or zero
 void frame(int J,bool chained,int zero,int mid,u64 pad){K w[72]={},c=call_weight(J),m=sm(c,coin(sUM)); for(int p=zero;p<64;p++)w[p]=sm(c,uf[0][p]); for(int i=mid;i<4;i++)w[64+i]=sm(m,tau(2*i)); for(int k=0;k<4;k++)w[68+k]=sm(c,coin(sUC+k));
  io(J,0,w); if(chained)io(J-1,1,w); constant(sm(wa_sum,sm(m,k64(pad))));}
 void copy(int J,int half){K w[72]={},v[72]={}; for(int p=0;p<32;p++)w[32*half+p]=v[p]=sm(call_weight(J),uf[0][32*half+p]); io(J,0,w); io(J-1,1,v);} // that half of the input is the previous output
 void one_hot(Form&f,int o,int n,int parity,bool table=0){for(int i=0;i<n;i++){K w=at(l.linear,o+i); f.b(o+i,w); if(i)f.a(o+i-1,w),f.b(o+i-1,w); if(table)f.a(o+i,IF(x.past_table(i),at(l.zero,o+i)));} K w=sm(l.misc[0],basis(parity)); f.a(o+n-1,w); f.b(o+n-1,w);}
 template<class Fn> void pick(Form&f,int o,Fn value){for(int i=0;i<x.batches();i++)f.a(o+i,IF(x.in_table(i),value(i)));}
 // a borrow chain of x - y in n places from o; y(i, w) puts w on bit i of y. Returns the weight on the last borrow.
 template<class Fn> K chain(Form&f,int o,int n,int first,Fn y){K w=sm(l.misc[0],basis(first)); f.b(o,w); y(0,w); for(int i=0;i<n;i++){w=at(l.product,o+i); f.b(o+i,w); y(i,w); if(i+1<n)f.b(o+i+1,w),y(i+1,w);} return w;}
 K card_weight(int n){return sm(wa[n%64],kget(&l.data,32+n/64));} K content_weight(int i){return sm(wa[i%64],kget(&l.data,i/64));}
 void products(int group,int rows,K g){for(int r=0;r<rows;r++){Equations::And f={group+r,scaled(q.coins.wa,g)}; memcpy(f.c,l.product[r],64); q.ands.push_back(f);}}

 void card_hashes(){static const Card dead={}; u8 zero_root[64]; climb(dead,zero_root); auto root=[&](auto symbol){K y=K0; for(int p=0;p<32;p++)y=kx(y,sm(uf[1][p],symbol(p))); return y;};
  Form f; pick(f,s.oF,[&](int i){return root([&](int p){return x.root(i,p);});}); K r0=root([&](int p){return kfromb(((u16*)zero_root)[p]);}); f.a(s.oFinal,r0); for(int e=0;e<PATH;e++)f.a(s.oPosition+e,l.position[e]); cards(f,[&](int n){return card_weight(n);});
  Pattern bit; bit.add(25,20,K1); bit.close(); int pb=q.patterns.size(); q.patterns.push_back(bit);
  for(int b=0;b<s.cb;b++){int J=s.card_call+CARD_CALLS*b; K g=kget(&l.data,32+b),w[72]={}; for(int k=0;k<4;k++)frame(J+k,k,k<3?64:HDL%128/2,0,k<3?0:MIDC[17]); frame(J+4,0,64,0,MIDC[18]); copy(J+4,0);
   for(int e=0;e<PATH;e++)frame(J+5+e,0,64,0,MIDC[5]),q.link[J+5+e]=call_weight(J+5+e),q.lin.push_back({4*(J+5+e),scaled(q.coins.wa,sm(g,l.position[e])),pb});
   for(int p=0;p<32;p++)w[p]=sm(g,uf[1][p]); io(J+CARD_CALLS-1,1,w); constant(sm(sm(g,wa_sum),r0));}}
 void card_bits(){Form f,order,before,live,live_before,top,off; auto mu=[&](int k){return sm(l.misc[0],basis(k));};
  one_hot(f,s.oU,s.d0,0); one_hot(f,s.oV,s.d0,1); one_hot(f,s.oF,s.batches,2,1); one_hot(f,s.oP,s.batches,3,1); for(int k=0;k<4;k++)f.a(s.oFinal,mu(k));
  auto key=[&](Form&g){return [&](int i,K w){if(i<PATH)g.a(s.oPosition+i,w); else pick(g,s.oF,[&](int k){return IF(x.first(k,i-PATH),w);});};};
  auto size=[&](int i,K w){pick(f,s.oF,[&](int k){return IF(x.up_size(k,i),w);});}; auto height=[&](int i,K w){pick(f,s.oF,[&](int k){return IF(x.height_1(k,i),w);});};
  K last=chain(f,s.oOrder,17,4,key(f)),one=last,one_order=K0; f.b(s.oFinal,last); chain(f,s.oSize,16,5,size); chain(f,s.oHeight,4,6,height);
  for(int i=0;i<17;i++){K w=at(l.linear,s.oOrder+i); order.a(s.oOrder+i,w); order.b(s.oOrder+i,w); key(order)(i,w); key(before)(i,w); one_order=kx(one_order,w);}
  for(int i=0;i<20;i++){int p=s.oSize+i; K w=at(l.linear,p); f.a(p,w); f.b(p,w); f.small(i,w); if(i<16)size(i,w); else height(i-16,w); one=kx(one,w);}
  K w=at(l.linear,s.oLive); f.a(s.oLive,w); f.a(s.oFinal,w); live.b(s.oLive,l.misc[1]); live_before.a(s.oFinal,l.misc[1]);
  for(int i=0;i<PATH;i++){w=at(l.linear,s.oPosition+i); f.b(s.oPosition+i,w); pick(f,s.oF,[&](int k){return IF(x.past_depth(k,i),w);}); top.a(s.oPosition+i,sm(l.misc[2],basis(16+i)));}
  pick(top,s.oF,[&](int k){return sm(l.misc[2],k64(k));}); top.a(s.oFinal,sm(l.misc[2],basis(32))); off.a(s.oFinal,l.misc[2]); int all=64*s.cb;
  cards(f,[&](int n){return card_weight(n);}); cards(order,[&](int n){return kand(n>1,card_weight(n));}); cards(before,[&](int n){return n>0&&n+1<all?card_weight(n+1):K0;});
  cards(live,[&](int n){return kand(n>0,card_weight(n));}); cards(live_before,[&](int n){return n+1<all?card_weight(n+1):K0;}); cards(top,[&](int n){return kand(!n,card_weight(n));}); cards(off,[&](int n){return kand(n>=s.cards,card_weight(n));});
  for(int n=0;n<all;n++){K c=kx(one,n>1?one_order:last); if(n)c=kx(c,l.misc[1]); else c=kx(c,kx(kx(mu(0),kx(mu(1),mu(3))),sm(l.misc[2],kx(x.top(),basis(32))))); constant(sm(c,card_weight(n)));}
  for(int b=0;b<s.cb;b++)products(s.card_row+2*b,2,kget(&l.data,32+b));}
 void content_bits(){Form f; one_hot(f,s.oU,s.d0,0); one_hot(f,s.oV,s.d0,1); one_hot(f,s.cP,s.batches,2,1); one_hot(f,s.cG,SIDE,3); one_hot(f,s.cH,SIDE,4);
  contents(f,[&](int i){return content_weight(i);}); for(int i=0;i<64*s.lb;i++)constant(sm(content_weight(i),sm(l.misc[0],kx(IF(x.listed(i),k64(7)),IF(x.named(i),k64(24)))))); for(int b=0;b<s.lb;b++)products(s.content_row+s.content_rows*b,s.content_rows,kget(&l.data,b));}
 void octets(){for(int b=0;b<s.lb;b++){int J=s.octet_call+2*b; K w[72]={},r[64]; frame(J,0,64,2,TAG_AC); for(int p=16;p<32;p++)w[p]=sm(call_weight(J),uf[0][p]); io(J,0,w); frame(J+1,0,64,2,TAG_AF); copy(J+1,1);
   memset(w,0,sizeof w); memcpy(w,uf[1],16*D1/2); for(int a=0;a<64;a++){int i=64*b+a; r[a]=IF(x.named(i),sm(wa[a],call_weight(J+1))); K y=K0; for(int p=0;p<D1/2&&!kz(r[a]);p++)y=kx(y,sm(w[p],x.d1(i,p))); constant(sm(y,r[a]));} KV rho=planes(r); io(J+1,1,w,&rho);}}
 void stream(){int J0=s.stream_call,all=64*s.stream_groups,used=32+s.ce/2; auto rho=[&](int c){return sm(wa[c%64],call_weight(J0+c/64));}; K w[72],r[64],v[72];
  for(int p=0;p<72;p++)w[p]=p<64?uf[0][p]:p<68?sm(coin(sUM),tau(2*(p-64))):coin(sUC+p-68),v[p]=p<68?sm(l.port[p/8],tau(2*(p&7))):K0;
  auto family=[&](int J,int out,const K*w,auto weight){for(int a=0;a<64;a++)r[a]=weight(64*(J-J0)+a); KV k=planes(r); if(knz(&k))io(J,out,w,&k);};
  for(int J=J0;J<J0+s.stream_groups;J++){family(J,0,w,[&](int c){return kand(c>0,rho(c));}); family(J,1,w,[&](int c){return c+1<all?rho(c+1):K0;}); family(J,1,v,[&](int c){return kand(c<used/68,rho(c));});}
  for(int p=used%68;p<72;p++)v[p]=K0; family(J0+used/68/64,1,v,[&](int c){return kand(c==used/68,rho(c));});
  memset(w,0,256); family(J0,0,w,[&](int c){return kand(!c,rho(c));}); constant(sm(rho(0),sm(coin(sUM),k64(TAG_ST))));
  auto symbol=[&](int p){return sm(rho(p/68),sm(l.port[p%68/8],tau(2*(p%68&7))));}; for(int c=0;68*c<used;c++){K y=K0; for(int k=0;k<9&&68*c+8*k<used;k++)y=kx(y,sm(port_word(port,68*c+8*k,std::min({8,68-8*k,used-68*c-8*k})),l.port[k])); constant(sm(y,rho(c)));}
  auto small=s.small_symbols(); Form om,a,b,c; om.word(C_OMEGA,K1); a.a(s.oFinal,K1); pick(a,s.oF,[&](int k){return k64(k<<1);}); for(int i=0;i<PATH;i++)b.a(s.oPosition+i,basis(i));
  for(int i=0;i<s.d0;i++)a.a(s.oU+i,k64((i&63)<<10)),b.a(s.oU+i,k64(i>>6<<15)),b.a(s.oV+i,k64(i<<8)),c.a(s.oU+i,k64(i)),c.a(s.oV+i,k64(i<<8));
  cards(om,[&](int n){return n<s.cards?symbol(s.omega_symbol(n)):K0;}); cards(a,[&](int n){return n<s.cards?symbol(small[2*n]):K0;}); cards(b,[&](int n){return n<s.cards?symbol(small[2*n+1]):K0;}); contents(c,[&](int i){return i<s.contents?symbol(small[2*s.cards+i]):K0;});}
 void slot(){const C2*c=&q.coins; K lt=coin(sLT),wb[64],uz[64]; kv2aos(&c->wb,wb); for(int e=0;e<26;e++)q.wide_lin[e]=scaled(c->uz,sm(lt,wb[32+e])); kv2aos(q.wide_lin+25,uz); q.wide_lin[25]=masked(q.wide_lin[25],MC25);
  for(int j=0;j<16;j++){Pattern p; for(int b=0;b<128;b++)p.add(b/64,b%64,kget(&EPC[j][b/64],b%64)); p.close(); K r[64]={}; r[j-4&15]=coin(sL4); r[16+(j-8&15)]=coin(sLP); q.lin.push_back({s.word_row,planes(r),(int)q.patterns.size()}); q.patterns.push_back(p);} // the hints' bits
  for(int h=0;h<HINTS;h++)word[h]=uz[h<16?4+h:8+h]; Form f; f.word(C_OMEGA,kx(coin(sLA+40),coin(sOM))); cards(f,[&](int n){return kand(!n,K1);});}
 void words(){for(int k=0;k<12;k++){Pattern p; p.word(2*k,K1); p.close(); for(int g=0;WORDS_A_GROUP*g+64*k<s.words;g++)q.lin.push_back({s.word_row+g,planes(&word[WORDS_A_GROUP*g+64*k]),(int)q.patterns.size()}); q.patterns.push_back(p);}}
 void late();
 Builder(const Shape&s,const Statement&x,const Side&z,const u8*port,const Coin&lambda,const Nd*top,Equations&q,int parts=EVERY):s(s),x(x),z(z),port(port),q(q),word(s.words+64),parts(parts){
  q=Equations(); cx(&lambda,&q.coins,12288); cx(&lambda,&q.coins.lf,1024,20); cx(&lambda,&l,sizeof l,32); kv2aos(&q.coins.wa,wa); for(int h=0;h<2;h++)kv2aos(q.coins.UF+h,uf[h]); wa_sum=sum(wa,64);
  q.top=top; q.target=K0; q.rounds.resize(s.calls); q.link.assign(s.calls,K0); memcpy(q.link_coin,l.misc+4,64); memset((void*)q.wide_lin,0,sizeof q.wide_lin); memset(q.products,0,sizeof q.products);
  for(int J=0;J<s.calls;J++)q.rounds[J]=J<GROUPS_TOP?kget(&q.coins.wb,J):sm(kget(l.call+(J>>6&3),J&63),J<256?K1:l.misc[3]); q.phases(); for(int c=0;c<SLOTS;c++)SC(&q.coins,sLA+5*c+4)=K0;
  q.slot=parts&SLOT; int first=q.slot?GROUPS_TOP:0; constant(sm(sm(wa_sum,phase_constant(q)),sum(&q.rounds[first],s.calls-first)));
  if(parts&SLOT)slot(); if(parts&CARD_HASH)card_hashes(); if(parts&CARD_BITS)card_bits(); if(parts&CONTENT_BITS)content_bits(); if(parts&OCTETS)octets(); if(parts&STREAM)stream(); late(); words();}};
#include "late.h"
