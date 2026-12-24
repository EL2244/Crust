// layout.h: the shape of a cap, the places of its rows, and the witness written into them
#pragma once
#include "folds.h"
#include "sumcheck.h"
enum{LINES=7,KEY_BITS=17,TUPLE=10,SIDE=64,HINTS=32,W_SLOPE=HINTS,W_ETA=W_SLOPE+2*LINES,W_PAD=W_ETA+4,WORDS_A_GROUP=768,CARD_CALLS=13};
static int root_up(int x){int d=1; while(d*d<x)d++; return d;}
struct Shape{int contents,cards,batches=320; // bounds on |L| and N + 1; V10' bounds |B|
 int d0,d,cb,lb,card_call,octet_call,stream_call,stream_groups,calls,card_row,content_row,content_rows,word_row,groups,ce,stream,pads,words,pad_at[12];
 int oU,oV,oF,oP,oOrder,oFinal,oLive,oSize,oHeight,oPosition,cP,cG,cH; // places among the products of a card and of a content
 Shape(int n,int m):contents(n),cards(m){int j=batches; d0=root_up(SLOTS*m+2); d=root_up(2*n+2*(m-1)+6); cb=(m+63)/64; lb=(n+63)/64; ce=2*n+20*m; stream=(64+ce+135)/136;
  card_call=GROUPS_TOP; octet_call=card_call+CARD_CALLS*cb; stream_call=octet_call+2*lb; stream_groups=(stream+63)/64; calls=stream_call+stream_groups;
  oU=0; oV=d0; oF=2*d0; oP=oF+j; oOrder=oP+j; oFinal=oOrder+17; oLive=oFinal+1; oSize=oLive+1; oHeight=oSize+16; oPosition=oHeight+4; cP=2*d0; cG=cP+j; cH=cG+SIDE; content_rows=(cH+SIDE+511)/512;
  // padded messages: six switch rounds, two for the slots, one for the anchors, two for the last sum
  int len[11]; for(int k=0;k<6;k++)len[k]=2*LENGTH[k]-2; len[6]=len[7]=2*d0-2; len[8]=2*SIDE-2; len[9]=len[10]=2*d-2; pad_at[0]=W_PAD; for(int k=0;k<11;k++)pad_at[k+1]=pad_at[k]+len[k]; words=pad_at[11]; pads=words-W_PAD;
  card_row=4*calls; content_row=card_row+2*cb; word_row=content_row+content_rows*lb; groups=word_row+(words+WORDS_A_GROUP-1)/WORDS_A_GROUP;
  if(oPosition+PATH>1024||n>2048||m>1025||d>128){puts("no such shape");exit(1);}}
 // the stream after the tag: omega of card n fills a 16-byte word of lanes 0-15; the 16-bit symbols fill what is left, in order
 int omega_symbol(int n)const{n+=4; return n/8*68+n%8*8;}
 std::vector<int> small_symbols()const{std::vector<int> s; for(int p=0;(int)s.size()<contents+2*cards;p++)if(p%68>=64||p/68*8+p%68/8>=cards+4)s.push_back(p); return s;}
 // pairs of the last sum
 int pair_fold(int n)const{return n-1;} int pair_slot(int child)const{return cards-1+child;} int pair_anchor(int i)const{return 2*(cards-1)+contents+i;} int pair_top(int c)const{return 2*(cards-1+contents)+c;} int pair_mask(int k)const{return pair_top(SLOTS)+k;}};

// What a child picks and copies. slot: position 4 n + c in the grid, or -1
struct Pick{int slot=-1,parent=-1,size=0,height=0,anchor=-1; K nv=K0;};
struct Witness{World w; std::vector<Pick> content,card; std::vector<Slip> slips; std::vector<std::array<u8,64>> roots; K key[2],slope[LINES][2]; Vec word; std::vector<u8> port;}; // port: tg | ce
static void pick_all(Witness&t){World&w=t.w; auto of=[&](Arrow a){Pick p; auto&c=w.cards[a.card]; p.slot=SLOTS*a.card+a.slot; p.parent=c.batch; p.size=w.batches[c.batch].size[a.slot]; p.height=w.batches[c.batch].height; p.nv=c.v.nv[a.slot]; return p;};
 t.content.clear(); t.card.assign(1,Pick()); t.card[0].size=0xffff; t.card[0].height=15; t.slips=w.slips; t.roots.assign(w.slips.size(),{});
 for(size_t i=0;i<w.contents.size();i++){t.content.push_back(of(w.content_arrow[i])); if(w.slips[i].named)t.content[i].anchor=w.slips[i].anchor-w.lo,t.roots[i]=w.window[t.content[i].anchor]; else t.slips[i]=Slip();}
 for(size_t n=1;n<w.cards.size();n++)t.card.push_back(of(w.card_arrow[n]));}

// One or two rows with 512 products each: lanes 0-7 times lanes 8-15. Lanes 16-23 hold four field elements, lane 24 small numbers.
struct Rows{u64 l[2][25]={}; void a(int p,int b){l[p/512][p%512/64]|=(u64)b<<p%64;} void b(int p,int x){l[p/512][8+p%512/64]|=(u64)x<<p%64;} void word(int k,K x){memcpy(&l[k/4][16+2*(k%4)],&x,16);}
 void one_hot(int o,int n,int i){if(i<0)return; a(o+i,1); for(int k=i+1;k<n;k++)b(o+k,1);}
 int borrow(int o,int n,u32 x,u32 y){int c=0; for(int i=0;i<n;i++){int p=~x>>i&1^c,q=y>>i&1^c; a(o+i,p); b(o+i,q); c^=p&q;} return c;}}; // of x - y
enum{C_OMEGA=SLOTS,C_COPY};
static void run_calls(Array&a,int J){for(int o=0;o<8;o++){auto io=a.io+64*J+8*o; V S[32],t[8],*p=a.group(4*J)+o; for(int h=0;h<4;h++){for(int u=0;u<8;u++)t[u]=VL(io[u][0]+8*h); tq8(t,S+8*h);}
  for(int r=0;r<HR;r++){rd8(S); if(r%3==0){for(int l=0;l<25;l++)p[8*l]=l2p(S[l]); p[200]=_mm512_movm_epi8(1ULL<<r/3); p+=208;} S[0]=vx(S[0],_mm512_set1_epi64(RCi(r)));}
  for(int h=0;h<4;h++){tq8(S+8*h,t); for(int u=0;u<8;u++)VS(io[u][1]+8*h,t[u]);}}}
static u32 order_key(const Card&c,const Records&r){return 256*r.first[c.batch]+c.v.position;}
static u16 card_symbol(int h,const Card*c,const Pick&p,int d0){int u=p.slot<0?0:p.slot/d0,v=p.slot<0?0:p.slot%d0; return h?(c?c->v.position:0)|v<<8|u>>6<<15:(c?1|c->batch<<1:0)|(u&63)<<10;}
// Writes every row but the masks. t.word holds slopes, masks eta and pads; the hints and the ports are written here. Returns Check's verdict on the top.
static int fill(const Shape&s,Witness&t,const Records&r,const Nd*top,Array&a){World&w=t.w; memset(a.rows,0,(a.groups+3L)*208*64); memset(a.io,0,64L*a.calls*512); auto in=[&](int J,int lane){return a.io[64*J+lane][0];};
 static NBody*b; int bad; open_node(top,w.body.data(),w.body.size(),b,&bad); Lay*L=NODE->get(GROUPS_TOP,top); for(int i=0;i<NODE->nc;i++)memcpy(a.io[L->m[i]][0],b->In[i],200);
 static KV v[WM][26]; NODE->wide(top,b,v); K h[64]; kv2aos(v[0]+25,h); for(int z=0;z<HINTS;z++)t.word[z]=h[z<16?4+z:8+z]; kmz(v[0]+25,MC25,v[0]+25); memcpy((void*)a.wide,v[0],sizeof a.wide);
 int N=w.cards.size(),n=w.contents.size(); static const Card dead={};
 for(int k=0;k<64*s.cb;k++){bool on=k<N; const Card&c=on?w.cards[k]:dead; Pick p=on?t.card[k]:Pick(); u64 x[CARD_CALLS][25]; u8 d[64]; climb(c,d,x); for(int e=0;e<CARD_CALLS;e++)memcpy(in(s.card_call+CARD_CALLS*(k/64)+e,k%64),x[e],200);
  Rows o; const Batch&e=w.batches[c.batch]; if(p.slot>=0)o.one_hot(s.oU,s.d0,p.slot/s.d0),o.one_hot(s.oV,s.d0,p.slot%s.d0); o.one_hot(s.oF,s.batches,on?c.batch:-1); o.one_hot(s.oP,s.batches,p.parent);
  u32 key=on?order_key(c,r):0; int less=o.borrow(s.oOrder,17,k<2?key:k<=N?order_key(w.cards[k-1],r):0,key); o.a(s.oFinal,on); o.b(s.oFinal,less^1^(k<2)); o.a(s.oLive,on); o.b(s.oLive,k>N);
  o.borrow(s.oSize,16,p.size,on?up(total(e)):0); o.borrow(s.oHeight,4,p.height,on?e.height+1:0); for(int i=0;i<PATH;i++)o.a(s.oPosition+i,c.v.position>>i&1),o.b(s.oPosition+i,on&&i>=e.depth);
  for(int i=0;i<SLOTS;i++)o.word(i,c.v.nv[i]); o.word(C_OMEGA,c.v.omega); o.word(C_COPY,p.nv); o.l[0][24]=p.size|p.height<<16; for(int i=0;i<50;i++)a.set_lane(s.card_row+2*(k/64)+i/25,i%25,k%64,o.l[i/25][i%25]);}
 for(int i=0;i<64*s.lb;i++){Pick p=i<n?t.content[i]:Pick(); Slip q=i<n?t.slips[i]:Slip(); u8 z[64]={}; u64 d[25]; slip_calls(q,i<n?t.roots[i].data():z,d,in(s.octet_call+2*(i/64),i%64),in(s.octet_call+2*(i/64)+1,i%64));
  Rows o; if(p.slot>=0)o.one_hot(s.oU,s.d0,p.slot/s.d0),o.one_hot(s.oV,s.d0,p.slot%s.d0); o.one_hot(s.cP,s.batches,p.parent); if(p.anchor>=0)o.one_hot(s.cG,SIDE,p.anchor/SIDE),o.one_hot(s.cH,SIDE,p.anchor%SIDE);
  o.word(0,p.nv); o.l[0][24]=p.height<<16; for(int k=0;k<25*s.content_rows;k++)a.set_lane(s.content_row+s.content_rows*(i/64)+k/25,k%25,i%64,o.l[k/25][k%25]);}
 u64 st[25]={}; memcpy(st,t.key,32); st[16]=TAG_ST; t.port.assign(136*64*s.stream_groups,0); for(int c=0;c<64*s.stream_groups;c++)kpf(st,in(s.stream_call,c)),memcpy(&t.port[136*c],st,136);
 auto small=s.small_symbols(); u16*sy=(u16*)t.port.data(); for(int k=0;k<s.cards;k++){const Card*c=k<N?&w.cards[k]:0; Pick p=c?t.card[k]:Pick(); for(int e=0;e<8&&c;e++)sy[s.omega_symbol(k)+e]^=((u16*)&c->v.omega)[e]; for(int e=0;e<2;e++)sy[small[2*k+e]]^=card_symbol(e,c,p,s.d0);}
 for(int i=0;i<n;i++){int p=t.content[i].slot; if(p>=0)sy[small[2*s.cards+i]]^=p/s.d0|p%s.d0<<8;} t.port.resize(64+s.ce);
 for(int J=0;J<a.calls;J++)run_calls(a,J);
 for(int k=0;k<N;k++)for(int e=0;e<PATH;e++){int g=4*(s.card_call+CARD_CALLS*(k/64)+5+e); a.set_lane(g,25,k%64,1|(u64)(w.cards[k].v.position>>e&1)<<20);}
 for(int i=0;i<s.words;i++)for(int e=0;e<2;e++)a.set_lane(s.word_row+i/WORDS_A_GROUP,2*(i%WORDS_A_GROUP/64)+e,i%64,((u64*)&t.word[i])[e]); return bad;}
static void wide_bits(Array&a){for(int h=0;h<2;h++)for(int l=0;l<26;l++)for(int o=0;o<8;o++)a.group(h-2)[8*l+o]=a.wide[l].p[8*h+o];}
