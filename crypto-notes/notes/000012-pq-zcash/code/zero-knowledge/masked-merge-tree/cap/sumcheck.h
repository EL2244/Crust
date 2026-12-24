// sumcheck.h: the array, its equations, and the masked sumcheck of rounds 12-14 on the node's gates.
// Cell (a, i, n) of the grid 64 x 32 x m3 holds row a of group 32 n + i. Call group J is the groups 4 J .. 4 J + 3: 64 hash calls of four rows.
// After the bit groups comes one group whose row 0 is the wide cell. The last n is the mask's.
// Lane 25 of a row: 0-3 select the rounds, 20-23 are read by gates 220-233, 40-50 are masks, 51-55 are spare.
#pragma once
#include "batch.h"
#include "algebra.h"
#include "table.h"
enum{GATES=256,G_FW=0,G_BK=72,G_FWQ=160,G_BKQ=204,G_SWITCH=220,G_AND=228,NP1=316,NP2=156};
struct Array{int calls,groups,m3,np3,delta; V*rows; u64(*io)[2][32]; KV wide[26]; // io: input and output state of each call
 Array(int c,int g):calls(c),groups(g),m3(g/32+2),np3(5*(m3-1)+1),delta(63+31+m3-1){rows=(V*)big((g+3L)*208*64); io=(u64(*)[2][32])big(64L*c*512);}
 V*group(int g)const{return rows+(g+2L)*208;} int wide_group()const{return groups;}
 u64 lane(int g,int l,int a)const{return _mm512_test_epi8_mask(group(g)[8*l+a/8],_mm512_set1_epi8(1<<a%8));}
 void set_lane(int g,int l,int a,u64 x){V&p=group(g)[8*l+a/8],b=_mm512_set1_epi8(1<<a%8); p=_mm512_or_si512(_mm512_andnot_si512(b,p),_mm512_maskz_mov_epi8(x,b));}};

// All equations at once, under their weights: the sum over the grid is target. rho is a weight for each row of a group.
struct Pattern{KV w[26]; u32 lanes=0; K e[26][64]={}; void add(int lane,int z,K x){e[lane][z]=kx(e[lane][z],x); lanes|=1u<<lane;}
 void word(int lane,K x){for(int b=0;b<128;b++)add(lane+b/64,b%64,sm(x,basis(b)));} void close(){for(int l=0;l<26;l++)if(lanes>>l&1)aos2kv(e[l],w+l);}};
struct Equations{C2 coins; const Nd*top; K products[SLOTS]; // the slot that checks the top, on call groups 0..30, under these coins; weights on J'(z_c)
 Vec rounds,link; K link_coin[4];                           // by call group, times coins.wa: a call is right; the previous call's output is the half that entry 1620 names
 struct Io{int call,out; KV rho; bool common; K w[72];};    // weights on the 72 symbols of an input or output; common: rho is coins.wa
 struct And{int group; KV rho; K c[4];};                    // gates 228-231
 struct Lin{int group; KV rho; int pattern;};               // entries of a row
 std::vector<Io> io; std::vector<And> ands; std::vector<Lin> lin; std::vector<Pattern> patterns; KV wide_lin[26]; K target; bool slot=true;
 int phase[4]; void phases(){for(int s=0;s<4;s++){Pattern p; for(int z=0;z<4;z++)p.add(25,z,kg(SC(&coins,sUS+s),1<<z)); p.close(); phase[s]=patterns.size(); patterns.push_back(p);}}};

// The weights of a slot, handed over call by call: rate(call, out, 64 symbols), rest(call, out, first, symbols of lane 16 and of the capacity)
struct CallSink:Sink{virtual void rate(int cl,int out,const KV*w)=0; virtual void rest(int cl,int out,int k,const K*m,int n)=0;
 void hv(int cl,int out,int h,K s,int u){K a[64]={}; KV x,y; for(int k=0;k<4;k++){K t=sm(s,SC(c,u+k)); for(int i=0;i<8;i++)a[32*(h&1)+8*k+i]=t;} aos2kv(a,&x); km(&x,&T8,&y); rate(cl,out,&y);}
 void vec(int cl,int out,const KV*w,const K*m){int p=out?-1:L->prev[cl]; if(w){rate(cl,out,w); if(p>=0)rate(p,1,w);} if(m){rest(cl,out,0,m,4); if(p>=0)rest(p,1,0,m,4);}}
 void word(const Wd&w,const K*W,int k0){int n=64/w.s,E=nex(w); KV x,t,u; for(int k=k0;k<w.B;k++){int e=(k-k0)*n; if(!(e&63))aos2kv(W+e,&x); if(w.s==1)u=x; else{kpz(&x,~0ULL,_mm512_add_epi8(w.s==8?I8:I4,_mm512_set1_epi8(e&63)),&t); km(&t,w.s==8?&T8:&T4,&u);} vec(L->m[w.c0+k],0,&u,0);}
  for(int k=0;k<E;k+=16){K a[64]; for(int i=0;i<64;i++)a[i]=W[n*w.B+(w.s==8?k/2+(i>>3):k+(i>>2))]; aos2kv(a,&x); km(&x,w.s==8?&T8:&T4,&u); kv2aos(&u,a); for(int i=0;i<16&&k+i<E;i++)vec(L->m[w.c0+k+i],0,0,a+4*i);}}
 void run(const C2*c_,const Rec*r,int G){v=0; init(c_,r->ty->get(G,r)); KV ul,t,u; K a[8][64],um[4]; for(int i=0;i<64;i++)a[0][i]=SC(c,sUL+(i>>3&3)); aos2kv(a[0],&t); km(&t,&T8,&ul); for(int i=0;i<4;i++)um[i]=sm(SC(c,sUM),tau(2*i));
  FJ(G){for(int k=0;k<8;k++){kms(rho+j,k<4?um[k]:SC(c,sUC+k-4),&t); kv2aos(&t,a[k]);} for(int i=0;i<64;i++){int cl=64*j+i,p=L->prev[cl],k0=L->mf[cl]?0:4; K m[8]; for(int k=0;k<8;k++)m[k]=a[k][i]; rest(cl,0,k0,m+k0,8-k0); if(p>=0)rest(p,1,k0,m+k0,8-k0);
    if(L->dst[cl]>=0){kms(&ul,kget(rho+j,i),&t); kmz(&t,0xffffffffULL,&u); rate(cl,1,&u); kmz(&t,0xffffffffULL<<32*L->half[cl],&u); vec(L->dst[cl],0,&u,0);}}} r->ty->weights(*this,r);}};
#ifdef FORMAL
struct GroupSink:CallSink{K(*A)[GATES],cell[64*GROUPS_TOP][2][72]; void rate(int cl,int out,const KV*w){for(int i=0;i<64;i++)cell[cl][out][i]=kx(cell[cl][out][i],kget(w,i));} // kept call by call
 void rest(int cl,int out,int k,const K*m,int n){for(int i=0;i<n;i++)cell[cl][out][64+k+i]=kx(cell[cl][out][64+k+i],m[i]);} void fold(const Equations&q,const KV&LA);};
#else
struct GroupSink:CallSink{K(*A)[GATES]; K la[64]; SE le[64]; KV acc[2*GROUPS_TOP]; K more[2*GROUPS_TOP][8][64]; // folded along the rows
 void rate(int cl,int out,const KV*w){KV t; kse(w,le+(cl&63),&t); ka(acc+2*(cl>>6)+out,&t);}
 void rest(int cl,int out,int k,const K*m,int n){for(int i=0;i<n;i++){K&d=more[2*(cl>>6)+out][k+i][cl&63]; d=kx(d,m[i]);}}
 void fold(const Equations&q,const KV&LA){kv2aos(&LA,la); for(int a=0;a<64;a++)sex(la[a],le+a); memset((void*)acc,0,sizeof acc); memset(more,0,sizeof more); PRW=q.products; run(&q.coins,q.top,GROUPS_TOP); PRW=0;
  for(int t=0;t<2*GROUPS_TOP;t++){K*o=A[2*t+(t&1)]+(t&1?G_FW:G_BK),x[64]; kv2aos(acc+t,x); for(int i=0;i<64;i++)o[i]=kx(o[i],x[i]); for(int k=0;k<8;k++){KV y; aos2kv(more[t][k],&y); o[64+k]=kx(o[64+k],dotk(&y,&LA,1));}}}};
#endif

// Weights on gates at the first challenge, group by group. Returns the slot's own constant.
static K fold_gates(const Array&a,const Equations&q,const KV&LA,K(*A)[GATES]){memset(A,0,sizeof*A*(a.groups+1)); const C2*c=&q.coins; K w=dotk(&c->wa,&LA,1),u[3][128]={},y=K0;
 for(int e=0;e<3;e++)for(int p=0;p<72;p++)u[e][p]=sm(w,p<68?sm(SC(c,sUJ+13*e+p/8),tau(2*(p&7))):SC(c,sUJ+13*e+p-59));
 KV U[3][2]; for(int e=0;e<3;e++)load(u[e],128,U[e]);
 for(int J=0;J<a.calls;J++){for(int e=0;e<3;e++){K t[128]; put(U[e],q.rounds[J],128,t); memcpy(A[4*J+e]+G_FW,t,16*72); memcpy(A[4*J+e+1]+G_BK,t,16*72);}
  if(!kz(q.link[J]))for(int e=0;e<4;e++){K x=sm(sm(w,q.link[J]),q.link_coin[e]); for(int k=0;k<3;k++)A[4*J-1][G_FWQ+4*k+e]=x; A[4*J][G_BKQ+e]=A[4*J][G_SWITCH+e]=x;}}
 for(auto&f:q.io){K s=f.common?w:dotk(&f.rho,&LA,1),*o=A[4*f.call+3*f.out]+(f.out?G_FW:G_BK); KV x[2]={planes(f.w),planes(f.w+64,8)}; K t[128]; put(x,s,128,t); for(int p=0;p<72;p++)o[p]=kx(o[p],t[p]);}
 for(auto&f:q.ands){K s=dotk(&f.rho,&LA,1); for(int e=0;e<4;e++)A[f.group][G_AND+e]=kx(A[f.group][G_AND+e],sm(s,f.c[e]));}
 if(q.slot){static GroupSink S; S.A=A; S.fold(q,LA); K l0=kget(&LA,0); for(int p=0;p<P1_;p++)A[a.wide_group()][p]=sm(l0,S.wd[0][p]); y=S.Y;} return y;}
template<class Fn> static void each_linear(const Array&a,const Equations&q,const KV&LA,Fn f){K w=dotk(&q.coins.wa,&LA,1); for(int J=0;J<a.calls;J++)for(int s=0;s<4;s++)f(4*J+s,q.phase[s],sm(w,q.rounds[J])); for(auto&l:q.lin)f(l.group,l.pattern,dotk(&l.rho,&LA,1));}
static K phase_constant(const Equations&q){K u=K0; for(int s=0;s<4;s++)u=kx(u,kg(SC(&q.coins,sUS+s),1<<s)); return u;}
enum{CALLS=1,ANDS=2,ALL=4};
static void gates(const KV*row,int need,KV*o){K S[GATES]={}; KV s[4]; if(need&ALL){sym(row,s); s2a(s,S); memcpy(S+PX_,GX,16*NX); memset(S+P1_,0,16*(GATES-P1_));}
 else{static KQ x[26]; for(int i=0;i<26;i++)*(KV*)(x+i)=row[i]; if(need&CALLS){fwK(x,s); bkK(x,s+2); s2a(s,S); memset(S+PX_,0,16*(GATES-PX_));} if(need&ANDS){anK(x); km(&AN_,&EB,s); VS(S+G_AND,h16(s->p));}} load(S,GATES,o);}

// The masks of Section 6 of the flat ledger's theorems
struct Masks{KV rows[WIDE_MASKS][26]; K q[16][256]; Vec pi[3]; int side[3],from[4],points[3];
 void shape(const Array&a){int s[3]={64,32,a.m3},p[3]={NP1,NP2,a.np3}; from[0]=0; for(int i=0;i<3;i++)side[i]=s[i],points[i]=p[i],from[i+1]=from[i]+s[i]-1;}
 void values(int i){int n=5*(side[i]-1); Vec c(n+1); for(int d=0;d<side[i]-1;d++)for(int e=0;e<6;e++)c[5*d+e]=kx(c[5*d+e],q[e?5*i+e:0][from[i]+d]); pi[i].resize(points[i]+63);
  for(int b=0;b<points[i];b+=64){u8 l[64],h[64]; for(int j=0;j<64;j++)l[j]=WB[b+j],h[j]=WB[b+j]>>8; V L=VL(l),H=VL(h),M=vx(L,gm(H,VB0)); KV s,t; k0(&s);
   for(int j=n;j>=0;j--){kb(c[j],&t); UN for(int p=0;p<16;p+=2){V x=s.p[p],y=s.p[p+1]; s.p[p]=vx3(t.p[p],gm(x,L),gm(y,H)); s.p[p+1]=vx3(t.p[p+1],gm(x,H),gm(y,M));}} kv2aos(&s,&pi[i][b]);}}
 K total(int i){return sum(&pi[i][0],side[i]);}
 void draw(const Array&a,const Coin&tape){shape(a); alignas(64) static K e[1664]; cx(&tape,e,sizeof e,0); table_lanes(e,rows[0]); cx(&tape,q,sizeof q,32);
  for(int w=0;w<16;w++)for(int j=0;j<256;j++)if(w?j<from[(w-1)/5]||j>=from[(w-1)/5+1]:j>=from[3])q[w][j]=K0;
  for(int i=0;i<3;i++)values(i); q[3][12]=kx(q[3][12],kx(total(0),kx(total(1),total(2)))); values(0);  // Z^63 sums to 1 on the first side
  for(int w=0;w<16;w++){memset(e,0,sizeof e); memcpy(e,q[w],4096); table_lanes(e,rows[1+w]);}}
 void add(int i,K*P,K scale,K at0){for(int x=0;x<points[i];x++)P[x]=kx(P[x],kx(sm(pi[i][x],scale),kb16(at0,lagrange_at(0,x,side[i]))));}
 K at(int i,K r){return dot(&pi[i][0],&lagrange(r,points[i])[0],points[i]);}
 void v0(const K*r,K*o){for(int i=0;i<3;i++)for(int j=from[i];j<from[i+1];j++){K s=K0; for(int e=5;e;e--)s=sm(kx(s,q[5*i+e][j]),r[i]); o[j]=kx(s,q[0][j]);}}
 K psi(const K*r,const K*l0,const K*v0){K s=K0; for(int i=0;i<3;i++){K f=sm(r[i],r[i]); f=sm(sm(f,f),r[i]); K t=K0; for(int j=from[i+1];j-->from[i];)t=kx(sm(t,f),v0[j]); s=kx(s,sm(t,sm(l0[(i+1)%3],l0[(i+2)%3])));} return s;}};
// lane 25 between the committed order and the gates' order
static V lane_order(int to_gates){return mkv([&](int z){for(int c=0;c<64;c++){int s=c<12?40+c:c<52?-1:c<56?c-52:c<60?c-36:c-8; if(to_gates?s==z:c==z&&s>=0)return to_gates?c:s;} return to_gates?12:4;});}
static const u64 GATE_ENTRIES=0xffff0000f0000fULL&~0ULL>>8,COMMITTED_ENTRIES=0xfff0000000000fffULL;
static void reorder(V*p,int n,int to_gates){V i=lane_order(to_gates); for(int k=0;k<n;k++)p[k]=pz(to_gates?GATE_ENTRIES:COMMITTED_ENTRIES,i,p[k]);}

// The exact sum of all equations over the grid, less the target, cell by cell (tests)
static K residual(const Array&a,const Equations&q){static K(*A)[GATES]=(K(*)[GATES])big(4096L*2048); K s=q.target; for(int k=0;k<64;k++){KV e,row[26],x[4],w[4]; k0(&e); kset(&e,k,K1); K y=fold_gates(a,q,e,A); if(!k)s=kx(s,y);
  auto bit_row=[&](int g){for(int l=0;l<26;l++)k0(row+l),row[l].p[0]=bits(a.lane(g,l,k));};
  for(int g=0;g<a.groups;g++){load(A[g],GATES,w); if(knz(w)|knz(w+1)|knz(w+2)|knz(w+3))bit_row(g),gates(row,ALL,x),s=kx(s,dotk(x,w,4));}
  each_linear(a,q,e,[&](int g,int p,K c){if(kz(c))return; KV t,u; k0(&t); for(int l=0;l<26;l++)if(q.patterns[p].lanes>>l&1)kmz(q.patterns[p].w+l,a.lane(g,l,k),&u),ka(&t,&u); s=kx(s,sm(c,hs(&t)));});
  if(!k&&q.slot)load(A[a.wide_group()],GATES,w),gates(a.wide,ALL,x),s=kx(s,kx(dotk(x,w,4),dotk(a.wide,q.wide_lin,26)));} return s;}

// The prover. Messages are values on the first points. It skips terms that vanish on a true witness.
struct Sumcheck{Array&a; Equations&q; Masks&m; KV LA; Vec la,lb,lc; K r[3],wide_gate[GATES]; KV(*W1)[26],(*U1)[26],(*W2)[26],(*U2)[26],(*G2)[4]; K(*A1)[GATES]; std::vector<u32> lanes;
 Sumcheck(Array&a,Equations&q,Masks&m):a(a),q(q),m(m){static void*p[6]; long g=32*a.m3,n[6]={26624*g,26624*g,4096*g,26624*256,26624*256,4096*256}; if(!*p)for(int i=0;i<6;i++)p[i]=big(n[i]);
  W1=(KV(*)[26])p[0]; U1=(KV(*)[26])p[1]; A1=(K(*)[GATES])p[2]; W2=(KV(*)[26])p[3]; U2=(KV(*)[26])p[4]; G2=(KV(*)[4])p[5];}
 // ---- round 12. Values of degree below 256 are kept on four cosets of 64 points, and multiplied there by the rows' weights.
 KV D[4][2],lin[2];
 static KV next64(const KV&x){K g[64]; kv2aos(&x,g); k4n(g,6,0,1); k4n(g,6,64,0); return planes(g);}
 void weigh(K*T,const KV&rho){KV w[2]={rho,next64(rho)}; for(int k=0;k<4;k++){K c[64],g[64]; memcpy(c,T+64*k,1024); k4n(c,6,64*k,1); for(int h=0;h<2;h++){memcpy(g,h==k?T+64*k:c,1024); if(h!=k)k4n(g,6,64*h,0); KV t; aos2kv(g,&t); kma(&t,w+h,D[k]+h);}}}
 static void symbols(const Equations::Io&f,const V(*o)[4],K*T){K b[4][64]={}; for(int j=0;j<128;j++)b[j/64][j%64]=j&1?sm(f.w[j/2],tau(1)):f.w[j/2]; for(int j=0;j<64;j++)b[2][j]=sm(f.w[68+j/16],tau(j&15)); for(int j=0;j<8;j++)b[3][8*j]=sm(f.w[64+j/2],tau(j&1));
  KV w[4]; int n=0,at[4]; for(int k=0;k<4;k++){aos2kv(b[k],w+n); if(knz(w+n))at[n++]=k;} for(int x=0;x<256;x++){KV t; k0(&t); for(int k=0;k<n;k++)kv8(w+k,o[x][at[k]],&t); T[x]=kx(T[x],hs(&t));}}
 static void back(const V*y,V*A){V X[25]; UN for(int r=0;r<25;r+=5){V c[5]; UN for(int i=0;i<5;i++)c[i]=vx3(y[r+i],y[N2_(r+i)],gm(y[N1(r+i)],y[N2_(r+i)])); UN for(int i=0;i<5;i++)X[r+i]=vx3(y[r+i],c[(i+2)%5],gm(y[N1(r+i)],c[(i+2)%5]));} linv(X,1,A);}
 void round1(K*P){const C2*c=&q.coins; memset((void*)D,0,sizeof D); memset((void*)lin,0,sizeof lin); static K B[512],common[256],T[256]; memset(B,0,sizeof B); memset(common,0,sizeof common);
  {SinkP&S=SP[0]; PRW=q.products; S.run(c,q.top,GROUPS_TOP); PRW=0; memset(wide_gate,0,sizeof wide_gate); memcpy(wide_gate,S.wd[0],16*P1_); // the node's own round for the top's slot, without its wide row and hints
   S.Y=K0; memset(S.wd,0,sizeof S.wd); memset((void*)WV[0],0,sizeof WV[0]); auto keep=READS[0]; READS[0]=0; PL=a.group(0); IO=a.io; p1(*NODE,c,S,0,0,B); READS[0]=keep;}
  static KV U0[11],W[11],TA[256]; static V x8[208],fs[208],Jv[96],in[256][4],out[256][4],last[256]; V kk[12]; for(int i=0;i<12;i++)kk[i]=bits(RCi(i)); K g[64]; KV t,u;
  for(int f=0;f<11;f++){for(int z=0;z<64;z++)g[z]=f<9?SC(c,sUJ+13*(f/3)+(f%3==2?9:4*(f%3))+(z>>4)):f>9?q.link_coin[z>>4]:(z&7)<3?SC(c,sUJ+13*(z&7)+8):K0; aos2kv(g,&t); if(f==9)kpz(&EB,~0ULL,I8,&u); km(&t,f==9?&u:&EB,U0+f);}
  std::vector<std::vector<const Equations::Io*>> by(2*a.calls); for(auto&f:q.io)by[2*f.call+f.out].push_back(&f); memset((void*)TA,0,sizeof TA);
  for(int J=GROUPS_TOP;J<a.calls;J++){bool linked=!kz(q.link[J]),feeds=J+1<a.calls&&!kz(q.link[J+1]); for(int f=0;f<11;f++)kms(U0+f,f<10?q.rounds[J]:q.link[J],W+f);
   for(int b=8;b<32;b++){int x=64*(b>>3)+(b&7); for(int s=0;s<4;s++){rowev(a.group(4*J+s),MD[b],x8,linked&&!s?26:25); for(int i=0;i<8;i++){V*y=x8+26*i,k0=kk[3*s],k1=kk[3*s+1],k2=kk[3*s+2]; int p=x+8*i;
      if(s)bk8<1>(y,Jv+12*i+4*s-4,fs+26*i); else if(!linked)bk8(y,in[p]);
      else{V A[25],d[8]; back(y,A); pack(A,in[p]); for(int l=0;l<8;l++)d[l]=vx(A[l],A[8+l]); kv8(W+10,vx3(last[p],q8(A),gm(q8(d),pb(_mm512_set1_epi8(20),y[25]))),TA+8*b+i);}
      if(s<3)fw8<0>(y,k0,k1,k2,fs+26*i); else if(!feeds)fw8(y,k0,k1,k2,out[p]); else{V A[25]; fw8<0>(y,k0,k1,k2,A); pack(A,out[p]); last[p]=q8(A);}}} for(int i=0;i<8;i+=2)tacc(W,Jv+12*i,TA+8*b+i,TA+8*b+i+1,0);}
   for(int k=0;k<128;k++){u64*s=a.io[64*J+(k>>1)][k&1]; V*o=(k&1?out:in)[k>>1]; o[0]=VL(s);o[1]=VL(s+8);o[2]=VL(s+17);o[3]=_mm512_cvtepu8_epi64(k64(s[16]));}
   for(int e=0;e<2;e++)for(auto*f:by[2*J+e]){if(f->common)symbols(*f,e?out:in,common); else memset(T,0,sizeof T),symbols(*f,e?out:in,T),weigh(T,f->rho);}}
  for(int x=0;x<256;x++)common[x]=kx(common[x],hs(TA+(x&192)+(x&7)*8+(x>>3&7))); weigh(common,c->wa);
  for(auto&f:q.ands){for(int z=0;z<64;z++)g[z]=f.c[z>>4]; aos2kv(g,&t); km(&t,&EB,&u); for(int b=0;b<32;b++){rowev(a.group(f.group),MD[b],x8,16);
    for(int i=0;i<8;i++){V*y=x8+26*i,d[8]; for(int l=0;l<8;l++)d[l]=gm(y[l],y[8+l]); k0(&t); kv8(&u,q8(d),&t); T[64*(b>>3)+(b&7)+8*i]=hs(&t);}} weigh(T,f.rho);}
  for(auto&f:q.lin){auto&p=q.patterns[f.pattern]; for(int k=0;k<64;k++){k0(&t); for(u32 l=p.lanes;l;l&=l-1){int e=__builtin_ctz(l); kmz(p.w+e,a.lane(f.group,e,k),&u); ka(&t,&u);} g[k]=hs(&t);} aos2kv(g,&t); kma(&t,&f.rho,lin); u=next64(t); t=next64(f.rho); kma(&t,&u,lin+1);}
  kb(sm(phase_constant(q),sum(&q.rounds[GROUPS_TOP],a.calls-GROUPS_TOP)),&t); kma(&t,&c->wa,lin); u=next64(c->wa); kma(&t,&u,lin+1);
  K E[4][128]; for(int k=0;k<4;k++){for(int h=0;h<2;h++)ka(D[k]+h,lin+h),kv2aos(D[k]+h,E[k]+64*h); k4n(E[k],7,0,1);}
  for(int i=0;i<128;i++){E[1][i]=kx(E[1][i],E[0][i]); E[3][i]=kx(E[3][i],E[2][i]); E[2][i]=kx(kx(E[2][i],kg(E[3][i],WB[2])),E[0][i]); E[3][i]=kx(E[3][i],E[1][i]);}
  for(int i=0;i<64;i++){K*l[4],*h[4]; for(int k=0;k<4;k++)l[k]=E[k]+i,h[k]=E[k]+64+i; K o[5]={*l[0],kx(*h[0],kx(*l[1],*h[1])),kx(*h[1],kx(*l[2],*h[3])),kx(*h[2],kx(*l[3],*h[3])),*h[3]}; for(int k=0;k<5;k++)B[64*k+i]=kx(B[64*k+i],o[k]);}
  knb(B,9,0,0); memcpy(P,B,16*NP1);
  K f[5]; KV w[4],s[4],row[26]; load(wide_gate,GATES,w); for(int j=0;j<5;j++){for(int l=0;l<26;l++)kc8(a.wide+l,WB[j],row+l); gates(row,ALL,s); f[j]=kx(dotk(s,w,4),dotk(row,q.wide_lin,26));} // the wide cell: degree 4 in L_0
  for(int x=0;x<NP1;x++){u16 l=lagrange_at(0,x,64); P[x]=kx(P[x],kb16(dot(f,&lagrange(kfromb(l),5)[0],5),l));} m.add(0,P,K1,kx(m.total(1),m.total(2)));}
 // ---- round 13
 void fold1(K r1){r[0]=r1; la=lagrange(r1,64); LA=planes(&la[0]); int n=32*(a.m3-1); alignas(64) u64 M[16][8]; for(int p=0;p<16;p++)VS(M[p],mats(LA.p[p]));
  for(int g=0;g<a.groups;g++)for(int l=0;l<26;l++){const V*x=a.group(g)+8*l; UN for(int p=0;p<16;p++){V y=vx(af(x[0],M[p][0]),af(x[1],M[p][1])); UN for(int o=2;o<8;o+=2)y=vx3(y,af(x[o],M[p][o]),af(x[o+1],M[p][o+1])); W1[g][l].p[p]=y;}}
  memset((void*)W1[a.groups],0,26624L*(n-a.groups)); memset(A1,0,4096L*n); fold_gates(a,q,LA,A1); lanes.assign(n,0);
  auto add=[&](int g,const KV*w,u32 on,K c){SE e; sex(c,&e); for(int l=0;l<26;l++)if(on>>l&1){KV t; kse(w+l,&e,&t); if(lanes[g]>>l&1)ka(U1[g]+l,&t); else U1[g][l]=t;} lanes[g]|=on;};
  each_linear(a,q,LA,[&](int g,int p,K c){add(g,q.patterns[p].w,q.patterns[p].lanes,c);}); int w=a.wide_group(); for(int l=0;l<26;l++)W1[w][l]=scaled(a.wide[l],la[0]); add(w,q.wide_lin,(1<<26)-1,la[0]);}
 int needs(int g0,int g1){int need=0; for(int g=g0;g<g1;g++){if(g<4*a.calls)need|=kz(q.link[g/4])||g%4?CALLS:ALL; if(g%4==3&&g/4+1<a.calls&&!kz(q.link[g/4+1])||g==a.wide_group())need|=ALL;} for(auto&f:q.ands)if(f.group>=g0&&f.group<g1)need|=ANDS; return need;}
 static void spread(const V*s,long ss,V*d,long ds,int from,int to){V c[128],t[128]; int lg=__builtin_ctz(from); for(int i=0;i<from;i++)c[i]=s[i*ss],d[i*ds]=c[i]; bytes_ntt(c,lg,0,1); for(int b=from;b<to;b+=from){memcpy(t,c,64*from); bytes_ntt(t,lg,b,0); for(int i=0;i<from&&b+i<to;i++)d[(b+i)*ds]=t[i];}}
 void round2(K*P){static KV(*X)[26]=(KV(*)[26])big(128*26624),(*S)[4]=(KV(*)[4])big(160*4096),(*A)[4]=(KV(*)[4])big(160*4096),U[64],acc[160],low[64]; memset((void*)acc,0,sizeof acc); memset((void*)low,0,sizeof low);
  for(int n=0;n<a.m3-1;n++){int g=32*n,need=needs(g,g+32); u32 on=0; for(int i=0;i<32;i++)on|=lanes[g+i]; for(int p=0;p<416;p++)spread(W1[g]->p+p,416,X[0]->p+p,416,32,need?128:64);
   if(need){for(int x=0;x<128;x++)gates(X[x],need,S[x]); for(int i=0;i<32;i++)load(A1[g+i],GATES,A[i]); for(int p=0;p<64;p++)spread(S[0]->p+p,64,S[0]->p+p,64,128,160),spread(A[0]->p+p,64,A[0]->p+p,64,32,160);
    for(int x=0;x<160;x++){KV t; dotv(A[x],S[x],4,&t); ka(acc+x,&t);}}
   for(int l=0;l<26;l++)if(on>>l&1){for(int i=0;i<32;i++)if(lanes[g+i]>>l&1)U[i]=U1[g+i][l]; else k0(U+i); for(int p=0;p<16;p++)spread(U->p+p,16,U->p+p,16,32,64); for(int x=0;x<64;x++)kma(U+x,X[x]+l,low+x);}}
  K t[256]={}; for(int x=0;x<64;x++)t[x]=hs(low+x); knb(t,6,0,1); knb(t,8,0,0); for(int x=0;x<NP2;x++)P[x]=kx(t[x],hs(acc+x)); m.add(1,P,la[0],kx(m.at(0,r[0]),sm(la[0],m.total(2))));}
 // ---- round 14
 void round3(K r2,K*P){r[1]=r2; lb=lagrange(r2,32); SE e[32]; for(int i=0;i<32;i++)sex(lb[i],e+i); int nu=a.m3-1; static KV A[32][4];
  for(int n=0;n<nu;n++){int g=32*n; for(int i=0;i<32;i++){load(A1[g+i],GATES,A[i]); for(int l=0;l<26;l++)if(!(lanes[g+i]>>l&1))k0(U1[g+i]+l);}
   for(int l=0;l<26;l++)dots(W1[g][l].p,416,e,1,32,W2[n][l].p),dots(U1[g][l].p,416,e,1,32,U2[n][l].p); for(int k=0;k<4;k++)dots(A[0][k].p,64,e,1,32,G2[n][k].p);}
  memcpy((void*)W2[nu],m.rows[0],26624); reorder(W2[nu][25].p,16,1); memset((void*)U2[nu],0,26624); memset((void*)G2[nu],0,4096);
  extend(W2[0]->p,416,a.m3,a.np3); extend(U2[0]->p,416,a.m3,a.np3); extend(G2[0]->p,64,a.m3,a.np3);
  for(int x=0;x<a.np3;x++){KV s[4]; gates(W2[x],ALL,s); P[x]=kx(dotk(s,G2[x],4),dotk(W2[x],U2[x],26));} m.add(2,P,sm(la[0],lb[0]),kx(sm(m.at(0,r[0]),lb[0]),sm(la[0],m.at(1,r[1]))));}
 void close(K r3,K*v,K*v0){r[2]=r3; lc=lagrange(r3,a.m3); std::vector<SE> e(a.m3); for(int n=0;n<a.m3;n++)sex(lc[n],&e[n]); KV row[26]; for(int l=0;l<26;l++)dots(W2[0][l].p,416,&e[0],1,a.m3,row[l].p); reorder(row[25].p,16,0);
  K t[1664]; table_entries(row,t); memcpy(v,t,16*ROW); m.v0(r,v0);}};

// The verifier's tests (1) to (3)
// The weights at the point r: G on the gates, U on the entries. Returns the target.
static K sum_weights(const Array&a,const Equations&q,const K*r,KV*G,KV*U){static K(*A)[GATES]=(K(*)[GATES])big(4096L*2048);
 Vec la=lagrange(r[0],64),lb=lagrange(r[1],32),lc=lagrange(r[2],a.m3); KV LA=planes(&la[0]),s[4],t[4]; K y=fold_gates(a,q,LA,A); Vec w(a.groups+1),c(q.patterns.size()); memset((void*)G,0,4096);
 for(int g=0;g<=a.groups;g++){w[g]=sm(lb[g&31],lc[g>>5]); SE e; sex(w[g],&e); load(A[g],GATES,s); for(int k=0;k<4;k++)kse(s+k,&e,t),ka(G+k,t);}
 each_linear(a,q,LA,[&](int g,int p,K x){c[p]=kx(c[p],sm(x,w[g]));}); for(int l=0;l<26;l++)U[l]=scaled(q.wide_lin[l],sm(la[0],w[a.groups]));
 for(size_t p=0;p<c.size();p++){SE e; sex(c[p],&e); for(int l=0;l<26;l++)if(q.patterns[p].lanes>>l&1)kse(q.patterns[p].w+l,&e,t),ka(U+l,t);} return kx(q.target,y);}
static int check_sums(const Array&a,const Equations&q,const K*P1,const K*P2,const K*P3,const K*r,const K*v,const K*v0){KV G[4],U[26],row[26],s[4]; K target=sum_weights(a,q,r,G,U);
 K e[1664]={}; memcpy(e,v,16*ROW); table_lanes(e,row); reorder(row[25].p,16,1); gates(row,ALL,s); Masks m; m.shape(a); K l0[3]={lagrange(r[0],64)[0],lagrange(r[1],32)[0],lagrange(r[2],a.m3)[0]};
 int bad=!kz(kx(sum(P1,64),target)); bad|=!kz(kx(sum(P2,32),dot(P1,&lagrange(r[0],NP1)[0],NP1)))<<1; bad|=!kz(kx(sum(P3,a.m3),dot(P2,&lagrange(r[1],NP2)[0],NP2)))<<2;
 return bad|!kz(kx(kx(dot(P3,&lagrange(r[2],a.np3)[0],a.np3),m.psi(r,l0,v0)),kx(dotk(s,G,4),dotk(row,U,26))))<<3;}
