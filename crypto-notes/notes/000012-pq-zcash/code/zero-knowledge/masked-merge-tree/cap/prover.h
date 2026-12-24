// prover.h: the cap's prover (included by cap.h)
static int FLIP_PORT,SLOW,GRADIENTS_DIFFER; static int TEST_PARTS; static void(*TAMPER)(Array&,const Shape&),(*AFTER_COMMIT)(Witness&),(*INSPECT)(const Shape&,const Statement&,const Side&,const u8*,const Coin&,const Array&); static u64 TRIES; static int NO_GRIND=-1,PAST_RANGE=-1,BAD_KEY; static std::function<void(int,u8*)> ALTER; static const K*POINT; // tests: a round or key point that is not ground, or out of range; a message changed before it is hashed; compare with the reference gradients; find the parts of the equations that fail; change the array or the witness; look at the equations
static void region(const Coin&tape,int r,Coin*c){*c=tape; c->m[0]|=(u64)r<<52;}
struct SideProver{const Shape&s; Witness&t; Rounds&q; Gradients g; Matrix a0,b0,a,b; Vec x,y;
 SideProver(const Shape&s,Witness&t,Rounds&q):s(s),t(t),q(q),a0(s.d0,s.d0,2*s.d0),b0(a0),a(s.d,s.d,2*s.d),b(a){}
 static void rows(Matrix&m,const Vec&v){for(int r=0;r<m.rows;r++)m.set_row(r,&v[r*m.cols]);}
 static Vec second(const Vec&x,const Vec&y){int n=x.size(); Matrix a(n,1,2*n),b(a); for(int i=0;i<n;i++)a.set_row(i,&x[i]),b.set_row(i,&y[i]); return grid_product(a,b);}
 K*send(K*o,const Vec&v,int omit,int k){for(size_t i=0,j=s.pad_at[k];i<v.size();i++)if((int)i!=omit)_mm_storeu_si128(o++,kx(v[i],t.word[j++])); return o;}
 void begin(const Records&r){auto&z=q.z; World&w=t.w; std::vector<Child> c; Vec A(s.d0*s.d0+64),S(A); int N=w.cards.size();
  for(size_t i=0;i<w.contents.size();i++){auto&p=t.content[i]; if(p.parent>=0)c.push_back(Child{z.theta_content(i),p.parent,&r.content[i],0,Values{}}); if(p.slot>=0)A[p.slot]=kx(A[p.slot],z.theta_content(i));}
  for(int n=1;n<N;n++){auto&p=t.card[n]; if(p.parent>=0)c.push_back(Child{z.theta_card(n),p.parent,0,w.cards[n].batch,w.cards[n].v}); if(p.slot>=0)A[p.slot]=kx(A[p.slot],z.theta_card(n));}
  for(int n=0;n<N;n++)for(int k=0;k<SLOTS;k++){auto&e=w.cards[n]; auto&h=w.batches[e.batch]; K v[TUPLE]={kfromb(((u16*)e.header)[16+k])}; memcpy(v+1,e.header+ENTRIES+ENTRY*k,ENTRY); v[8]=e.v.nv[k]; v[9]=small_value(h.size[k],h.height,e.batch,1); S[SLOTS*n+k]=dot(v,z.m,TUPLE);}
  A[SLOTS*s.cards]=kx(A[SLOTS*s.cards],t.word[W_ETA]); S[SLOTS*s.cards+1]=t.word[W_ETA+1]; rows(a0,A); rows(b0,S); g.begin(c,r,w.batches.size());}
 void pairs(const NBody*top,const Nd*rec){auto&z=q.z; World&w=t.w; Vec A(s.d*s.d+64),B(A); auto slot=[&](int p,const Pick&k,K theta){if(k.slot>=0)A[p]=sm(sm(z.chi[0],theta),z.row0[k.slot/s.d0]),B[p]=z.col0[k.slot%s.d0];};
  for(size_t n=1;n<w.cards.size();n++){auto&c=w.cards[n]; A[s.pair_fold(n)]=sm(z.theta_card(n),kx(z.final.batch[c.batch],sw_form(z.final.sw,c.v))); if(t.card[n].parent>=0)B[s.pair_fold(n)]=z.gamma[t.card[n].parent]; slot(s.pair_slot(s.contents+n-1),t.card[n],z.theta_card(n));}
  for(size_t i=0;i<w.contents.size();i++){auto&p=t.content[i]; slot(s.pair_slot(i),p,z.theta_content(i)); if(p.anchor>=0)A[s.pair_anchor(i)]=sm(sm(z.chi[1],z.theta_content(i)),z.window_row[p.anchor/SIDE]),B[s.pair_anchor(i)]=z.window_col[p.anchor%SIDE];}
  for(int c=0;c<SLOTS;c++){KV l; u16 h[32]; xq(c,&l,h); A[s.pair_top(c)]=sm(z.chi[2+c],w.cards[0].v.nv[c]); B[s.pair_top(c)]=dotw(top->w[5],&l,4*SLOTS-3);} A[s.pair_mask(0)]=t.word[W_ETA+2]; B[s.pair_mask(1)]=t.word[W_ETA+3]; rows(a,A); rows(b,B);}
 void message(int i,K*o,const Records&r){auto&z=q.z; int k=i-2,J=q.parent.size();
  if(k<VECTORS){int L=LENGTH[k]; std::vector<Vec> d=g.fast(k,q.parent); if(SLOW){auto y=g.slow(k,q.parent); for(int j=0;j<J;j++)for(int p=0;p<L;p++)if(!kz(kx(d[j][p],y[j][p])))GRADIENTS_DIFFER++,SLOW>1&&printf("vector %d batch %d entry %d\n",k+1,j,p);} lap(k?"gradients":"gradients 1"); Matrix u(L,J,2*L),v(u); Vec row(J+64),col(J+64); std::vector<Vec> e(J); for(int j=0;j<J;j++)e[j]=vector_of(q.parent[j],k);
   for(int p=0;p<L;p++){for(int j=0;j<J;j++)row[j]=sm(z.gamma[j],e[j][p]),col[j]=d[j][p]; u.set_row(p,&row[0]); v.set_row(p,&col[0]);} o=k<4?send(o,reversed_product(u,v),L-1,k):send(o,grid_product(u,v),0,k); lap("switch");}
  if(k==0)send(o,grid_product(a0,b0),0,6); if(k==1)x=a0.contract(z.row0),y=b0.contract(z.row0),send(o,second(x,y),0,7);
  if(k==2)_mm_storeu_si128(o,dot(&x[0],&z.col0[0],s.d0)),_mm_storeu_si128(o+1,dot(&y[0],&z.col0[0],s.d0));
  if(k==5){Vec c(SIDE*SIDE); for(size_t j=0;j<t.content.size();j++)if(int p=t.content[j].anchor;p>=0)c[p]=kx(c[p],z.theta_content(j)); Matrix m(SIDE,SIDE,2*SIDE),w=q.window(); rows(m,c); send(o,grid_product(m,w),0,8);}
  if(k==6)send(o,grid_product(a,b),0,9); if(k==7)x=a.contract(z.row),y=b.contract(z.row),send(o,second(x,y),0,10);
  if(k==8)_mm_storeu_si128(o,dot(&x[0],&z.col[0],s.d)),_mm_storeu_si128(o+1,dot(&y[0],&z.col[0],s.d)); lap("side");}};

// t: the world with its picks. seed: 32 fresh bytes. Returns 0 if all went well.
static int prove(const Shape&s,const Format&f,Witness&t,const Records&r,const u8*seed,Stub&stub,u8*body){World&w=t.w; laps=0; lap_last=now(); Statement x; statement(s,w,r,x); static Array a(s.calls,s.groups); static Masks m; static Nd top; int bad=0; bool ok=1;
 Coin tape,c; {std::vector<u8> b(seed,seed+32); b.push_back('S'); for(auto*p:{x.type,x.digest})b.insert(b.end(),p,p+32); b.insert(b.end(),w.body.begin(),w.body.end()); b.insert(b.end(),(u8*)w.cards.data(),(u8*)(w.cards.data()+w.cards.size())); b.insert(b.end(),(u8*)w.slips.data(),(u8*)(w.slips.data()+w.slips.size())); for(auto*v:{&w.content_arrow,&w.card_arrow})for(auto&e:*v)b.insert(b.end(),{u8(e.card),u8(e.card>>8),e.slot}); gin('S',&b[0],b.size(),tape.m);}
 static K*draw=(K*)big(1<<22); region(tape,4,&c); cx(&c,draw,16*s.words+1024&~511); t.word.assign(draw+4,draw+4+s.words); memcpy(body,draw,32); memcpy(t.key,draw+2,32); memcpy(t.slope,&t.word[W_SLOPE],sizeof t.slope);
 top=r.batch[w.top]; place_values(&top,w.cards[0].v); bad|=!!fill(s,t,r,&top,a); if(TAMPER)TAMPER(a,s); memcpy(body+32,t.port.data(),t.port.size()); body[32+FLIP_PORT/8]^=!!FLIP_PORT<<FLIP_PORT%8; wide_bits(a); region(tape,2,&c); cx(&c,draw,(a.groups+2)*128+511&~511);
 for(int g=-2;g<a.groups;g++){V*p=a.group(g)+200; const u8*b=(u8*)draw+128*(g+2); for(int o=0;o<8;o++)memcpy((u8*)(p+o)+40,b+16*o,MASKED); if(g<0)for(int o=0;o<8;o++)a.wide[25].p[8*(g+2)+o]=p[o];}
 region(tape,3,&c); m.draw(a,c); lap("fill"); u8 roots[4096],link[32]; for(int g=-2;g<a.groups;g++)reorder(a.group(g)+200,8,0); table_commit(a.rows,m.rows,tape.m,roots); for(int g=-2;g<a.groups;g++)reorder(a.group(g)+200,8,1); lap("commit"); if(AFTER_COMMIT)AFTER_COMMIT(t);
 auto step=[&](int i){if(ALTER)ALTER(i,body+f.at[i]); digest(x,f,body,roots,i,i?stub.digest[i-1]:0,stub.digest[i]); Coin q; cap_query(x,stub,i,link,&q); lap("hash"); u64 end=nonce_range(BITS[i]),n=0; u8 next[32];
  if(i==NO_GRIND)for(;c=q,answer(&c,n,BITS[i],next);n++); else if(i==PAST_RANGE)n=grind(q.m,(1<<BITS[i])-1,1ULL<<32,end),c=q,answer(&c,n,BITS[i],next); else
  for(;;n++){u64 k=n&~7ULL; n=std::max(n,grind(q.m,(1<<BITS[i])-1,end,k)); c=q; if(answer(&c,n,BITS[i],next)&&(i&&i!=14||table_plain(i>0,c.m)&&table_coins(c.m)))break; if(n+1>=end){bad|=2;break;}} stub.nonce[i]=n; TRIES+=n; memcpy(link,next,32); lap("grind");};
 step(0); bad|=!!table_residue(c.m,body+f.at[1])<<2; lap("residue"); step(1); Rounds q(s,x); SideProver side(s,t,q); q.challenge(1,c,0,1); side.begin(r); lap("side");
 for(int k=0;k<LINES;k++)q.z.ex[k]=stub.ex[k]=find_key_point(link,k,t.key,t.slope[k],stub.ey[k]),TRIES+=stub.ex[k];
 if(BAD_KEY)for(u32&e=q.z.ex[0]=BAD_KEY;;e++){for(int h=0;h<2;h++)stub.ey[0][h]=kx(t.key[h],sm(t.slope[0][h],k64(e))); u64 m[16],y[8]; key_query(link,0,stub.ex[0]=e,stub.ey[0],m); b2c(m,y); if(!(*y&(1<<KEY_BITS)-1)==e>>24)break;}
 memcpy(q.z.ey,stub.ey,sizeof stub.ey); lap("key points");
 static K msg[4096]; static NBody*b; int e; for(int i=2;i<=10;i++){side.message(i,msg,r); memcpy(body+f.at[i],msg,f.at[i+1]-f.at[i]); step(i); q.challenge(i,c,(u8*)msg,1); lap(i==7?"final folds":"side"); if(i==7)side.pairs(open_node(&top,w.body.data(),w.body.size(),b,&e),&top);}
 auto&z=q.z; for(K g:{z.at0(SLOTS*s.cards,s.d0),z.at0(SLOTS*s.cards+1,s.d0),z.at(s.pair_mask(0),s.d),z.at(s.pair_mask(1),s.d)})ok&=!kz(g);
 static Equations eq; if(TEST_PARTS){int parts[]={SLOT,CARD_HASH,CARD_BITS,CONTENT_BITS,OCTETS,STREAM,LATE_SLOTS,SLOT|LATE_LAST,SLOT|ENDS,KEYS},out=0; for(int i=0;i<10;i++){Builder(s,x,z,body+32,c,&r.batch[w.top],eq,parts[i]); out|=!kz(residual(a,eq))<<i;} TEST_PARTS=1024|out;}
 if(INSPECT)INSPECT(s,x,z,body+32,c,a);
 Builder(s,x,z,body+32,c,&r.batch[w.top],eq); lap("equations"); Sumcheck sum(a,eq,m); POINT=sum.r; auto out=[&](int i){memcpy(body+f.at[i],msg,f.at[i+1]-f.at[i]); step(i);};
 sum.round1(msg); lap("round 12"); out(11); sum.fold1(first_word(c,64,&ok)); sum.round2(msg); lap("round 13"); out(12); sum.round3(first_word(c,32,&ok),msg); lap("round 14"); out(13); sum.close(first_word(c,a.m3,&ok),msg,msg+ROW); out(14);
 sum.lc.resize(192); int g=a.wide_group(); K wide=sm(sum.la[0],sm(sum.lb[g&31],sum.lc[g>>5])); TablePoint p={&sum.la[0],&sum.lb[0],&sum.lc[0],&wide,&sum.lc[a.m3-1],sum.r};
 bad|=!!table_response(c.m,&p,body+f.at[15])<<3; lap("response"); step(15); table_open(c.m,body+f.at[16]); lap("open"); return bad|!ok<<4;}
