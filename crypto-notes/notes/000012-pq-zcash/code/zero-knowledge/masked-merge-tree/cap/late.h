// late.h: the late equations. The last cl2 is E1 E2, the last cl4 is E3 E4, the ends E2, E3, E4 are true, and R6's equation holds.
static K small_value(int size,int height,int batch,int on){return k64(size|height<<16|batch<<20|(u64)on<<29);}
void Builder::late(){int n=s.contents,N=s.cards; const K*m=z.m; auto child=[&](int k){return k>0&&k<N;};
 K l2=kand(parts&LATE_SLOTS,l.late[0]),l4=kand(parts&LATE_LAST,l.late[1]),e2=kand(parts&ENDS,l.late[2]),e3=kand(parts&ENDS,l.late[3]),e4=kand(parts&ENDS,l.late[4]);
 if(parts&(LATE_SLOTS|LATE_LAST|ENDS)){
 K k4=sm(l4,z.last.scale),k1=sm(k4,z.fold.scale),k2=sm(l2,z.slot.scale),k3=sm(k4,z.chi[1]); // weights on the first values of the claims
 for(int i=W_PAD;i<s.words;i++)word[i]=kx(kx(sm(l2,z.slot.pad[i]),sm(l4,z.last.pad[i])),kx(sm(k4,z.fold.pad[i]),sm(k3,z.anchor.pad[i])));
 constant(sm(l2,kx(z.slot.constant,sm(z.end[0],z.end[1])))); constant(sm(l4,kx(z.last.constant,sm(z.end[2],z.end[3])))); constant(sm(k4,kx(z.fold.constant,sm(z.chi[0],z.end[0])))); constant(sm(k3,z.anchor.constant));
 constant(kx(sm(e2,z.end[1]),kx(sm(e3,z.end[2]),sm(e4,z.end[3])))); k3=sm(k3,z.anchor.scale);
 word[W_ETA]=sm(sm(k4,z.chi[0]),z.at0(SLOTS*N,s.d0)); word[W_ETA+1]=sm(e2,z.at0(SLOTS*N+1,s.d0)); word[W_ETA+2]=sm(e3,z.at(s.pair_mask(0),s.d)); word[W_ETA+3]=sm(e4,z.at(s.pair_mask(1),s.d));
 {Form c,k; K t[TUPLE]; for(int i=0;i<TUPLE;i++)t[i]=sm(k2,m[i]); // cl1 and cl2: what each child expects of its slot
  c.word(0,kx(k1,t[8])); k.word(C_COPY,kx(k1,t[8])); for(int i=0;i<20;i++){k.small(i,sm(t[9],basis(i))); if(i>15)c.small(i,sm(t[9],basis(i)));} pick(c,s.cP,[&](int b){return sm(t[9],small_value(0,0,b,0));}); pick(k,s.oP,[&](int b){return sm(t[9],small_value(0,0,b,0));});
  pick(k,s.oF,[&](int b){return kx(sm(t[1],x.batch_label(b,0)),sm(t[2],x.batch_label(b,1)));}); k.a(s.oFinal,kx(t[0],sm(t[9],basis(29)))); for(int i=0;i<PATH;i++)k.a(s.oPosition+i,sm(t[0],basis(8+i)));
  k.word(C_OMEGA,t[3]); for(int i=0;i<SLOTS;i++)k.word(i,t[4+i]); contents(c,[&](int i){return kand(i<n,z.theta_content(i));}); cards(k,[&](int i){return kand(child(i),z.theta_card(i));});
  K fixed=sm(t[9],small_value(8,0,0,1)); for(int i=0;i<x.contents();i++)constant(IF(x.listed(i),sm(z.theta_content(i),kx(fixed,kx(sm(t[1],x.content_label(i,0)),sm(t[2],x.content_label(i,1)))))));}
 for(int b=0;b<s.lb;b++){K w[72]={},r[64]; for(int p=32;p<66;p++)w[p]=sm(sm(k3,m[p/8-4]),tau(2*(p&7))); for(int a=0;a<64;a++)r[a]=IF(x.named(64*b+a),z.theta_content(64*b+a)); KV rho=planes(r); io(s.octet_call+2*b,0,w,&rho);} // cl3
 for(int c=0;c<SLOTS;c++){Form f; f.word(c,m[8]); pick(f,s.oF,[&](int b){return sm(m[9],kx(x.size_height(b,c),small_value(0,0,b,0)));}); f.a(s.oFinal,sm(m[9],basis(29))); auto weight=[&](int k){return k<N?sm(e2,z.at0(SLOTS*k+c,s.d0)):K0;}; cards(f,weight); // E2
  K w[4][72]={}; int on=1; w[0][16+c]=m[0]; for(int p=0;p<ENTRY/2;p++){int y=(ENTRIES+ENTRY*c)/2+p; w[y/64][y%64]=sm(m[1+p/8],tau(2*(p&7))); on|=1<<y/64;}
  for(int b=0;b<s.cb;b++){K r[64]; for(int a=0;a<64;a++)r[a]=weight(64*b+a); KV rho=planes(r); for(int k=0;k<4;k++)if(on>>k&1){int J=s.card_call+CARD_CALLS*b+k; io(J,0,w[k],&rho); if(k)io(J-1,1,w[k],&rho);}}}
 {Form f,gc,gk,u,v,g,h; pick(f,s.oF,[&](int b){return z.final.batch[b];}); for(int c=0;c<SLOTS;c++)f.word(c,z.final.sw[c]); f.word(C_OMEGA,z.final.sw[SLOTS]); for(int i=0;i<PATH;i++)f.a(s.oPosition+i,z.final.sw[SLOTS+1+i]); // the pairs of cl4
  pick(gc,s.cP,[&](int b){return z.gamma[b];}); pick(gk,s.oP,[&](int b){return z.gamma[b];}); for(int i=0;i<s.d0;i++)u.a(s.oU+i,z.row0[i]),v.a(s.oV+i,z.col0[i]); for(int i=0;i<SIDE;i++)g.a(s.cG+i,z.window_row[i]),h.a(s.cH+i,z.window_col[i]);
  auto L=[&](int p){return z.at(p,s.d);}; K a1=sm(e3,z.chi[0]),a2=sm(e3,z.chi[1]);
  cards(f,[&](int k){return child(k)?sm(sm(e3,z.theta_card(k)),L(s.pair_fold(k))):K0;}); cards(gk,[&](int k){return child(k)?sm(e4,L(s.pair_fold(k))):K0;}); contents(gc,[&](int i){return IF(x.listed(i),sm(sm(k4,z.theta_content(i)),z.final.content[i]));});
  Form u2=u,v2=v; cards(u,[&](int k){return child(k)?sm(sm(a1,z.theta_card(k)),L(s.pair_slot(n+k-1))):K0;}); cards(v,[&](int k){return child(k)?sm(e4,L(s.pair_slot(n+k-1))):K0;});
  contents(u2,[&](int i){return i<n?sm(sm(a1,z.theta_content(i)),L(s.pair_slot(i))):K0;}); contents(v2,[&](int i){return i<n?sm(e4,L(s.pair_slot(i))):K0;});
  contents(g,[&](int i){return i<n?sm(sm(a2,z.theta_content(i)),L(s.pair_anchor(i))):K0;}); contents(h,[&](int i){return i<n?sm(e4,L(s.pair_anchor(i))):K0;});
  Form t; for(int c=0;c<SLOTS;c++){t.word(c,sm(sm(e3,z.chi[2+c]),L(s.pair_top(c)))); q.products[c]=sm(e4,L(s.pair_top(c))); SC(&q.coins,sLA+5*c+4)=sm(k4,z.chi[2+c]);} cards(t,[&](int k){return kand(!k,K1);});}}
 if(parts&KEYS){K w[72]={},r[64]={K1}; for(int i=0;i<LINES;i++)for(int h=0;h<2;h++){K y=l.key[i][h]; for(int p=0;p<8;p++)w[8*h+p]=kx(w[8*h+p],sm(y,tau(2*p))); word[W_SLOPE+2*i+h]=sm(y,key_abscissa(z.ex[i])); constant(sm(y,z.ey[i][h]));} KV rho=planes(r); io(s.stream_call,0,w,&rho);}}
