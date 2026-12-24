// content_terms.h: the slot of a group with its approval proof (LT::weights and QT::weights of the node engine), as terms summed over the children of one batch
#pragma once
#include "terms.h"
static void axpy(K*o,const K*x,int n,K c){SE e; sex(c,&e); for(int i=0;i<n;i+=64){KV a,b; aos2kv(x+i,&a); if(n-i<64)a=masked(a,(1ULL<<n-i)-1); kse(&a,&e,&b); aos2kv(o+i,&a); ka(&a,&b); kv2aos(&a,o+i);}} // o has room for whole planes
static void add_symbols(K*o,const u8*p,int n,K c){for(int i=0;i<n;i++)o[i]=kx(o[i],kb16(c,((const u16*)p)[i]));}
static void add_hints(KV(*h)[28],const K*th,K c){for(int i=0;i<16;i++){K q[11],hi[32]; KV x,t; sks(th[i+4&15],q,11); xgen(q,1,&x); xhi(q+6,28,c,hi); for(int e=0;e<28;e++)kms(&x,hi[e],&t),ka(h[i]+e,&t);}}
// sum over e of X_e(x) u[e], for n chunks of 64 (a multiple of 4, or less than 4)
static K evaluate(const KV*u,int n,int x){KV xl,s; u16 xh[4]; xq(x,&xl,xh,4); u8 h[32]={1}; for(int i=0;4<<i<n;i++)for(int j=0;j<1<<i;j++)h[j+(1<<i)]=GM[h[j]][WB[x>>8+i]]; k0(&s);
 for(int g=0;g<4&&g<n;g++){KV a=u[g]; for(int f=1;4*f<n;f++){V m=_mm512_set1_epi64(MM[h[f]]); UN for(int p=0;p<16;p++)a.p[p]=vx(a.p[p],GA(u[4*f+g].p[p],m));} kc16(&a,xh[g],&s);}
 V l=xl.p[0],k=xl.p[1],m=vx(l,gm(k,VB0)),r[16]; UN for(int p=0;p<16;p+=2)r[p]=vx(gm(s.p[p],l),gm(s.p[p+1],k)),r[p+1]=vx(gm(s.p[p],k),gm(s.p[p+1],m)); return l4(h16(r));}
template<class E> static void zero(E&e,int c,int a,int b,K th){if(a<64&&a<b)e.fix(c,0,a,std::min(b,64),th,0); if(b>64)e.mid(c,std::max(a-64,0),th,K0);}

enum{COLS=40,BLOCKS=13,ACOLS=37,AROWS=135}; 
#ifdef UNLIFTED // the content of the logged design, for comparison
enum{LIFT=0}; static int af_call(){return 0;}
#else
enum{LIFT=1}; static int af_call(){return CONTENT->af;}
#endif
static int digest_symbols(int round){return 30+(LIFT&&!round);}
struct ContentTables{KV W[COLS][2],w[68]; V rq[COLS][BLOCKS][2]; K be[COLS],theta; u16 m[COLS]; const LRec*r;};   // what depends on the opened points
struct ContentSum{K theta,X1[320],Xb[192],X3[192],AL[1664],XT[1664],Psi[192],xiXT[192],la[64],gate[128],x,y0,rw[4],digest[7][64],nx[64],one[64*GROUPS_TOP],top[COLS][64]; KV hint[16][28];
 K ga[256],wbz[64],atop[ACOLS][64],zerho[8],de[192],zr[136],ze[12],l4[4],l7[7],c0,adigest[3][64],ax[64],g; KV omz[128],omy[32],colw[2],colr[BLOCKS],ao[2]; K aw[192];}; // the last line: at the public x3
struct ApprovalCoefficients{K w[AROWS][32],de[136],c0,rho[4][7],ze[13]; u8 lk[32]; u16 ga[176],J[ACOLS];} __attribute__((packed));
static int(*LEAF_TABLES)(const void*,const u8*,LW*,void*,void*),(*APPROVAL)(const u8*,u32,const u8*,void*); static V CELL[32]; // CELL[j]: coefficient j of the Lagrange polynomials on 32 points
static void content_init(const std::string&lib){LEAF_TABLES=(decltype(LEAF_TABLES))dlsym(LEAF_LIBRARY,"leaf_tables"); void*a=library(lib+"/libap.so"); ((void(*)(const u8*,const u8*))dlsym(a,"ap_init"))(CHAIN,MATRIX); APPROVAL=(decltype(APPROVAL))dlsym(a,"ap_coef");
 for(int c=0;c<32;c++){alignas(64) K v[32]={}; v[c]=K1; k4n(v,5,0,1); for(int j=0;j<32;j++)((u8*)(CELL+j))[c]=((u8*)(CELL+j))[32+c]=*(u8*)(v+j);} QT&T=*CONTENT; if(T.t!=COLS||T.s.NB!=BLOCKS||T.z.l!=ACOLS||T.z.rq!=AROWS)abort();}
static void add_content(ContentSum&s,ContentTables&t,const LRec*r,K th){QT&T=*CONTENT; static LW*w=(LW*)big(sizeof(LW)); LEAF_TABLES(r->stm,r->stub,w,t.W,t.rq); t.r=r; t.theta=th; memcpy(t.be,w->be,sizeof t.be); memcpy(t.m,w->m,sizeof t.m); s.theta=kx(s.theta,th);
 auto acc=[&](K&o,K x){o=kx(o,sm(th,x));}; axpy(s.X1,w->X1,316,th); axpy(s.Xb,w->Xb,156,th); axpy(s.X3,w->X3,T.s.NP3,th); axpy(s.AL,w->AL,T.nv,th); axpy(s.XT,w->XT,T.nv,th); axpy(s.Psi,w->Psi,T.s.DL,th); axpy(s.xiXT,w->XT,T.s.DL,sm(th,w->xi)); axpy(s.la,w->la,T.s.NPW,th);
 static GroupSink g; K x; T.gates(g,w,th,&x); for(int i=0;i<NX;i++)s.gate[i]=kx(s.gate[i],g.xw_[i]); acc(s.x,x); acc(s.y0,w->y0); for(int i=0;i<4;i++)acc(s.rw[i],w->rw[4+i]); for(int i=0;i<7;i++)add_symbols(s.digest[i],r->stub+60*i,30,th); if(LIFT)add_symbols(s.digest[0]+30,r->stub+420,1,th); add_symbols(s.nx,w->nx,16,th);
 Lay*L=T.get(NODE->G,r); for(int c=0;c<64*GROUPS_TOP;c++)if(L->dst[c]>=0&&L->half[c])s.one[c]=kx(s.one[c],th); for(int q=0;q<COLS;q++){K&d=s.top[q][r->pos[q]>>10]; d=kx(d,th);} K pw[16]; T.ths(w->th,pw); add_hints(s.hint,pw,kb16(th,DU[0]));
 alignas(64) static u8 raw[sizeof(ApprovalCoefficients)+4096]; auto&ar=r->ar; APPROVAL(ar.x,ar.g,ar.d,raw); K*aw=(K*)raw,*de=aw+32*AROWS,*rho=de+137,*ze=rho+28,keep[192]; memcpy(keep,de,16*192); de=keep; rho=de+137; ze=rho+28;
 add_symbols(s.ga,ar.c0,T.z.nr-1,th); for(int q=0;q<ACOLS;q++){s.wbz[q]=kx(s.wbz[q],kb16(th,WB[ar.pos[q]+32>>5])); K&d=s.atop[q][ar.pos[q]>>T.z.lv]; d=kx(d,th);} memset(aw+32*AROWS,0,512); load(aw,64*68,t.w);
 axpy(s.de,de,136,th); acc(s.c0,de[136]); KV z[16]; K y[16][64]; z[0]=planes(ze,12); for(int j=0;j<16;j++){if(j)lmap(&T.SQ,z+j-1,z+j); kv2aos(z+j,y[j]);}
 for(int p=0;p<4;p++){K c=sm(th,ze[3*p+2]); for(int i=0;i<7;i++)s.zerho[i]=kx(s.zerho[i],sm(c,rho[7*p+i])); for(int q=0;q<34;q++)acc(s.zr[34*p+q],y[T.PJ(q)][3*p+(q+14)/16]);} for(int i=0;i<12;i++)acc(s.ze[i],ze[i]);
 Vec l4=lagrange(ze[12],4),l7=lagrange(ze[12],7); for(int i=0;i<7;i++){acc(s.l7[i],l7[i]); if(i<4)acc(s.l4[i],l4[i]);} for(int i=0;i<3;i++)add_symbols(s.adigest[i],ar.d+60*i,30,th); add_symbols(s.ax,ar.x,16,th); acc(s.g,k64((u64)ar.g<<36));}

enum{S_APPROVAL=8,S_HINTS=12,S_AF};
static std::vector<String> content_strings(){QT&T=*CONTENT; std::vector<String> s; for(int i=0;i<8;i++)s.push_back({T.c0[i],T.nl[i]/17+1,0,1}); for(int i=0;i<4;i++)s.push_back({T.a0[i],T.a0[i+1]-T.a0[i],0,1}); s.push_back({T.c0[8],COLS/8,0,1}); if(LIFT)s.push_back({af_call(),1,0,1}); return s;}
template<class E> static void content_terms(E&e,ContentSum&s){QT&T=*CONTENT; auto&z=T.z; const short*m=e.L->m; K th=s.theta,w[256],all[64]; static const u8 none[LX]={}; int la[4],lt=S_(sLT),l4=S_(sL4),u25=UL_(25),o=4*T.pf,cb=T.cb,nv=T.nv; for(int i=0;i<4;i++)la[i]=S_(sLA+i); for(K&x:all)x=th;
 auto hw=[&](int i){return Mono{lt,u25,X_UZ+i};}; auto shifted=[&](const K*v,int at){memset(w,0,1024); memcpy(w+at,v,256); return w;}; e.frame(th,s.one,none);
 int a=72+T.s.ndg; for(int q=0;q<COLS;q++){zero(e,m[q*cb+1],T.s.pz0/2-60,4,th); if(a/68<cb-1)zero(e,m[q*cb+cb-2],a%68,68,th); zero(e,m[q*cb+cb-1],a/68<cb-1?0:a%68,64,th); int p=68*(q/8)+8*(q&7); e.word(S_HINTS,p,th,{0,0,X_LQ+q}); e.symbols(S_HINTS,p,1,1,&th,{0,0,X_LQ+q});
  int c=m[T.cp+(q+1)*T.s.LV-1]; e.half(c,c,1,th,sUL); e.to_words(c,7,8*T.s.pcw,64,32,s.top[q]);}
 for(int i=0;i<8;i++){for(int h=T.lo(i);h<(i<7?4:1);h++){int p=h>2&&(i||!LIFT)?2:0; e.mid(m[T.up(i,h)],p,th,sm(th,k64(T.pad(i,h)>>16*p<<16*p)));} if(i%7){int x=m[T.up(i,0)]; e.half(x,x,0,th,sLX); e.half(x,m[T.up(i-1,0)],1,th,sLX);} zero(e,m[T.c0[i+1]-1],T.nl[i]%17*4,64,th);
  if(i<7)e.fix(m[i||!LIFT?T.up(i,3):af_call()],1,0,digest_symbols(i),th,s.digest[i]),e.fix(m[T.c0[i]],0,i?0:16,i?16:32,th,shifted(s.nx,i?0:16));}
 if(int af=m[af_call()];LIFT)e.mid(af,2,th,sm(th,k64(TAG_AF))),e.words(S_AF,32,4,s.la+T.np,{la[0]});
 int root=m[T.c0[8]-1]; e.half(root,root,1,th,sUL); e.to_words(root,0,8*(4+T.np),1,0,&th); e.words(7,0,T.s.pcw,s.la+T.np+4*LIFT,{la[0]}); e.words(0,32,T.np,s.la,{la[0]});
 e.words(2,o,316,s.X1,{la[1]}); e.word(2,o+8*63,th,{la[0]}); e.words(3,o,156,s.Xb,{la[2]}); e.word(3,o+8*31,th,{la[1]}); e.words(4,o,T.s.NP3,s.X3,{la[3]}); for(int j=0;j<T.s.M3;j++)w[j]=kg(th,T.S3[j]); e.words(4,o,T.s.M3,w,{la[2]});
 e.words(5,o,nv,s.AL,{la[3]}); e.words(5,o,nv,s.XT,{l4}); for(int l=1;l<26;l++)e.family(5,o+512*l,l<25?64:64-T.s.kd,0,th,lt,UL_(l-1)); e.family(5,o+8*(T.s.th+1),T.s.kd,64-T.s.kd,th,lt,UL_(24));
 e.word(5,o+8*63,th,hw(20)); e.word(5,o+8*62,th,hw(21)); e.word(5,o+8*63,kg(s.x,4),{la[3]}); e.word(5,o+8*62,kg(s.x,2),{la[3]}); e.words(5,o+8*nv,T.s.DL,s.Psi,{la[3]}); e.words(5,o+8*nv,T.s.DL,s.xiXT,{l4});
 e.gates(PX_,NX,s.gate,{la[3]}); e.constant({la[0]},s.y0); for(int i=0;i<4;i++)e.constant(hw(i),s.rw[i]); static K h[8192]; for(int i=0;i<16;i++){for(int k=0;k<28;k++)kv2aos(s.hint[i]+k,h+64*k); e.symbols(6,o+3,4,T.nz/4,h,hw(4+i));}
 // the approval proof
 int cv=S_(sLA+12),a3=S_(sLA+13),a2=S_(sLA+14),lp=S_(sLP),A=S_APPROVAL; e.gates(PX_+89,1,&th,{a2}); e.constant({a3},s.c0); e.mid(m[T.a0[0]],4,K0,s.g);
 for(int i=0;i<3;i++){e.fix(m[T.ch(i)],1,0,30,th,s.adigest[i]); e.fix(m[T.a0[i]],0,16*!i,16+16*!i,th,shifted(s.ax,16*!i)); int c=m[T.a0[i+2]-1]; zero(e,c,T.al[i+1]%136/2,64,th); e.mid(c,0,th,sm(th,k64(T.pd_(i+1)))); e.mid(m[T.ch(i)],0,th,sm(th,k64(UT(30,i+1ULL<<32))));}
 if(z.eta*(z.d+1)&7)zero(e,m[T.a0[1]+(T.oq-1)/68],(16+z.eta*(z.d+1))%68,(T.oq-1)%68+1,th); for(int k=0;k<7;k++)e.word(A+3,8*k,th,{S_(sLA+16+k)}),e.word(7,8*k,th,{S_(sLA+16+k)});
 for(int q=0;q<ACOLS;q++){zero(e,m[T.n0+q*T.ab+T.ab-1],(16+z.nr)%68,64,th); int c=m[T.ap+(q+1)*z.lv-1]; e.half(c,c,1,th,sUL); e.to_words(c,A+3,z.port/2,64,32,s.atop[q]);}
 for(int k=0;k<2;k++){memset(w,0,sizeof w); for(int i=0;i<8;i++)w[16+(k?z.rq:z.rows)+i]=tau(2*i); e.by_column(w,cb,T.ab,ACOLS,cv,k?s.wbz:all);} for(K&x:all)x=K1;
 for(int g=0;8*g<z.eta;g++){memset(w,0,sizeof w); for(int i=8*g;i<8*g+8&&i<z.eta;i++)axpy(w+16,s.ga+i,z.rows+8,tau(2*(i&7))),w[16+z.rows+8+i]=sm(th,tau(2*(i&7))); e.by_column(w,cb,T.ab,ACOLS,S_(sLA+8+g),all);}
 e.words(A+3,0,z.ncl,s.zerho,{lp}); e.word(A+2,16+8*31,th,{a3}); e.words(A+1,T.oq,136,s.de,{a3}); for(int i=0;i<136;i++)e.word(A+1,T.oq+8*i,s.zr[i],hw(24+(T.PJ(i%34)-8&15)));
 for(int p=0;p<4;p++)for(int i=0;i<3;i++){int at=T.oq+8*(136+4*i+p); e.word(A+1,at,s.ze[3*p+i],{lp}); if(i<2)e.word(A+1,at,s.l4[p],hw(22+i));} e.words(A+1,T.oq+8*144,7,s.l7,{a2});
 if constexpr(!E::pull){for(int k=0;k<112;k++)kv2aos(s.omz+k,h+64*k); e.symbols(6,o,1,T.nz,h,{}); for(int k=0;k<10;k++)kv2aos(s.omy+k,h+64*k); e.words(1,o,T.s.md,h,{}); kv2aos(s.ao,h); kv2aos(s.ao+1,h+64); e.words(A+2,16,z.A,h,{cv});
  for(int i=0;i<z.eta;i++){put(s.ao,tau(2*(i&7)),128,w); e.symbols(A+1,16+i,z.eta,z.d+1,w,{S_(sLA+8+i/8)});}}}

// The parts that read the opened points, child by child. Columns: the weights of a column's places, less la.
struct Columns{KV d[BLOCKS],d8[2],da[68]; void at(Pull&p){QT&T=*CONTENT; static K D[1024],g[192]; memset(D,0,sizeof D); for(int k=0;k<T.cb;k++){K t[128]; put(p.TB,p.column(k,k),128,t); memcpy(D+68*k,t,16*68);} memset(D+72+T.s.ndg,0,16*128); load(D+8,64*BLOCKS,d); memset(g,0,sizeof g); sum8(D+8,8*BLOCKS,g); load(g,128,d8);
  for(int k=0;k<T.ab;k++){K t[128]; put(p.TB,p.column(T.cb+k,k),128,t); memcpy(D+68*k,t,16*68);} D[16+AROWS]=K0; for(int i=0;i<68;i++){for(int c=0;c<64;c++)g[c]=D[16+2*i+c/32]; aos2kv(g,da+i);}}
 // f[q]: the group's column q; a[q]: the approval's, less cv
 void pull(const ContentTables&t,K*f,K*a){for(int q=0;q<COLS;q++){KV s; dotv(t.W[q],d8,2,&s); KV u; k0(&u); kc16(&s,t.m[q],&u); V*r=u.p; for(int k=0;k<BLOCKS;k++){V l=t.rq[q][k][0],h=t.rq[q][k][1],m=vx(l,gm(h,VB0)); const V*c=d[k].p; UN for(int p=0;p<16;p+=2)r[p]=vx3(r[p],gm(c[p],l),gm(c[p+1],h)),r[p+1]=vx3(r[p+1],gm(c[p],h),gm(c[p+1],m));} f[q]=hs(&u);}
  KV s; dotv(t.w,da,68,&s); alignas(64) K g[64]; kv2aos(&s,g); for(int c=0;c<32;c++)g[c]=kx(g[c],g[32+c]),g[32+c]=K0; k4n(g,5,0,1); aos2kv(g,&s); for(int q=0;q<ACOLS;q++)a[q]=evaluate(&s,1,t.r->ar.pos[q]+32);}};
static void push_content(ContentSum&s,const ContentTables&t,const K*lq,const K*la){QT&T=*CONTENT; K a[64]={},b[64]={},g[64]; static KV om[128]; for(int q=0;q<COLS;q++)a[q]=sm(t.theta,lq[q]); omega(T,t.r,a,112,om); for(int k=0;k<112;k++)ka(s.omz+k,om+k);
 for(int q=0;q<COLS;q++)b[q]=sm(a[q],kb16(t.be[q],t.m[q])); omega(T,t.r,b,10,om,1); for(int k=0;k<10;k++)ka(s.omy+k,om+k);
 for(int q=0;q<COLS;q++){K be=b[q]=sm(a[q],la[q]); SE e; sex(kb16(be,t.m[q]),&e); KV u; for(int h=0;h<2;h++)kse(t.W[q]+h,&e,&u),ka(s.colw+h,&u); BM m[8]; for(int i=0;i<8;i++)m[i]=bm(((u16*)&be)[i]); for(int k=0;k<BLOCKS;k++)UN for(int i=0;i<8;i++)bma(t.rq[q][k][0],t.rq[q][k][1],m[i],s.colr[k].p[2*i],s.colr[k].p[2*i+1]);}
 V y[128]; KV o[2],n,u; T.xl(&t.r->ar,y); T.om(&t.r->ar,y,a,o,1); ka(s.ao,o); ka(s.ao+1,o+1); T.om(&t.r->ar,y,b,o,0); kv2aos(o,g); k0(&n); for(int j=0;j<32;j++)kb(g[j],&u),kv8(&u,CELL[j],&n);
 for(int i=0;i<68;i++){km(t.w+i,&n,&u); V h=h16(u.p); K*q=(K*)&h; s.aw[2*i]=kx(s.aw[2*i],kx(q[0],q[1])); s.aw[2*i+1]=kx(s.aw[2*i+1],kx(q[2],q[3]));}}
// the summed columns, by place: the group's from 0, the approval's (less cv) from 68 cb
static void column_places(const ContentSum&s,K cv,K*c){QT&T=*CONTENT; memset(c,0,16*1152); for(int k=0;k<BLOCKS;k++){KV a,b; kpz(s.colw+k/8,~0ULL,I8+_mm512_set1_epi8(8*(k&7)),&a); km(&a,&T8,&b); ka(&b,s.colr+k); kv2aos(&b,c+8+64*k);} memset(c+72+T.s.ndg,0,16*128); axpy(c+68*T.cb+16,s.aw,AROWS,cv);}
