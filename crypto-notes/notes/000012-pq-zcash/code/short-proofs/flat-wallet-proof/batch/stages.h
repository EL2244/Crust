// stages, weights and rounds of the batch prover
static Tr T;static u8*pf,*XB;static size_t npf;static F*om,*nu,*cf,*S[2],*U[2],*lw,*ea,*eb_,*al,*be,rc[16],v,XP[64],Tc[4096],Cc[4096];static C3*c3f;static Wt w1,w2;static E*BT;static u64 tm_[24],t0;
#define LA(i) {u64 q_=nanos();tm_[i]+=q_-t0;t0=q_;}
#define X64 _mm_set_epi64x(1,0)
static F coin(){return tr_ch(&T,1);}
static int NRB;static void n0(){if(T.buf)free(T.buf-64);long xb=8L*G.npub*n;memcpy(pf,XB,xb);tr_init(&T,pf+xb,8<<20,0);kb_commit(&T,IN);u8 d[32];g_dig((F*)XB,xb/16,1,d);tr_pub(&T,d,32);static u64 z_[256];for(int i=0;i<128;i++)z_[2*i]=i+2;tr_pub(&T,z_,2048);
 F a[32];tr_xof(&T,5,a,LN+NRB);memcpy(rc,a,256);long R=G.az.size()+G.fx.size();if(R>65536)abort();nu[16]=F1;for(long i=1;i<R;i++){int b=31-__builtin_clz(i);nu[16+i]=fm(nu[16+(i^1<<b)],a[LN+b]);}memset(om,0,16*G.w.size());for(u32 i=0;i<G.az.size();i++)om[G.az[i]]^=nu[16+i];v=F0;}
static F pull(int l){F c=F0;for(u32 i:LV[l].pull){const Wire&w=G.w[i];F o=om[i];if(w.k)c^=fm(o,KCf[w.k]);for(u32 j=0;j<w.nx;j++)om[G.X[w.x0+j]]^=o;for(u32 j=0;j<w.nl;j++){LT q=G.L[w.l0+j];om[q.w]^=fm(o,KCf[q.c]);}}v^=c;return c;}
static F crd(int k,F*m){tr_send(&T,m,2);F r=coin();v^=fm(rc[k],m[0]^m[1])^fm(r,m[0]^fm(r,m[1]));return r;}// q=q0+m0 X+m1 X^2, q0=v+r(m0+m1)
static F pround(int k,int h,int lh,F*t2){static F e[2048],y[8];F m[2]={F0,F0},q1=F0;int nl=lh?lh:8,st=lh?lh:8;eqt(rc,lh?0:k,e);eqt(rc+(lh?k+1:LN-3),lh?LN-1-k:3,y);
 for(int j=0;j<h;j++)for(int i=0;i<nl;i++){F w=fm(e[j],y[i]),*t=Tc+16*j+i;q1^=fm(w,t[0]^t[st]);m[1]^=fm(w,t2[8*j+i]);}m[0]=q1^m[1];
 F r=crd(k,m);for(int j=0;j<h;j++)for(int i=0;i<nl;i++){F*t=Tc+16*j+i,z=t2[8*j+i];Tc[8*j+i]=t[0]^fm(r,t[0]^t[st]^z^fm(r,z));}return rc[k]=r;}
#define FO(a,b) ex(a,em(x,ex(a,b)))
static void clients(int l){Lv&L=LV[l];long E_=L.u.size();static F t2[2048];const u32*cv=L.cv.data();for(long i=0;i<L.tv.size();i++)c3f[i]=c3(om[L.tw[i]]);
#define PUT(o,a) {E r_=red(a);for(int i=0;i<8;i++)(o)[i]=eg(&r_,i);}
 for(int g=0;g<ng;g+=2){E*W=WV+(size_t)g*NOP+L.of,*X=W+NOP,*B=BT+g*E_;const u32*t=L.t0.data();static Ac d[3];d[0]=d[1]=d[2]=A0;
  for(long e=0;e<E_;e++){Ac a=A0,c=A0;PF(W+e+8);PF(X+e+8);for(u32 j=t[e];j<t[e+1];j++){u32 p=cv[j+24];PF(W+p);PF(X+p);p=cv[j];mcb(&a,W[p],c3f+j);mcb(&c,X[p],c3f+j);}E p=red(a),q=red(c);_mm512_stream_si512(&B[e].l,p.l);_mm512_stream_si512(&B[e].h,p.h);_mm512_stream_si512(&B[e+E_].l,q.l);_mm512_stream_si512(&B[e+E_].h,q.h);
   if(l>1)mac(d,W[e],p),mac(d+1,X[e],q);mac(d+2,ex(W[e],X[e]),ex(p,q));}
  PUT(t2+4*g,d[2])if(l>1){PUT(Cc+8*g,d[0])PUT(Cc+8*g+8,d[1])for(int i=0;i<16;i++)Cc[8*g+i]^=Tc[8*g+i];}}_mm_sfence();LA(4)
 for(int k=LN-4,h=ng/2,f=1;k>=0;k--,h/=2,f*=2){E x=eb(pround(k,h,0,t2));for(int j=0;j<h;j+=2){Ac a=A0;E*p=BT+2L*j*f*E_,*q=p+2*f*E_;// folded group j lives in slots 2jf (u), 2jf+1 (b)
   if(f==1){E*W=WV+2L*j*NOP+L.of;for(long e=0;e<E_;e++){E*w=W+e,u0=FO(w[0],w[NOP]),b0=FO(p[e],p[e+E_]),u1=FO(w[2*NOP],w[3*NOP]),b1=FO(q[e],q[e+E_]);p[e]=u0;p[e+E_]=b0;q[e]=u1;q[e+E_]=b1;mac(&a,ex(u0,u1),ex(b0,b1));}}
   else if(h>1)for(long e=0,o=f*E_;e<E_;e++){E u0=FO(p[e],p[e+o]),b0=FO(p[e+E_],p[e+E_+o]),u1=FO(q[e],q[e+o]),b1=FO(q[e+E_],q[e+E_+o]);p[e]=u0;p[e+E_]=b0;q[e]=u1;q[e+E_]=b1;mac(&a,ex(u0,u1),ex(b0,b1));}
   else for(long e=0;e<2*E_;e++)p[e]=FO(p[e],p[e+f*E_]);PUT(t2+4*j,a)}}
 for(int k=LN-3,h=4;h;k++,h/=2){V s=vx(_mm512_setr_epi64(0,1,2,3,4,5,6,7),_mm512_set1_epi64(h));
#define SW(a) (E){_mm512_permutexvar_epi64(s,a.l),_mm512_permutexvar_epi64(s,a.h)}
  Ac a=A0;for(long e=0;e<E_;e++)mac(&a,ex(BT[e],SW(BT[e])),ex(BT[e+E_],SW(BT[e+E_])));PUT(t2,a)E x=eb(pround(k,1,h,t2));for(long e=0;e<2*E_;e++)BT[e]=FO(BT[e],SW(BT[e]));}
 for(long e=0;e<E_;e++)ea[e]=eg(BT+e,0),eb_[e]=eg(BT+e+E_,0);LA(5)}
static int stage(int l){Lv&L=LV[l];F c=pull(l),m[2],x[32],s=F1;int E_=L.u.size(),z[32],k=0;for(int i=0;i<n;i++)Tc[i]^=c;if(!E_)return 1;
 LA(3)clients(l);
 for(int e=E_;e>1;e=(e+1)/2,k++){int h=(e+1)/2;z[k]=e;memset(ea+e,0,128);memset(eb_+e,0,128);m[0]=fdot(ea,eb_+h,h+3&~3);m[1]=fdot(ea+h,eb_,h+3&~3);
  tr_send(&T,m,2);F r=x[k]=coin();v=m[0]^fm(r,v^fm(r,m[1]));s=fm(s,r);{V y=_mm512_broadcast_i32x4(r);int i=0;for(;i+4<=h;i+=4)VS(ea+i,vx(VL(ea+i),vm(y,VL(ea+h+i)))),VS(eb_+i,vx(VL(eb_+h+i),vm(y,VL(eb_+i))));for(;i<h;i++)ea[i]^=fm(r,ea[h+i]),eb_[i]=eb_[h+i]^fm(r,eb_[i]);}}
 m[0]=ea[0];tr_send(&T,m,1);F r=coin();if(fz(s))return 0;s=finv(s);v=fm(s,v^fm(r,m[0]));al[0]=fm(r,s);be[0]=fm(m[0],s);
 while(k--){int e=z[k],h=(e+1)/2;for(int i=0;i<h;i++)al[h+i]=fm(al[i],x[k]),be[h+i]=be[i],be[i]=fm(be[i],x[k]);}
 int no=L.ops.size();if(l>1)for(int i=0;i<no;i++)cf[i]=om[L.ops[i]];for(int e=0;e<E_;e++){om[L.u[e]]^=al[e];for(u32 j=L.t0[e];j<L.t0[e+1];j++)om[L.tv[j]]^=fm(be[e],om[L.tw[j]]);}
 LA(3)if(l>1){for(int i=0;i<no;i++)c3f[i]=c3(cf[i]^om[L.ops[i]]);c3f[no]=c3(F0);for(int g=0;g<ng;g++){E*W=WV+(size_t)g*NOP+L.of;Ac a=A0;for(int i=0;i<no;i+=2){PF(W+i+16);PF(W+i+17);mcb2(&a,W[i],c3f+i,W[i+1]);}PUT(Tc+8*g,a)for(int i=0;i<8;i++)Tc[8*g+i]^=Cc[8*g+i];}LA(6)}return 1;}
AI void lwa(const u32*l,F o,int st){F h=fm(o,X64);for(int i=0;i<4;i+=st)if(l[i]!=NOL)lw[l[i]]^=i<2?o:h;}
AI void lwb(const u32*l,F o){if(l[0]!=NOL)lw[l[0]]^=o;if(l[1]!=NOL)lw[l[1]]^=fm(o,X64);}
static void leaves(){pull(0);static F e[4096],px[16384];static u64 pl[2][16384];memset(lw,0,32L*ST);memset(px,0,sizeof px);F*q=nu+16+G.az.size();for(u32 i=0;i<G.fx.size();i++)lwa(G.fx[i].ln,q[i],1),lwb(G.fx[i].ln+4,q[i]),v^=fm(q[i],uf(G.fx[i].c));
 for(u32 i:ord){const Wire&w=G.w[i];if(w.t==2)px[w.k]^=om[i];else if(w.t!=1&&!w.map)lwa(w.ln,om[i],w.t?2:1);}eqt(rc,LN,e);for(int k=0;k<G.npub+8;k++)pl[0][k]=px[k][0],pl[1][k]=px[k][1];for(int i=0;i<n;i++){V a=ZE,b=ZE;for(u32 k=0;k<G.npub;k+=8){V x=_mm512_maskz_loadu_epi64((1<<G.npub)-1,XB+8L*(i*G.npub+k)),y=VL(pl[0]+k),z=VL(pl[1]+k);a=vx3(a,CL(x,y,0),CL(x,y,0x11));b=vx3(b,CL(x,z,0),CL(x,z,0x11));}F l=vh(a),h=vh(b);v^=fm(e[i],fred(l^_mm_slli_si128(h,8),_mm_srli_si128(h,8)));}}
AI void axp(F*o,F a,const F*b,int m){V x=_mm512_broadcast_i32x4(a);for(int i=0;i<m;i+=4)VS(o+i,vx(vm(x,VL(b+i)),VL(o+i)));}
static void mkU(){for(int k=0;k<2;k++)for(long l=0;l<(k?CHL*1600:ST);l++){F a=lw[2*l+k],*o=U[k]+64*l;V x=_mm512_broadcast_i32x4(a);for(int i=0;i<64;i+=4){V y=VL(XP+i),h=CL(x,y,1);VS(o+i,vx3(CL(x,y,0),_mm512_bslli_epi128(h,8),CL(h,_mm512_set1_epi64(0x87),1)));}}
 for(u32 i:ord){const Wire&w=G.w[i];if(!w.t&&w.map){Mp*m=MP+w.map;for(int a=0;a<m->na;a++){int b=m->by[a];for(int j=0;j<2;j++){u32 l=w.ln[b/8*2+j];if(l!=NOL)axp(U[l&1]+64L*(l>>1)+b%8*8,om[i],(F*)&G.mp[128*w.map+8*b],8);}}}}}
// admission: eight fresh records a pass; if one is refused the others wait and are run again in full groups (a good leaf costs at most two passes, a junk one); at the end copies; returns 0 if none passes
static long nq,qh,live;static int admit(){long k=-1,w[16];int m=0;live=qh=0;for(int g=0;g<ng;){int f=0,re=m>=8||qh>=nq;long*r=ro+8*g;if(re){if(k<0)return 0;for(int i=0;i<8;i++)r[i]=m?w[--m]:k;}else for(int i=0;i<8;i++)if(qh<nq)r[i]=(long)G.rec*(qh++%nd),f|=1<<i;else r[i]=r[0];int b=phw(g);LA(1)if(!adm)b=0;if(re&&b)abort();for(int i=0;i<8;i++)if(f>>i&1){if(live==n)f^=1<<i,qh--;else if(b>>i&1)drop++;else live++;}if(live==n)nq=qh;if(re||!b&&f==255)k=r[0],g++;else for(int i=0;i<8;i++)if((~b&f)>>i&1)k=w[m++]=r[i];}return 1;}
static void prove(){t0=nanos();npf=0;if(!admit())return;for(long g=0;g<ng;g++)for(int s=G.ncall;s<64*CHL;s++)memcpy(OUT+g*ST+25*s,IN+g*ST+25*s,1600),kp8(OUT+g*ST+25*s,HR);LA(0)// a refused record is replaced by an admitted one
 if(fl_l>=0&&fl_m){V*I=IN+(size_t)(fl_c/8)*ST,*O=OUT+(I-IN);long s=fl_l/50*25;((u64*)(I+fl_l/2))[fl_c&7]^=1ULL<<fl_b;if(s<CHL*1600)memcpy(O+s,I+s,1600),kp8(O+s,HR);}
 for(int i=0;i<n;i++)memcpy(XB+8L*G.npub*i,RS+ro[i],8*G.npub);if(fl_p>=0)XB[8*(3*G.npub+fl_p)]^=1;n0();LA(2)memset(Tc,0,16*n);
 for(int l=DM;l;l--)stage(l);leaves();mkU();LA(7)sb_fold(IN,OUT,rc,S[0],S[1]);LA(8)sb_prove(&T,IN,rc,S[0],S[1],U[0],U[1],v,&w1,&w2);LA(9)kb_open(&T,&w1,&w2,LCP);LA(10)npf=T.n+8L*G.npub*n;}
