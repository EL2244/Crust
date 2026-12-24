// check.h: coins, records, Check of a node
#include "node_slot.h"
static void rfold(const KV*LA,KV*RF){K a[64]; KV t; for(int h=0;h<2;h++){for(int j=0;j<16;j++){if(j)km(LA,&EPC[j][h],&t); else km(LA,EP+h,&t); a[j]=a[16+j]=a[32+j]=a[48+j]=hs(&t);} aos2kv(a,RF+h);}}
static void reads(const C2*c,int ty,KV(*l)[NR]){memset((void*)l,0,WM*NR*1024); if(READS[ty])READS[ty](c,l);}
// Id weights folded at (r1,r2): common part U, read part RD[ty]
static KV UC_[26],RD_[NTY][NR],rw[WM],UU_,UH_; static int ucl; // ucl: leave UC_[0..24] unexpanded
static void ufold(const NT&T,const NRec*r,const C2*c){KV t,u,x,RF[2],l[WM][NR]; K lb[192],g[64],wb[64]; for(int h=0;h<3;h++)kv2aos(r->LB+h,lb+64*h); kv2aos(&c->wb,wb);
 K a2[13]={},ct=K0; gwv(c,&u);
 k0(&x); for(int h=0;h<3;h++){kpz(&u,4*T.G>=64*h+64?~0ULL:4*T.G<=64*h?0:(1ULL<<(4*T.G&63))-1,_mm512_add_epi8(I4,_mm512_set1_epi8(16*h)),&t); kma(&t,r->LB+h,&x);} for(int z=0;z<64;z++)g[z]=SC(c,sUS+(z&3)); aos2kv(g,&t); K cs=sm(dotk(&t,&x,1),dotk(&c->wa,&r->LA,1));
 for(int w=0;w<T.W;w++)ct=kx(ct,sm(SC(c,sLT+w),lb[T.gps+w])); kms(&c->uz,sm(ct,kget(&r->LA,0)),&u);
 for(int e=0;e<32;e++)g[e]=e<25?wb[32+e]:K0,g[32+e]=e<25?a2[e>>1]:K0; aos2kv(g,&UH_); UU_=u; if(!ucl)ucx(&u,&UH_,UC_); kms(&u,wb[57],UC_+25); kb(cs,&t); kv8(&t,_mm512_maskz_mov_epi8(15,C8),UC_+25); kmz(UC_+25,ML25,UC_+25); kset(UC_+25,20,kx(kget(UC_+25,20),sm(a2[12],tau(8))));
 rfold(&r->LA,RF); for(int w=0;w<T.W;w++){kms(RF,lb[4*T.G+2*w],rw+w); kms(RF+1,lb[4*T.G+2*w+1],&t); ka(rw+w,&t);}
 for(int y=0;y<NTY;y++){if(T.c6&&!memchr(r->cls,y,T.f))continue; reads(c,y,l); for(int k=0;k<NR;k++){k0(RD_[y]+k); if(READS[y])for(int w=0;w<T.W;w++)if(knz(l[w]+k))kma(l[w]+k,rw+w,RD_[y]+k);}}}
static void uvec(const NT&T,NRec*r,const K*pw){r->uok=0; r->uu=UU_; if(T.c6){r->uh=UH_; for(int s=0;s<T.f;s++){memcpy((void*)r->ud[s],RD_[r->cls[s]],NR*1024); ka(r->ud[s],UC_+25);}}
 else{K s=K0; KV t; for(int y=0;y<NTY;y++)s=kx(s,pw[PU_+y]); kms(&UH_,s,&r->uh); memset((void*)r->ud,0,NR*1024); kms(UC_+25,s,r->ud[0]); for(int y=0;y<NTY;y++)if(READS[y])for(int k=0;k<NR;k++){kms(RD_[y]+k,pw[PU_+y],&t); ka(r->ud[0]+k,&t);}} if(!ucl)uvx(r,T.nw);}
static SinkV SV;
static void tpow(K t,K*pw){KV x[6]; pws(t,6,x); for(int i=0;i<6;i++)kv2aos(x+i,pw+64*i);}
static void hjoin(const NT&,NBody*,u8*);
static void absorb(const NT&T,u64*st,NBody*b,int i,u8*d){const Wd&w=T.w[i]; for(int k=0;k<w.B;k++){wblk(w,b->w[i],k,MIDC[4],st); kpf(st,b->In[w.c0+k]);} memset(d,0,128); memcpy(d,st,64); if(T.bt&&!i)hjoin(T,b,d);}
static void hn(const void*l,const void*r,void*o,u64*in=0){u64 s[25]={}; memcpy(s,l,64); memcpy(s+8,r,64); s[16]=MIDC[5]; if(in)memcpy(in,s,200); kp(s); memcpy(o,s,64);}
static void hjoin(const NT&T,NBody*b,u8*d){u64 s[25]={}; memset(b->hd+HDL,0,512-HDL); for(int k=0;k<4;k++){for(int i=0;i<16;i++)s[i]^=((u64*)b->hd)[16*k+i]; if(k>2)s[16]^=MIDC[17]; kpf(s,b->In[T.chd+k]);} memcpy(s+8,d,64); memset(s+16,0,72); s[16]=MIDC[18]; kpf(s,b->In[T.chd+4]); memcpy(d,s,64);} // d = H(H(hd), d)
NI void kpo(V*A,u64(*in)[25],long st,int n){V t[8]; for(int h=0;h<3;h++){tq8(A+8*h,t); for(int u=0;u<n;u++)VS(in[u*st]+8*h,t[u]);} for(int u=0;u<n;u++)in[u*st][24]=A[24][u]; V S[25]; UN for(int i=0;i<25;i++)S[i]=A[i]; kp8(S); UN for(int i=0;i<25;i++)A[i]=S[i];}
static void path8(const NT&T,const NRec*r,NBody*b,int q,V*o){int n=T.t-q<8?T.t-q:8; V A[25]={},t[8]={},w[8]; for(int k=0;k<T.cb;k++){for(int h=0;h<2;h++){for(int u=0;u<n;u++)t[u]=VL(COL(b,q+u)+128*k+64*h); tq8(t,w); for(int i=0;i<8;i++)A[8*h+i]=vx(A[8*h+i],w[i]);} for(int u=0;u<n;u++)A[16][u]^=k==T.cb-1?MIDC[2]:k<nex(T.wc)?((u64*)COL(b,q+u))[16*T.cb+k]:0; kpo(A,b->In+q*T.cb+k,T.cb,n);}
 for(int d=0;d<T.dep;d++){int m=0; for(int u=0;u<n;u++)t[u]=b->sib[(q+u)*T.dep+d],m|=(r->pos[q+u]>>d&1)<<u; tq8(t,w); for(int i=0;i<8;i++){V h=A[i]; A[i]=_mm512_mask_blend_epi64(m,h,w[i]); A[8+i]=_mm512_mask_blend_epi64(m,w[i],h); A[17+i]=ZV;} A[16]=_mm512_set1_epi64(MIDC[3]); kpo(A,b->In+T.cp+q*T.dep+d,T.dep,n);} tq8(A,o);}
static K dotw(const void*p,const KV*x,int n){static KV a[32]; load(p,n,a); if(n&63)kmz(a+n/64,(1ULL<<(n&63))-1,a+n/64); return dotk(a,x,(n+63)/64);}
static K symt(const KV*v,const K*pw){KV s[4],a[4]; sym(v,s); a2s(pw,a); return kx(kx(dotk(s,a,4),gxd(pw+PX_)),pw[P1_]);} // S(t;v) less its U terms
// Check calls no oracle beyond the record. mask: 1 sum of round 1, 2 symbol, 4 sum of round 2, 8 ct H, 16 H(t), 32 carried (wide closing), 64 evaluation of z, 128 g, 256 z, 512 digests, 1024 roots; slot 1.. of the first five: <<11
int NT::check(const Rec*r_,Body*b_){auto*r=(const NRec*)r_; auto*b=(NBody*)b_; NT&T=*this; int bad=0; u64 s[25];
 V rt[8]; for(int q=0;q<t;q++){if(!(q&7))path8(T,r,b,q,rt); VS(s,rt[q&7]); int i=r->pos[q]>>dep; if(b->fill>>i&1)memcpy(b->w[0]+o0+64*i,s,64),b->fill^=1ULL<<i; if(memcmp(b->w[0]+o0+64*i,s,64))bad|=1024;}
 memset(s,0,200); for(int i=0;i<8;i++)if(w[i].B){u8 d[128]; absorb(T,s,b,i,d); bad|=(r->pd[i]>dp)<<9; for(int e=0,x=dp*ri[i];e<=dp;e++,x++){if(e==r->pd[i]&&memcmp(d,r->d[i],wd))bad|=512; if(e<dp){if(r->pj[i]>>e&1)hn(b->xs[x],d,d,b->In[nc0+x]); else hn(d,b->xs[x],d,b->In[nc0+x]);}}} if(!cls)return bad; uvx(r,nw);
 static KV X1[5],X2[13],X3[10],X[28],z[128],v[26]; KV u,x,lp,sv[4]; K pw[384],a[64]={},c4=K0; xall(r->r1,5,X1); xall(r->r2,13,X2); pws(r->t,10,X3); tpow(r->t,pw); for(int h=0;h<4;h++)k0(sv+h),sv[h].p[0]=sg[h]; xall(r->th[0],28,X);
#define NE(x,y,m) if(!kz(kx(x,y)))bad|=m;
 for(int c=0;c<f;c++){K*p=(K*)b->w[2]+316*c,*q=(K*)b->w[3]+N2*c,*h=(K*)b->w[4]+(2*ms-1)*c; int o=c?2048:1; NE(p[63],K0,o) NE(dotw(q,sv,256),kx(dotw(p,X1,316),c6?sm(r->nv,dotw(p+316,&r->LA,64)):K0),4*o)
  K e=K0,g; if(c6||!c){load(vp(b,c),KK,v); kmz(v+25,ML25,v+25); e=dotk(v,r->Uv[c],26); if(c6)e=kx(e,pkd(v,r->u13)); g=dotk(v,X,26); c4=kx(c4,sm(g,r->xi[c])); g=symt(v,pw); if(!c6){xall(r->r3,1,&x); NE(kx(g,e),dotw(b->w[5],&x,4*f-3),32) e=K0;}}
  if(!c6){u16 xh[32]; xq(c,&x,xh); g=dotw(b->w[5],&x,4*f-3);} K y2=dotw(q,X2,N2); NE(kx(h[ms-1],e),y2,8*o) NE(dotw(h,X3,2*ms-1),sm(r->a[c],g),16*o)}
 {K*p=(K*)b->w[2]+316*f,*q=(K*)b->w[3]+N2*f; KV y[3]={}; for(int i=0;i<3;i++)y[i].p[0]=sq[i]; NE(dotw(p,&r->a1,64),r->y[0],2) if(bt)NE(p[64],r->y[0],2) if(!c6){NE(dotw(q,y,NQ),dotw(p,&r->LA,64),1<<16) y->p[0]=sz_; NE(dotw(b->w[5],y,6*f-4),dotw(q,X2,NQ),1<<17) xall(r->r3,1,&x); NE(dotw((K*)b->w[5]+4*f-3,&x,2*f-1),pkd(v,r->u13),1<<18)}}
 k0(&u); for(int e=0;e<28;e++){V l=VL(b->w[7]+128*(za+e)),h=VL(b->w[7]+128*(za+e)+64); kv8(X+e,vx(af(p2(l,PE,h),TRM[0]),af(p2(l,PO,h),TRM[1])),&u);} NE(hs(&u),c4,64)
 for(int i=NZ;i<1792;i++)if(((u16*)b->w[7])[64*za+i])bad|=512; int ne=(std::max(ng,mu*NZ)+63)/64; for(int e=0;e<ne;e++){for(int i=0;i<64;i++){int k=64*e+i; a[i]=_mm_set_epi64x(k<mu*NZ?((u16*)b->w[7])[zi(k)]:0,k>=ng?0:ps==4?((u64*)b->w[1])[k]:((u32*)b->w[1])[k]);} aos2kv(a,z+e);} evalq(T,r);
 for(int q=0;q<t;q++){u16 xh[128]; xq(r->pos[q],&x,xh,ne); k0(&u); {V a[10]={}; for(int e=0;e<ne;e++){BM m=bm(xh[e]); UN for(int i=0;i<10;i+=2)bma(z[e].p[i],z[e].p[i+1],m,a[i],a[i+1]);} UN for(int i=0;i<10;i++)u.p[i]=a[i];} km(&u,&x,&lp); for(int k=0;k<nb;k++){V l=VL(COL(b,q)+128*k),h=VL(COL(b,q)+128*k+64); V e=p2(l,PE,h),o=p2(l,PO,h),m=vx(e,gm(o,VB0)),*y=OB[q][k].p; UN for(int i=0;i<10;i+=2)lp.p[i]=vx3(lp.p[i],gm(y[i],e),gm(y[i+1],o)),lp.p[i+1]=vx3(lp.p[i+1],gm(y[i],o),gm(y[i+1],m));} K d=hs(&lp); if(d[0])bad|=128; if(d[1])bad|=256;}
 return bad;}
static void d_init(){a_init(); READS[0]=nreads; ZB=(V*)big(5*72*600*128); OB0=(KV(*)[24])big(64*960*1024); PU=(V*)big(144*18*512); PK=(KV*)big(144*4*1024);}
