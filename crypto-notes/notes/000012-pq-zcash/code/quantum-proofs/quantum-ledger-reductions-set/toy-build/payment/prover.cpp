// prover.cpp: prover, public weights, Check
#include "rounds.h"
#undef X2
#include "prover.h"
int chkq(const Stm*,const Ports*); static void params(u8*); static C2 CC; static Rec RE; static KV LA,AL[NL],KE[3],XA[3][10],XH[28],PSK[4]; static K La[64],Lb[64],Lc[128],WE[NSY],PS[256],SW[17],r_[3],xi,th; static int xq[TQ];
static void lagc(){for(int i=0;i<M3;i+=64){KV t; lagn(r_[2],L3,i,&t); kv2aos(&t,Lc+i);}}
static void sws(){SW[0]=Lc[NU]; SW[1]=xi; for(int i=0;i<3;i++)for(int e=1;e<6;e++)SW[1+5*i+e]=sm(e>1?SW[5*i+e]:xi,r_[i]);}
static void c5(){K w[4]; gblk(RE.c+5,1,w); xi=w[0]; th=coinr(RE.c+5,-1,1); awords(RE.c+5); xall(th,28,XH); if(!theta(XH)){puts("theta");exit(1);} sws();}
static void psi(){K l[3]={sm(Lb[0],Lc[0]),sm(La[0],Lc[0]),sm(La[0],Lb[0])}; for(int i=0;i<3;i++){K q=sm(r_[i],r_[i]); q=sm(sm(q,q),r_[i]); for(int j=QO[i];j<QO[i+1];j++)PS[j]=l[i],l[i]=sm(l[i],q);} for(int i=0;i<4;i++)aos2kv(PS+64*i,PSK+i);}
static void ends(const C2*c){K A[8][4]={},wg[4][NG2]={},sc[NL]={},rw[8]={},ev=K0; for(int h=0;h<BETA;h++)for(int j=0;j<BK[h].n;j++)for(int s=0;s<4;s++){K&a=A[BK[h].cl[j]][s]; a=kx(a,sm(AH[h][j],Lc[4*h+s]));}
 {static K AB[8][4][32]; for(int k=0;k<8;k++)for(int s=0;s<4;s+=2){ for(int i=0;i<64;i++)B1[i]=A[k][s+(i>>5)],B2[i]=Lb[i&31]; kmul(B1,B2,AB[k][s],64);} int n=0; for(auto&d:DL_)if(d.first)B1[n]=*d.d,B2[n++]=AB[d.k][d.s][d.i]; kmul(B1,B2,B3,n); n=0; for(auto&d:DL_)if(d.first)wg[d.s][d.g]=kx(wg[d.s][d.g],B3[n++]);} for(int y=0;y<NSY;y++){K t=K0; for(int s=0;s<4;s++)t=kx(t,y<8?sm(wg[s][y>>2],jk(s,y)):wg[s][y-6]); WE[y]=t;}
 static std::vector<K> w,v; w.assign(LP.size(),K0); v.resize(RO.size()); for(size_t r=0;r<RO.size();r++)v[r]=sm(A[RO[r].cl][RO[r].s],Lb[RO[r].i]); for(auto&l:CI.L)if(l.fam!=DELF)w[l.pat]=kx(w[l.pat],sm(sm(c->de[l.cl][l.to],kap(l.pl)),v[ROI[l.cl][l.i][l.s]])); memset(AL,0,sizeof AL); for(size_t p=0;p<LP.size();p++)padd(LP[p],w[p],AL,sc); pfin(c,sc,AL,0,NL);
 w.assign(XQ.size(),K0); {int n=0; for(auto&G:XG)B1[n]=Lb[G.i],B2[n++]=Lc[4*G.h+G.s]; kmul(B1,B2,B3,n); kmul(B3,MR,B1,n); n=0; for(auto&G:XG)w[G.pat]=kx(w[G.pat],B1[n++]);} for(size_t p=0;p<XQ.size();p++)padd(XQ[p],w[p],AL,0);
 for(int b=0;b<32;b+=2)ev=kx(ev,Lb[b]); for(int n=0;n<NC;n++){if(n<52)rw[n&3]=kx(rw[n&3],Lc[n]); rw[4+(n&3)]=kx(rw[4+(n&3)],Lc[n]);} for(int s=0;s<4;s++)rw[s]=sm(rw[s],ev),rw[4+s]=kx(rw[4+s],rw[s]); rck(rw,1,KE); psi();}
static KV VV[NL],V0[4]; static void ldv(const u8*B){for(int e=0;e<NL;e++)aos2kv((K*)(B+oV)+64*e,VV+(e+25)%NL); K t[256]={}; memcpy(t,B+oV0,16*DL); for(int i=0;i<4;i++)aos2kv(t+64*i,V0+i);}
static K d3(const u8*B){static KQ x[NL]; for(int l=0;l<NL;l++)*(KV*)(x+l)=VV[l]; return kx(kx(point(&CC,x,KE,WE,1),kdot(AL,VV,NL)),kx(kdot(PSK,V0,4),pev((K*)(B+oP3),NP3,XA[2])));}
static K d4(const u8*B){KV a; k0(&a); for(int l=0;l<28;l++){u64 k=0; for(int z=0;z<64;z++)k|=(u64)(B[oZ+16*(64*l+z)+14]&1)<<z; mx(&a,k,XH+l);} return kx(kx(hs(&a),kdot(VV,XH+1,25)),kx(kdot(VV+25,XH,1),sm(xi,kdot(V0,XH,4))));}
static K kin(K a){K r=a; for(int k=1;k<64;k=2*k+1){K t=r; for(int i=0;i<k;i++)t=sm(t,t); t=sm(t,r); r=sm(sm(t,t),a);} return sm(r,r);}
static void mpoly(int i,K*P){if(!i)return madd(0,P,K0,kx(PI[1][31],PI[2][M3-1])); K p1=pev(PI[0],NP1,XA[0]); if(i==1)madd(1,P,La[0],kx(p1,sm(La[0],PI[2][M3-1]))); else madd(2,P,sm(La[0],Lb[0]),kx(sm(p1,Lb[0]),sm(La[0],pev(PI[1],NP2,XA[1]))));}
static void mv0(K*P){for(int i=0;i<3;i++)for(int j=QO[i];j<QO[i+1];j++){K a=K0; for(int e=5;e;e--)a=sm(kx(a,QW[5*i+e][j]),r_[i]); P[j]=kx(a,QW[0][j]);}}
#define LDK(p) _mm_loadu_si128((const K*)(p))
#ifdef TEST
void(*pay_hook)(int,u8*);
#define HK(i) if(pay_hook)pay_hook(i,B);
#define BL_ SRC
#else
#define HK(i)
#define BL_ BLD
#endif
static int wsane(const Wit*w){u64 x=w->w>>51|(w->cap|w->lmax)>>56; for(u64 v:w->vo)x|=v>>51; for(auto&n:w->in){x|=n.re>>1|n.j>>8|n.b>>12|n.pad|n.v>>51|n.dir>>39; for(auto&r:n.r)x|=r.lv>>1|(r.gap>2)|r.dir>>28|r.pad;} return !x;}
static int tie1(const Stm*,const u8*); static int inP; static int prove(const Stm*st,const Wit*w,const u8*ck,u8*stub,u8*B,int forcing){if(!inP)inP=1,commit_prover(),rounds_prover(); tables(); li=0; CF_=0; lt_=now(); static Ports po; fill(st,w,&po); LAP("fill") if(!forcing&&(!wsane(w)||chkq(st,&po)||tie1(st,(u8*)&po)))return 1<<20; LAP("rel")
 static u8*tb=(u8*)big(96+sizeof po+sizeof*w+sizeof*st); memcpy(tb+64+sizeof po+sizeof*w+sizeof*st,BL_,32); params(tb+32+sizeof po+sizeof*w+sizeof*st); memcpy(tb,ck,32); memcpy(tb+32,&po,sizeof po); memcpy(tb+32+sizeof po,w,sizeof*w); memcpy(tb+32+sizeof po+sizeof*w,st,sizeof*st); Xof t; gin("tk",tb,96+sizeof po+sizeof*w+sizeof*st,&t); xtract(); PL=(V*)RW; masks(&t,B); memcpy(B+oP,&po,sizeof po); LAP("masks") coefs(); LAP("coefs") commit(); LAP("commit")
 int bad=0; u64 c[8]; C2*C=&CC; static K P[8*M3+512]; rec0(&RE,st); HK(0) bad|=step(&RE,0,B,c,TR+(NLF>>10),stub); alphas(RE.c); bad|=!!gcomb(B+oG)<<6; LAP("g") HK(1) bad|=step(&RE,1,B,c,0,stub); c2get(RE.c+1,C); wprep(C,st); lconst(C); mus(C,st); urows(C); LAP("weights") round1(C); LAP("round1") asm1(C,P); for(int i=NP1;i<512;i++)bad|=!kz(P[i])<<1;
 mpoly(0,P); if(forcing>1)P[63]=target(C,B+oP); memcpy(B+oP1,P,16*NP1); HK(2) bad|=step(&RE,2,B,c,0,stub); r_[0]=coinr(RE.c+2,64,0); lag(r_[0],6,&LA); kv2aos(&LA,La); murs(La); ahs(C,&LA); xall(r_[0],5,XA[0]); LAP("asm1")
 fold1(&LA); LAP("fold1") round2(C); LAP("round2") asm2(P); for(int i=NP2;i<256;i++)bad|=!kz(P[i])<<2; mpoly(1,P); if(forcing>1)P[31]=pev((K*)(B+oP1),NP1,XA[0]); memcpy(B+oP2,P,16*NP2); HK(3) bad|=step(&RE,3,B,c,0,stub);
 r_[1]=coinr(RE.c+3,32,0); KV L; lag(r_[1],5,&L); kv2aos(&L,Lb); xall(r_[1],3,XA[1]); fold2(Lb,WR[0]); LAP("fold2") round3(C,P); for(int i=NP3;i<5*M3;i++)bad|=!kz(P[i])<<3; mpoly(2,P); if(forcing>1)P[M3-1]=pev((K*)(B+oP2),NP2,XA[1]); memcpy(B+oP3,P,16*NP3); HK(4) bad|=step(&RE,4,B,c,0,stub);
 r_[2]=coinr(RE.c+4,M3,0); lagc(); {static SE e[M3]; for(int n=0;n<M3;n++)sex(Lc[n],e+n); for(int l=0;l<NL;l++){dots(W2[0][l].p,16*NL,e,1,M3,L.p); kv2aos(&L,(K*)(B+oV)+64*((l+1)%NL));}} mv0(P); memcpy(B+oV0,P,16*DL);
 if(forcing>2){ends(C); xall(r_[2],10,XA[2]); ldv(B); P[0]=kx(P[0],sm(d3(B),kin(PS[0]))); memcpy(B+oV0,P,16);} LAP("round3") HK(5) bad|=step(&RE,5,B,c,0,stub); c5(); mult0(SW,XH,MC); mults(&LA,Lb,Lc); bad|=!!zcomb(B+oZ)<<4;
 if(forcing>3){ldv(B); KV y; kb(d4(B),&y); tha(&y,&L); for(int j=0;j<128;j++)B[oZ+16*j+14]^=((u8*)&L.p[j>>3])[0]>>(j&7)&1;} LAP("z") HK(6) bad|=step(&RE,6,B,c,0,stub); posn(RE.c+6,xq); opens(xq,B); HK(7) LAP("open") return bad|CF_<<5;}
static u64 PID_[4]; static int sane(const Stm*s){int ok=!memcmp(s->pid,PID_,32)&&s->n==2&&s->K==KS&&s->e<=KS&&s->p<=1&&!s->pad&&s->fee&&!((s->fee|s->vpos|s->vneg)>>51)&&!(s->vpos&&s->vneg)&&!(s->pid[3]>>56)&&!((s->cm[0][7]|s->cm[1][7])>>8*(OM-56)); for(u32 f=s->e;f<KS;f++)ok&=!memcmp(s->R[f],CI.Rs,64); if(!s->p)for(int i=0;i<8;i++)ok&=!s->nf[1][0][i]; return ok;}
static int record(const Stm*st,const u8*stub){tables(); CF_=0; int ok=derive(st,stub,&RE)&sane(st); C2*C=&CC; c2get(RE.c+1,C); alphas(RE.c); posn(RE.c+6,xq); for(int i=0;i<3;i++)r_[i]=coinr(RE.c+2+i,MI[i],0); LAP("v.coins") lag(r_[0],6,&LA); kv2aos(&LA,La); KV L; lag(r_[1],5,&L); kv2aos(&L,Lb); lagc(); xall(r_[0],5,XA[0]);xall(r_[1],3,XA[1]);xall(r_[2],10,XA[2]); c5(); LAP("v.points")
 wprep(C,st); LAP("v.wprep") mursv(C,st,&LA,La); LAP("v.cross") ahs(C,&LA); ends(C); LAP("v.ends") return ok&!CF_;}
static int name(const u8*y,const u64*n){u64 A[25]={}; memcpy(A,y,64); A[16]=PAD(12,0); kp(A); A[0]|=1; A[3]&=~0ULL>>1; return memcmp(A,n,32);}
#if RT==1
static int tie2(const Stm*s,const Ports*p){return name((u8*)p->B,s->a);}
#else
static int tie2(const Stm*s,const Ports*p){Sp h={}; h.add(p->B,224); h.add(p->out[0].ow,280); h.add(s->idw,32); h.pre(); kp(h.A); h.A[16]^=PAD(15,2); kp(h.A); h.A[0]|=1; h.A[3]&=~0ULL>>1; int t=!!memcmp(h.A,s->a,32); // 67 lanes, then zeros into a fifth block
 for(int j=0;j<2;j++){u8 b[32]; b[0]=j; memcpy(b+1,s->pid,31); h={}; h.add(p->out[j].ow,280); h.add(s->a,32); h.add(b,32); h.A[16]^=PAD(7,p->out[j].vx); kp(h.A); t|=p->out[j].vx>>51||memcmp(h.A,s->cm[j],OM);} return t;}
#endif
static u16 ev1(const V*c,int n,int x){V*t=PW; for(int k=7;k>=0;k--){int h=1<<k,e=n-h; BM b=bm(WB[x>>(6+k)]); for(int i=0;i<2*e;i+=2){V l=c[i],g=c[i+1]; bma(c[i+2*h],c[i+2*h+1],b,l,g); t[i]=l;t[i+1]=g;} if(c!=t)for(int i=2*e;i<2*h;i++)t[i]=c[i]; c=t; n=h;} u16 u[64]; p2u(t,u,64); for(int k=5;k>=0;k--)for(int i=0;i<(1<<k);i++)u[i]^=b16(u[i+(1<<k)],WB[x>>k]); return u[0];}
static int check(const Stm*st,const u8*stub,const u8*B){li=20; lt_=now(); int bad=!record(st,stub); static V top[TP],gp[3][512]; const int*x=xq;
 for(int q0=0;q0<TQ;q0+=8){V s[25],a[8],b[8],lf[8],e[16]; const u8*p=B+oC+CS*q0; auto cl=[&](int i){return std::min(i,TQ-1-q0);}; for(int i=0;i<8;i++)a[i]=VL(p+CS*cl(i)),b[i]=_mm512_maskz_loadu_epi8(65535,p+CS*cl(i)+64); hcol<1>(a,b,s,0,0,0); p+=80; for(int k=1;k<NB;k++,p+=128){for(int i=0;i<8;i++)a[i]=VL(p+CS*cl(i)),b[i]=VL(p+CS*cl(i)+64); if(k<BETA)hcol<0>(a,b,s,0,0,0); else hcol<2>(a,b,s,lf,0,0);}
  for(int d=0;d<10;d++){for(int i=0;i<8;i++){int t=lpos(x[q0+cl(i)])>>d&1; e[2*i+t]=lf[i]; e[2*i+1-t]=VL(p+CS*cl(i)+64*d);} hnode(e,d+1,lf);} memcpy(top+q0,lf,512);}
 u64 c[8]; for(int i=0;i<7;i++){Sp s; msg(&s,i,B,c,top); u32 n; memcpy(&n,B+oN+4*i,4); fin(&s,i,n,c); bad|=!!memcmp(c,stub+WD*i,WD)<<1;} LAP("v.hash")
 bad|=!kz(kx(LDK(B+oP1+16*63),target(&CC,B+oP)))<<2; bad|=!kz(kx(LDK(B+oP2+16*31),pev((K*)(B+oP1),NP1,XA[0])))<<3; bad|=!kz(kx(LDK(B+oP3+16*(M3-1)),pev((K*)(B+oP2),NP2,XA[1])))<<4; ldv(B); bad|=!kz(d3(B))<<5; bad|=!kz(d4(B))<<6; LAP("v.sums") rwhole(&LA,Lb,Lc,SW,XH,x); LAP("v.R") awhole(x); LAP("v.alpha")
 for(int j=0;j<GL;j++)for(int p=0;p<4;p++)((u8*)(gp[p>>1]+2*(j>>6)+(p&1)))[j&63]=B[oG+4*j+p]; bad|=!!memcmp(B+oP1-4,"\0\0\0",4)<<7; u2p((u16*)(B+oZ),gp[2],ZL,224);
 for(int q=0;q<TQ;q++){V a[16]; for(int i=0;i<16;i++)a[i]=ZV; const u8*p=B+oC+CS*q; for(int k=0;k<NB;k++){V u=VL(p),v=k?VL(p+64):_mm512_maskz_loadu_epi8(65535,p+64),l=_mm512_permutex2var_epi8(u,DE0,v),h=_mm512_permutex2var_epi8(u,DE1,v); p+=k?128:80; UN for(int j=0;j<2;j++)vmul(l,h,AQ[k][j][2*q],AQ[k][j][2*q+1],a[2*j],a[2*j+1]); vmul(l,h,RQ[q][k][0],RQ[q][k][1],a[4],a[5]);}
  alignas(16) u16 t[8]; _mm_store_si128((K*)t,l4(h16(a))); for(int j=0;j<3;j++)bad|=(t[j]!=ev1(gp[j],j<2?(GL+63)/64:224,x[q]))<<(7+j/2);} LAP("v.cols")
 return bad|tie1(st,B+oP)<<9;}
static int tie1(const Stm*st,const u8*P){static const u8 z[64]={}; int t=tie2(st,(const Ports*)P); for(int i=0;i<2;i++)t|=name(P+64*i,st->nf[0][i])||(st->p?name(P+128+64*i,st->nf[1][i]):memcmp(P+128+64*i,z,64)); return !!t;}
#include "abi.h"
