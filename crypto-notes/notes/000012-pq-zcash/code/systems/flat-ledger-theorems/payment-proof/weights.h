// weights.h: tables compiled from CI, weights from coins, symbols
#include "commit.h"
#ifdef SHA2
#include "sha_vector.h"
#define SHX(e) e
#else
#define SHX(e)
#endif
constexpr int NG2=NSY-6; AI int gof(int y){return y<4?0:y<8?1:y-6;}
enum{mX=1,mIN=2,mS1=4,mS2=8,mLF=16,mO8=32,mO=64,mAN=128};
AI int mof(int y){SHX(if(y>=ySH)return sh::GRP[y-ySH]<<8;) return y<4?mLF:y<8?mX:y<yMX?mIN:y==yMX?mIN|mS1:y<=yQ?mIN|mS2:y<yOd?mO8:y<yAN?mO:mAN;}
AI K jk(int s,int y){int g=y&3,j=y<4?s:(s+3)&3; return g==3?kap(9,j):kap(j<3?3*j+g:10+g);}
struct C2{KV al,ga,ph; K alo[64],gao[64],pho[64],et[NET],de[8][32],ps[NPS+64];}; static_assert(sizeof(C2)-3072>=16384,"c2");
struct BC{int n,cl[8],pf[8];}; static BC BK[BETA]; static u64 PFM[16]; static int npf;
struct Ir{std::vector<std::array<int,2>> al; std::vector<Piece> ir; std::vector<int> ln; KV*v;}; static std::vector<Ir> LP,XQ;
struct Row{int cl,i,s,lo,hi; KV*u;}; static std::vector<Row> RO; static int ROI[8][32][4];
struct Grp{int h,i,s,pat;}; static std::vector<Grp> XG; static std::vector<Pat> XPT; struct En{u32 e,g; u8 a,byp;}; static std::vector<En> EN; static std::vector<int> PG_; static int nbt;
static std::vector<Term> TS[8][32][4]; static u16 MK1[8][32][4]; static u32 USED[8];
static K(*MU)[64][64],(*XT)[64][64],*LAM,*MR,DW[8][4][NG2][32],GG[513],SS[513],PWD[KS]; static KV GJ[4][8],*RHC; static u64 PUB[512][2]; static int nps;
static void pvec(Ir&r,const K*G,const K*S){static K a[NL][64]; for(int l:r.ln)memset(a[l],0,1024); K*f=a[0]; for(auto&p:r.ir){if(p.mode==pCOPY)for(int j=0;j<p.len;j++)f[p.src+j]=kx(f[p.src+j],G[p.dst+j]); else if(p.mode==pBC)f[p.src]=kx(f[p.src],kx(S[p.dst],S[p.dst+p.len])); else{K e=S[p.dst+p.len]; for(int j=0;j+1<p.len;j++)f[p.src+j]=kx(f[p.src+j],kx(S[p.dst+j+1],e));}} for(size_t j=0;j<r.ln.size();j++)aos2kv(a[r.ln[j]],r.v+j);}
static Ir pcomp(const Pat&P,int loc){Ir r; u32 m=0; for(Piece p:P){if(loc&&p.mode==pCOPY&&!((p.src|p.dst|p.len)&63)){for(int j=0;j<p.len;j+=64)r.al.push_back({(p.src+j)>>6,(p.dst+j)>>6}); if(p.src+p.len>1600){puts("H read");exit(1);} continue;} r.ir.push_back(p); int n=p.mode==pCOPY?p.len:p.mode==pBC?1:p.len-1; for(int j=p.src;j<p.src+n;j++){m|=1u<<(j>>6); if(j>=1600&&j<1600+HM||j>=1664){puts("H read");exit(1);}} if(p.dst+p.len>(loc?512:128)){puts("dst");exit(1);}}
 for(int l=0;l<NL;l++)if(m>>l&1)r.ln.push_back(l); r.v=(KV*)aligned_alloc(64,1024*r.ln.size()+64); return r;}
// verifier's lists: ends by (group, ps row, p bit) with shared patterns; weights of terms; rows with constants
struct Bu{u32 g,j,sig,byp;}; static std::vector<Bu> BU; static std::vector<std::vector<u16>> SG; struct Dw{K*d; u8 k,s,g,i,to,first; K w;}; static std::vector<Dw> DL_; static std::vector<int> CR,RI_; static K*B1,*B2,*B3;
static int cur_del=-2;
static void tables(){if(cur_del==DELF)return; int first=cur_del==-2; cur_del=DELF; for(auto&a:TS)for(auto&b:a)for(auto&c:b)c.clear(); memset(MK1,0,sizeof MK1); memset(USED,0,sizeof USED);
 for(auto&t:CI.T)if(t.fam!=DELF){TS[t.cl][t.i][t.s].push_back(t); MK1[t.cl][t.i][t.s]|=mof(t.y); if(t.to==t.i||t.to==t.i+1)USED[t.cl]|=1u<<t.to; if(t.pl>15||t.y<8&&!kz(kx(jk(t.s,t.y),kap(t.pl,t.sh)))){puts("term");exit(1);}}
 for(auto&a:TS)for(auto&b:a)for(auto&c:b){int n[8]={},to[2]={-1,-1}; for(auto&t:c)if(t.y<8){n[t.y]++; int&o=to[t.y>>2]; if(o>=0&&o!=t.to)n[0]=9; o=t.to;} for(int y=0;y<8;y++)if(n[y]>1||n[y]!=n[y&4]){puts("junction group");exit(1);}}
 nps=(CI.ne+63)/64; if(first)RHC=(KV*)big(1024L*nps+1024); {std::vector<K> a(64*nps+64,K0); for(auto&r:CI.R)if(r.kind==rCONST&&CI.efam[r.e]!=DELF)a[r.e]=kx(a[r.e],_mm_loadu_si128((K*)r.w)); CR.clear(); for(int j=0;j<nps;j++){int z=0; for(int i=0;i<64;i++)z|=!kz(a[64*j+i]); if(z)aos2kv(&a[64*j],RHC+CR.size()),CR.push_back(j);}} RI_.clear(); for(size_t j=0;j<CI.R.size();j++)if(CI.R[j].kind&&CI.efam[CI.R[j].e]!=DELF)RI_.push_back(j);
 DL_.clear(); memset(DW,0,sizeof DW); for(int k=0;k<8;k++)for(int s=0;s<4;s++)for(int g=0;g<NG2;g++)for(int i=0;i<32;i++){int n=0; for(auto&t:TS[k][i][s])if(gof(t.y)==g&&(t.y>7||!(t.y&3)))DL_.push_back({&DW[k][s][g][i],(u8)k,(u8)s,(u8)g,(u8)i,t.to,!n++,t.y>7?kap(t.pl,t.sh):K1});} if(!first)return;
 if(nps>NPS||CI.npub>512){puts("coins");exit(1);} PFM[npf++]=~0ULL; for(int h=0;h<BETA;h++)for(int c=0;c<8;c++){u64 m=0; for(int a=0;a<64;a++)m|=(u64)(CI.cls[h][a]==c)<<a; if(!m)continue; int p=0; while(p<npf&&PFM[p]!=m)p++; if(p==npf)PFM[npf++]=m; BC&b=BK[h]; b.cl[b.n]=c; b.pf[b.n++]=p;}
 for(auto&p:CI.lp)LP.push_back(pcomp(p,1)); memset(ROI,-1,sizeof ROI); for(auto&l:CI.L){int&r=ROI[l.cl][l.i][l.s]; if(r<0)r=RO.size(),RO.push_back({l.cl,l.i,l.s,NL,0,(KV*)aligned_alloc(64,NL*1024)}); Row&o=RO[r]; auto up=[&](int x){o.lo=std::min(o.lo,x);o.hi=std::max(o.hi,x+1);}; for(auto&a:LP[l.pat].al)up(a[0]); for(int x:LP[l.pat].ln)up(x);}
 XPT=CI.xp; std::map<std::array<int,4>,int> gm_; std::map<int,int> bp; for(auto&e:CI.E)gm_[{e.h,e.s,e.i,e.pat}]; for(auto&p:CI.P){if(!bp.count(p.bit))bp[p.bit]=XPT.size(),XPT.push_back({{p.bit,0,1,pCOPY}}); gm_[{p.h,p.s,p.i,bp[p.bit]}];} for(auto&g:gm_)g.second=XG.size(),XG.push_back({g.first[0],g.first[2],g.first[1],g.first[3]});
 for(auto&e:CI.E)EN.push_back({e.e,(u32)gm_[{e.h,e.s,e.i,e.pat}],e.a,e.byp}); for(auto&p:CI.P)PG_.push_back(gm_[{p.h,p.s,p.i,bp[p.bit]}]); nbt=(XG.size()+63)/64;
 {std::map<std::array<u32,3>,std::vector<u16>> b; std::map<std::vector<u16>,int> sg; for(auto&e:EN)b[{e.g,e.e>>6,e.byp}].push_back(e.a<<6|e.e&63); for(auto&x:b){std::sort(x.second.begin(),x.second.end()); if(!sg.count(x.second)){int n=SG.size(); sg[x.second]=n; SG.push_back(x.second);} BU.push_back({x.first[0],x.first[1],(u32)sg[x.second],x.first[2]});} size_t n=16*(BU.size()+CI.P.size()+CI.R.size()+CI.T.size()+4096); B1=(K*)big(n);B2=(K*)big(n);B3=(K*)big(n);}
 K z[129],s[129]; s[128]=K0; for(int b=127;b>=0;b--)z[b]=kap(b>>3,b&7),s[b]=kx(s[b+1],z[b]); for(auto&p:XPT){XQ.push_back(pcomp(p,0)); pvec(XQ.back(),z,s);}
 MU=(K(*)[64][64])big(65536L*nbt+64); XT=(K(*)[64][64])big(65536L*nbt+64); LAM=(K*)big(1024L*nps+1024); MR=(K*)big(1024L*nbt+1024);}
static void c2get(const Xof*x,C2*c){gout(x,c->alo,1,(16*(448+NET+nps)+1023)&~1023); aos2kv(c->alo,&c->al);aos2kv(c->gao,&c->ga);aos2kv(c->pho,&c->ph);}
AI K gdot(const C2*c,const u64*w){return bdot(&c->ga,l2p(VL(w)));}
static void wprep(const C2*c,const Stm*st){int n=0; for(auto&d:DL_)B1[n]=c->de[d.k][d.to],B2[n++]=d.w; kmul(B1,B2,B3,n); n=0; for(auto&d:DL_)*d.d=d.first?B3[n]:kx(*d.d,B3[n]),n++;
 SS[512]=K0; for(int j=511;j>=0;j--)GG[j]=k8(c->gao[j&63],1<<(j>>6)),SS[j]=kx(SS[j+1],GG[j]); for(auto&r:LP)pvec(r,GG,SS);
 for(int f=0;f<KS;f++)PWD[f]=bdot(&c->ga,l2p(vx(VL(st->R[f]),VL(CI.Rs)))); pubs(st,PUB);}
AI K locpw(const C2*c,const LocP&p){return p.fam==DELF?K0:sm(sm(sm(c->et[p.h],c->de[CI.cls[p.h][p.a]][p.to]),kap(p.pl)),PWD[p.f]);}
static K CK[8]; static void lconst(const C2*c){memset(CK,0,sizeof CK); for(auto&l:CI.C)if(l.fam!=DELF)CK[l.cl]=kx(CK[l.cl],sm(sm(c->de[l.cl][l.to],kap(l.pl)),gdot(c,l.w)));}
static K pdot(const KV*a,u64 m){KV t; UN for(int p=0;p<16;p++)t.p[p]=_mm512_maskz_mov_epi8(m,a->p[p]); return hs(&t);}
static K target0(const C2*c,K*la){lconst(c); K y=K0,A[16]; for(int p=0;p<npf;p++)A[p]=pdot(&c->al,PFM[p]); for(int h=0;h<BETA;h++)for(int j=0;j<BK[h].n;j++)y=kx(y,sm(sm(A[BK[h].pf[j]],c->et[h]),CK[BK[h].cl[j]]));
 static SE e[NPS]; int n=0; for(int j:CR)sex(c->ps[j],e+n++); KV t; dots(RHC->p,16,e,1,n,t.p); y=kx(y,kdot(&t,&c->ph,1)); memset(la,0,16*1152); n=0; for(int j:RI_)B1[n]=c->pho[CI.R[j].e&63],B2[n++]=c->ps[CI.R[j].e>>6]; kmul(B1,B2,B3,n); n=0; for(int j:RI_){auto&r=CI.R[j]; K l=B3[n++]; if(r.kind==rPUB)y=kx(y,sm(l,_mm_loadu_si128((K*)PUB[r.idx]))); else la[r.idx]=kx(la[r.idx],l);} return y;}
static K target(const C2*c,const u8*ports){static K la[1152],w[1152]; static KV a[18],b[18]; K y=target0(c,la); memcpy(w,ports,16*NPW); for(int i=0;i<18;i++)aos2kv(la+64*i,a+i),aos2kv(w+64*i,b+i); return kx(y,kdot(a,b,18));}
static void mus(const C2*c,const Stm*st){for(int j=0;j<nps;j++){KV t; ksc(&c->ph,c->ps[j],&t); kv2aos(&t,LAM+64*j);} if(DELF>=0)for(u32 e=0;e<CI.ne;e++)if(CI.efam[e]==DELF)LAM[e]=K0; memset(MU,0,65536L*nbt); for(auto&e:EN)if(!e.byp||st->p){K&d=MU[e.g>>6][e.a][e.g&63]; d=kx(d,LAM[e.e]);} for(size_t j=0;j<PG_.size();j++){auto&p=CI.P[j]; K&d=MU[PG_[j]>>6][p.a][PG_[j]&63]; d=kx(d,sm(c->alo[p.a],locpw(c,p)));}}
static void murs(const K*La){static SE e[64]; static KV v[64]; for(int a=0;a<64;a++)sex(La[a],e+a); for(int b=0;b<nbt;b++){for(int a=0;a<64;a++)aos2kv(MU[b][a],v+a); KV t; dots(v->p,16,e,1,64,t.p); kv2aos(&t,MR+64*b);}}
static void mursv(const C2*c,const Stm*st,const KV*LA,const K*La){if(DELF>=0){mus(c,st); return murs(La);} static K M[4096],al[64]; static std::vector<K> sv(SG.size()); KV t; for(int a=0;a<64;a++)ksc(&c->ph,La[a],&t),kv2aos(&t,M+64*a); for(size_t j=0;j<SG.size();j++){K x=K0; for(u16 i:SG[j])x=kx(x,M[i]); sv[j]=x;}
 km(&c->al,LA,&t); kv2aos(&t,al); int n=0; for(auto&b:BU)B1[n]=b.byp&&!st->p?K0:sv[b.sig],B2[n++]=c->ps[b.j]; for(auto&p:CI.P)B1[n]=al[p.a],B2[n++]=PWD[p.f]; kmul(B1,B2,B3,n); memset(MR,0,1024*nbt); n=0; for(auto&b:BU)MR[b.g]=kx(MR[b.g],B3[n++]);
 for(size_t j=0,e;j<PG_.size();j=e){auto&p=CI.P[j]; K x=K0; int k=CI.cls[p.h][p.a]; for(e=j;e<PG_.size()&&PG_[e]==PG_[j]&&CI.P[e].to==p.to&&CI.P[e].pl==p.pl&&CI.cls[p.h][CI.P[e].a]==k;e++)x=kx(x,B3[n++]); MR[PG_[j]]=kx(MR[PG_[j]],sm(sm(x,c->et[p.h]),sm(c->de[k][p.to],kap(p.pl))));}}
// o += w * pattern; aligned pieces go to the lane scalars sc
AI void padd(const Ir&r,K w,KV*o,K*sc){for(auto&a:r.al)sc[a[0]]=kx(sc[a[0]],k8(w,1<<a[1])); if(r.ln.empty())return; SE e; sex(w,&e); for(size_t j=0;j<r.ln.size();j++){KV t; dots(r.v[j].p,0,&e,0,1,t.p); ka(o+r.ln[j],&t);}}
static void pfin(const C2*c,const K*sc,KV*o,int lo,int hi){for(int l=lo;l<hi;l++)if(!kz(sc[l])){KV t; ksc(&c->ga,sc[l],&t); ka(o+l,&t);}}
static void urows(const C2*c){static std::vector<std::array<K,NL>> sc; sc.resize(RO.size()); memset(sc.data(),0,16*NL*RO.size()); for(auto&r:RO)memset(r.u,0,NL*1024); for(auto&l:CI.L)if(l.fam!=DELF){int r=ROI[l.cl][l.i][l.s]; padd(LP[l.pat],sm(c->de[l.cl][l.to],kap(l.pl)),RO[r].u,sc[r].data());} for(size_t r=0;r<RO.size();r++)pfin(c,sc[r].data(),RO[r].u,RO[r].lo,RO[r].hi);
 for(int s=0;s<4;s++)for(int y=0;y<8;y++)ksc(&c->ga,jk(s,y),GJ[s]+y);}
AI u128 ext(const u64(*r)[64],int a,int b,int n){int l=b>>6,o=b&63; u128 x=r[l][a]>>o; if(o+n>64)x|=(u128)r[l+1][a]<<(64-o); if(o+n>128)x|=(u128)r[l+2][a]<<(128-o); return n<128?x&(((u128)1<<n)-1):x;}
static void xtract(){PF for(size_t g0=0;g0<XG.size();g0+=64)for(size_t g=g0;g<g0+64&&g<XG.size();g++){auto&G=XG[g]; const u64(*r)[64]=RW[GR(G.h,G.i,G.s)]; u128 o[64]={}; for(auto&p:XPT[G.pat]){u128 m=p.len<128?((u128)1<<p.len)-1:~(u128)0; if(p.mode==pCOPY)for(int a=0;a<64;a++)o[a]^=ext(r,a,p.src,p.len)<<p.dst; else if(p.mode==pBC)for(int a=0;a<64;a++)o[a]^=(m&-(u128)(r[p.src>>6][a]>>(p.src&63)&1))<<p.dst;
    else if(p.len>1)for(int a=0;a<64;a++){u128 x=ext(r,a,p.src,p.len-1)<<1; for(int k=1;k<128;k*=2)x^=x<<k; o[a]^=(x&m)<<p.dst;}} for(int a=0;a<64;a++)memcpy(&XT[g>>6][a][g&63],o+a,16);}}
// ---- symbols on GF(256) lanes
AI void inp(const V*A,V*y,long s,V&d0,V&d1){V a=pk4(A),b=pk4(A+4),c=pk4(A+8),e=pk4(A+12),p0=vx(a,af(b,G2[4])),p1=vx(c,af(e,G2[4])); y[yIa*s]=p0;y[yIb*s]=p1;y[yIc*s]=pk8(A+16,ZV);y[yI24*s]=A[24]; d0=vx(p0,p1); d1=vx3(p0,b,af(c,G2[4]));}
template<int F> AI void outp(const V*A,V*y,long s){y[yOa*s]=vx(A[0],af(A[1],G2[1])); y[yOb*s]=vx(af(A[2],G2[2]),af(A[3],G2[3])); y[yOc*s]=af(pk4(A+4),G2[4]); if(F)y[yOd*s]=pk8(A+8,ZV),y[yOe*s]=A[16],y[yOf*s]=pk8(A+16,A[16]),y[yOg*s]=A[24];}
template<int m> NI void sbk(const V*RS x,V*RS y){V X[25]; chv(x,X); if(m&mX){UN for(int g=0;g<3;g++)y[yX+g]=pk8(X+8*g,ZV); y[yX+3]=X[24];} if(m&mIN){V A[25],d0,d1; linv(X,1,A); inp(A,y,1,d0,d1); if(m&mS1){V b=bz(x[25],63),e=bz(x[25],62); y[yMX]=gm(b,d0);y[yM2]=gm(e,d1);y[yQ]=gm(b,e);}}}
template<int m> NI void sfw(const V*RS x,const V*rc,V*RS y){V A[25],B[25]; UN for(int i=0;i<25;i++)A[i]=x[i]; A[0]=vx(A[0],rc[0]); lin(A,1,B,1); chi(B,A); A[0]=vx(A[0],rc[1]); lin(A,1,B,1); chi(B,A,m==mO8?8:25); A[0]=vx(A[0],rc[2]); if(m&(mO|mO8))outp<!!(m&mO)>(A,y,1); if(m&mLF){lin(A,1,B,1); UN for(int g=0;g<3;g++)y[g]=pk8(B+8*g,ZV); y[3]=B[24];}}
AI void sym1(const V*x,const V*rc,int m,V*y){SHX(if(m>>8)sh::symV(x,y+ySH,m>>8);) if(m&15){if(!(m&mIN))sbk<mX>(x,y); else if(m&mX)sbk<7>(x,y); else if(m&12)sbk<6>(x,y); else sbk<mIN>(x,y);} int f=m&112; if(f){if(f==mLF)sfw<mLF>(x,rc,y); else if(f==mO8)sfw<mO8>(x,rc,y); else sfw<mLF|mO>(x,rc,y);} if(m&mAN){V t[8]; UN for(int u=0;u<8;u++)t[u]=gm(x[u],x[8+u]); y[yAN]=pk8(t,ZV);}}
// ---- symbols on K lanes; k: three constants, stride ks, kn planes
NI void inK(KV*y,KV*d){for(int p=0;p<16;p++){V A[25]; linv(GA_->p+p,17,A); inp(A,y->p+p,16,d[0].p[p],d[1].p[p]);}}
template<int F> NI void outK(const V*k,int kn_,KV*y){for(int p=0;p<16;p++){V A[25]; UN for(int i=0;i<(F?25:8);i++)A[i]=GA_[RI(i)].p[p]; if(p<kn_)A[0]=vx(A[0],k[p]); outp<F>(A,y->p+p,16);}}
static void symK(const KQ*x,const V*k,int ks,int kn_,int m,KV*y){SHX(if(m>>8)sh::symK<17>(x->p,y+ySH,m>>8);) if(m&15){KQ c; int in=m&mIN; for(int l=0;l<25;l++){int r=l/5*5,i=l-r,o=in?l:l&7; kmuv(x[r+(i+3)%5].p,x[r+(i+4)%5].p,x[r+(i+2)%5].p,c.p); kmuv(x[r+(i+1)%5].p,c.p,x[l].p,GA_[o].p); if(m&mX){if(l%8==7)pkK(GA_+o-7,y+yX+l/8); if(l==24)y[yX+3]=*(KV*)(GA_+o);}}
  if(in){KV d[2],b,e; inK(y,d); if(m&12){for(int p=0;p<16;p++)b.p[p]=bz(x[25].p[p],63); km(&b,d,y+yMX);} if(m&mS2){for(int p=0;p<16;p++)e.p[p]=bz(x[25].p[p],62); km(&e,d+1,y+yM2); km(&b,&e,y+yQ);}}}
 if(m&112){linK<1>(x,k,kn_); chiK(25); linK<0>(GA_,k+ks,kn_); chiK(m&(mLF|mO)?25:8); if(m&mLF)linKp(k+2*ks,kn_,y); if(m&mO)outK<1>(k+2*ks,kn_,y); else if(m&mO8)outK<0>(k+2*ks,kn_,y);}
 if(m&mAN){for(int u=0;u<8;u++)km((KV*)(x+u),(KV*)(x+8+u),(KV*)(GA_+u)); pkK(GA_,y+yAN);}}
