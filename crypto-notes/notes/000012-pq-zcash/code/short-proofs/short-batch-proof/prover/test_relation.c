// test_relation LN K: do the outer constraints say what Check' says? It runs on a random table of 2^LN slots and a random linear claim.
// Part 1 changes one bit in every committed lane of the outer table, hashes the change up to the public digest and updates that digest.
// It compares the weighted sum of the constraints with a direct Check', which reads the inner body and hashes it with a plain sponge.
// K of the changed tables of each kind also go through the outer prover and verifier. Part 2 forges inner openings.
#include "outer_table.c"
extern int pc_lie,pc_off; extern F pc_err; int pc_tree(int l,int*depth,const u32**pos);
static u64 rs=88172645463325252ULL; static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x2545F4914F6CDD1DULL;}
#define IN_(c,l) LN_(OI,c,l)
#define OUT_(c,l) LN_(OO,c,l)
// ---- Check', on the body that the table spells
static void sponge(const u64*m,int nl,int D,u64*o){static u8 b[136<<10]; int len=8*nl,k=len/136+1; memset(b,0,136*k); memcpy(b,m,len); b[len]=D; if(HR==24)b[len+1]=0x1F; b[136*k-1]|=0x80;
 u64 s[25]={0}; for(int i=0;i<k;i++){for(int l=0;l<17;l++)s[l]^=((u64*)b)[17*i+l]; kp(s,HR);} memcpy(o,s,64);}
static void spell(int id,u64*m){for(int j=0;j<ms[id].nl;j++){int c=ms[id].c0+j/17; m[j]=IN_(c,j%17)^(j>16?OUT_(c-1,j%17):0);}}
static struct{int t,d,top,leaf[256],node[256][16]; const u32*p;}L[2]; static u64 dig[2048][8]; static F y_[256],part[2048][2]; static int eqn[2048][2];
static int digest_ok(int id){static u64 m[16384]; u64 d[8]; spell(id,m); sponge(m,ms[id].nl,ms[id].D,d); return !memcmp(d,dig[id],64);}
static int path_ok(int l,int i){static u64 m[16384]; u64 x[16],d[8]; int id=L[l].leaf[i]; u32 p=L[l].p[i]; spell(id,m); sponge(m,ms[id].nl,l?D_L1:D_L0,d);
 for(int v=0;v<L[l].d;v++){int b=p>>v&1; memcpy(x+8*b,d,64); for(int k=0;k<8;k++)x[8*!b+k]=IN_(L[l].node[i][v],8*!b+k); sponge(x,16,D_ND,d);}
 spell(L[l].top,m); return !memcmp(d,m+8*i,64);}
// the part of string id in the (at most two) equations that read it
static void parts(int id,F*o){static u64 m[16384]; spell(id,m); o[0]=o[1]=F0;
 for(int i=0;i<ntm;i++)if(tm_[i].id==id){int k=tm_[i].cl!=eqn[id][0]; for(int j=0;j<tm_[i].n;j++)o[k]=fx(o[k],fm(tm_[i].w[j],_mm_loadu_si128((F*)m+tm_[i].off+j)));}
 for(int i=0;i<nlf;i++)if(lf[i].id==id){F s=F0; for(int j=0;j<6400;j++)if(m[j/64]>>j%64&1)s=fx(s,YY[j/64/17][64*(j/64%17)+j%64]); o[0]=fx(o[0],fm(lf[i].w,s));}}
// ---- the layout, rebuilt from the order of the strings
enum{FREE,CAP,PAD,CHILD,SUBROOT,SIBLING,WORD,COLUMN,KINDS}; static const char*kn[KINDS]={"unused call","capacity","padding or constant","child in a node","subroot","sibling","hidden message","opened column"};
static int own[1<<13],lev[1<<13],idx[1<<13],up[1<<13][2],nxt[1<<13]; static u8 kind[1<<13][25];
static void layout(){memset(own,-1,sizeof own); memset(up,-1,sizeof up); memset(eqn,-1,sizeof eqn); int l=-1,i=0,nd=0,o=0;
 for(int id=0;id<nm;id++){Msg*q=ms+id; int k=q->nl/17; if(q->D==D_TOP){l++; i=0; L[l].top=id; L[l].t=pc_tree(l,&L[l].d,&L[l].p); if(q->nl!=8*L[l].t)abort();}
  for(int c=q->c0;c<=q->c0+k;c++){if(own[c]!=-1)abort(); own[c]=id; nxt[c]=c<q->c0+k; lev[c]=q->D==D_MSG?-1:l; idx[c]=q->D==D_TOP?-1:i; for(int j=0;j<25;j++)kind[c][j]=j>16?CAP:17*(c-q->c0)+j>=q->nl?PAD:q->D==D_MSG?WORD:q->D==D_TOP?SUBROOT:COLUMN;}
  if(q->D==D_MSG||q->D==D_TOP){if(!q->pub)abort(); memcpy(dig[id],q->dg,64); continue;}
  if(q->D!=(l?D_L1:D_L0)||q->pub||L[l].p[i]>>L[l].d!=i)abort(); L[l].leaf[i]=id; int c=q->c0+k;
  for(int v=0;v<L[l].d;v++){int x=nd<NNB<<LK?(NSB<<LK)+nd++:ov[o++],b=L[l].p[i]>>v&1; if(own[x]!=-1)abort(); own[x]=-2; lev[x]=l; idx[x]=i; L[l].node[i][v]=x; up[c][0]=x; up[c][1]=8*b; for(int j=0;j<25;j++)kind[x][j]=j>16?CAP:j==16?PAD:j/8==b?CHILD:SIBLING; c=x;}
  up[c][0]=-2; i++;}
 for(int i=0;i<ntm;i++){int*e=eqn[tm_[i].id],c=tm_[i].cl; if(e[0]<0||e[0]==c)e[0]=c; else if(e[1]<0||e[1]==c)e[1]=c; else abort();} for(int i=0;i<nlf;i++)eqn[lf[i].id][0]=lf[i].cl;
 int read=0,hid=0; for(int id=0;id<nm;id++)if(ms[id].D!=D_TOP)read+=eqn[id][0]>=0,hid+=ms[id].D==D_MSG; memcpy(y_,ys,16*ncl); for(int id=0;id<nm;id++)parts(id,part[id]);
 printf("layout: %d hidden messages, %d and %d columns, %d calls, %d equations; strings read by an equation %d of %d\n",hid,L[0].t,L[1].t,ns+nn,ncl,read,nm-2);}
static int check_all(){int ok=1; F s[256]; memcpy(s,y_,16*ncl); for(int id=0;id<nm;id++){F o[2]; parts(id,o); for(int k=0;k<2;k++)if(eqn[id][k]>=0)s[eqn[id][k]]=fx(s[eqn[id][k]],o[k]); if(ms[id].pub)ok&=digest_ok(id);}
 for(int l=0;l<2;l++)for(int i=0;i<L[l].t;i++)ok&=path_ok(l,i); for(int i=0;i<ncl;i++)ok&=fz(s[i]); return ok;}
// ---- the constraints, as weights on bits
static F*U_,cd[2048][8],cy[256],v0; static F wts(){Tr t; tr_init(&t,0,0,1); F v=weights(&t); free(t.buf-64); return v;}
static void bitweights(){v0=wts(); for(int c=0;c<J;c++)mkU(A+NE*c,U_+3200L*c,U_+3200L*c+1600);
 for(int id=0;id<nm;id++)if(ms[id].pub)for(int l=0;l<8;l++){ms[id].dg[l]^=1; cd[id][l]=fx(wts(),v0); ms[id].dg[l]^=1;} for(int i=0;i<ncl;i++){ys[i]=fx(ys[i],F1); cy[i]=fx(wts(),v0); ys[i]=fx(ys[i],F1);}}
static F bits(const F*u,const u64*x){F s=F0; for(int l=0;l<25;l++)for(u64 m=x[l];m;m&=m-1)s=fx(s,u[64*l+__builtin_ctzll(m)]); return s;}
static F whole(){F s=v0; for(int c=0;c<J;c++){u64 a[25],b[25]; for(int l=0;l<25;l++)a[l]=IN_(c,l),b[l]=OUT_(c,l); s=fx(s,fx(bits(U_+3200L*c,a),bits(U_+3200L*c+1600,b)));} return s;}
static struct{int c; u64 in[25],out[25];}old[1024]; static int no,pid; static u64 pd[8]; static F res;
// adds d to In(c) and carries the change along the string and up the tree; x is added to the lanes of the next call
static void change(int c,u64*d,const u64*x){for(;;){u64 s[25]; old[no].c=c; for(int l=0;l<25;l++)old[no].in[l]=IN_(c,l),old[no].out[l]=OUT_(c,l),s[l]=IN_(c,l)^=d[l]; res=fx(res,bits(U_+3200L*c,d));
  kp(s,HR); for(int l=0;l<25;l++)d[l]=s[l]^OUT_(c,l),OUT_(c,l)=s[l]; res=fx(res,bits(U_+3200L*c+1600,d)); no++;
  if(own[c]==-1)return; if(nxt[c]){if(x)for(int l=0;l<25;l++)d[l]^=x[l]; x=0; c++; continue;}
  u64 e[50]={0}; if(up[c][0]>=0){memcpy(e+up[c][1],d,64); c=up[c][0]; memcpy(d,e,200); continue;}
  if(up[c][0]==-2){int j=8*idx[c]; static u64 f[25]; for(int l=0;l<8;l++)e[(j%17+l)/17*25+(j+l)%17]=d[l]; memcpy(f,e+25,200); x=f; c=ms[L[lev[c]].top].c0+j/17; memcpy(d,e,200); continue;}
  pid=own[c]; memcpy(pd,d,64); for(int l=0;l<8;l++)dig[pid][l]^=d[l],ms[pid].dg[l]^=d[l],res=fx(res,fm(cd[pid][l],l64(d[l]))); return;}}
static void undo(){while(no--)for(int l=0;l<25;l++)IN_(old[no].c,l)=old[no].in[l],OUT_(old[no].c,l)=old[no].out[l]; no=0; if(pid>=0)for(int l=0;l<8;l++)dig[pid][l]^=pd[l],ms[pid].dg[l]^=pd[l]; pid=-1;}
// the hash checks of Check' that read call c
static int hashes_ok(int c,int lane){if(own[c]==-1)return 1; if(lev[c]<0)return digest_ok(own[c]); int l=lev[c],i=idx[c]; if(i<0)i=kind[c][lane]==SUBROOT?(17*(c-ms[own[c]].c0)+lane)/8:0; return path_ok(l,i)&&digest_ok(L[l].top);}
static u8*pf; static int outer(){Tr t; tr_init(&t,pf,1<<20,0); ob_prove(&t); size_t n=t.n; free(t.buf-64); tr_init(&t,pf,n,1); int r=ob_verify(&t)&&t.n==n; free(t.buf-64); return r;}
static void sweep(int step,int K){long n[KINDS]={0},a[KINDS]={0},b[KINDS]={0},dif=0,fixd=0,fixn=0; int ko[KINDS]={0},ka[KINDS]={0},kd=0;
 for(int c=0;c<(NSB+NNB)<<LK;c++)for(int l=0;l<(c<NSB<<LK?25:16);l++){if(rn()%step)continue; int k=kind[c][l],id=own[c]; u64 d[25]={0}; d[l]=1ULL<<rn()%64; res=F0; pid=-1; change(c,d,0);
  int h=hashes_ok(c,l),ok=h; F o[2]={F0,F0}; if(k>=WORD){parts(id,o); o[0]=fx(o[0],part[id][0]); o[1]=fx(o[1],part[id][1]); ok&=fz(o[0])&&fz(o[1]);}
  n[k]++; a[k]+=ok; b[k]+=fz(res); dif+=ok!=fz(res); if(ko[k]<K&&rn()%(256/step)==0){int r=outer(); ko[k]++; ka[k]+=r; kd+=r!=(ob_off?fz(res):check_all());}
  if(k>=WORD&&!ob_off){for(int j=0;j<2;j++)if(eqn[id][j]>=0)res=fx(res,fm(cy[eqn[id][j]],o[j])); fixn++; fixd+=h&&fz(res);} undo();}
 for(int k=0;k<KINDS;k++)printf("%s: %ld lanes, Check' accepts %ld, constraints hold %ld; outer proofs accepted %d/%d\n",kn[k],n[k],a[k],b[k],ka[k],ko[k]);
 if(!ob_off)printf("verdicts differ %ld, for outer proofs %d; with the equation's value updated both accept %ld/%ld\n",dif,kd,fixd,fixn);}
enum{NT=CH*64*1600}; static V*IN,*OUT; static F*S[2],*U0[2],*U[2],rcl[24],v,s1[1600],s2[1600]; static Wt w1,w2; static size_t np;
static void prove(){Tr t; tr_init(&t,pf,1<<20,0); ob_reset(0); pc_commit(&t,IN); tr_ch(&t,0); sb_fold(IN,OUT,rcl,S[0],S[1]); v=fx(fdot(S[0],U0[0],NT),fdot(S[1],U0[1],NT));
 for(int k=0;k<2;k++)memcpy(U[k],U0[k],16L*NT); sb_prove(&t,IN,rcl,S[0],S[1],U[0],U[1],v,&w1,&w2); pc_open(&t,IN,&w1,&w2,sb_U[0],sb_U[1],sb_S[0],sb_S[1]); ob_prove(&t); np=t.n; free(t.buf-64);}
static int verify(){Tr t; tr_init(&t,pf,np,1); ob_reset(1); pc_vroot(&t); tr_ch(&t,0); for(int k=0;k<2;k++)memcpy(U[k],U0[k],16L*NT);
 int ok=sb_verify(&t,rcl,U[0],U[1],v,&w1,s1,&w2,s2)&&pc_verify(&t,&w1,&w2,sb_U[0],sb_U[1],sb_v[0],sb_v[1])&&ob_verify(&t)&&t.n==np&&!t.bad; free(t.buf-64); return ok;}
// the opening and the outer proof alone, on a claim v1 that is off by e
static int opening(F e){Tr t; tr_init(&t,pf,1<<20,0); ob_reset(0); pc_commit(&t,IN); tr_pub(&t,&e,16); pc_err=e; pc_open(&t,IN,&w1,&w2,sb_U[0],sb_U[1],sb_S[0],sb_S[1]); ob_prove(&t); np=t.n; free(t.buf-64);
 tr_init(&t,pf,np,1); ob_reset(1); pc_vroot(&t); tr_pub(&t,&e,16); int ok=pc_verify(&t,&w1,&w2,sb_U[0],sb_U[1],fx(sb_v[0],e),sb_v[1])&&ob_verify(&t)&&!t.bad; free(t.buf-64); return ok;}
int main(int c,char**a){int LN=atoi(a[1]),K=atoi(a[2]); f_init(); sb_init(LN); pc_init(LN); ob_init(OLJ,OLK,ONS,ONN); size_t ng=(size_t)CH*64<<(LN-3); IN=big(ng*1600+65536);OUT=big(ng*1600+65536); pf=big(1<<20); U_=big(51200L*J);
 for(int k=0;k<2;k++){S[k]=big(16L*NT);U[k]=big(16L*NT+4096);U0[k]=big(16L*NT+4096); for(size_t i=0;i<2L*NT;i++)((u64*)U0[k])[i]=rn();} for(size_t i=0;i<ng*200;i++)((u64*)IN)[i]=rn(); for(int i=0;i<48;i++)((u64*)rcl)[i]=rn();
 memcpy(OUT,IN,ng*1600); for(size_t g=0;g<ng;g++)kp8(OUT+25*g,HR);
 prove(); printf("honest proof accepted %d\n",verify()); layout(); bitweights(); printf("honest table: Check' %d, constraints hold %d\n",check_all(),fz(whole())); sweep(1,K);
 int x=0,y=0,m=0; for(int id=0;id<nm;id++)if(ms[id].pub)for(int l=0;l<8;l++,m++){dig[id][l]^=2; x+=digest_ok(id); y+=fz(cd[id][l]); dig[id][l]^=2;} printf("public digest: %d lanes, Check' accepts %d, constraints hold %d\n",m,x,y);
 x=y=m=0; for(int l=0;l<2;l++)for(int i=0;i<L[l].t;i++)for(int d=0;d<L[l].d;d++,m++){int q=L[l].node[i][d]; u64 e[25]={0}; for(int j=0;j<8;j++)e[j]=e[8+j]=IN_(q,j)^IN_(q,8+j); res=F0; change(q,e,0); x+=hashes_ok(q,0); y+=fz(res); undo();} printf("halves of a node swapped: %d nodes, Check' accepts %d, constraints hold %d\n",m,x,y);
 for(ob_off=1;ob_off<8;ob_off*=2){printf("-- control: %s removed, one lane in 64\n",ob_off==1?"own constraints":ob_off==2?"link constraints":"equations"); bitweights(); sweep(64,1);} ob_off=0;
 printf("-- forged openings\ntrue claim accepted %d\n",opening(F0)); const char*s[3]={"false claim, honest messages","false claim, moved into the vector of level 1","false claim, moved into the last vector"};
 for(pc_lie=0;pc_lie<3;pc_lie++){x=y=0; for(int k=0;k<K;k++){F e=uf(rn()|1); pc_off=0; x+=opening(e); pc_off=pc_lie; y+=opening(e);} printf("%s: accepted %d/%d",s[pc_lie],x,K); if(pc_lie)printf(", with the evaluation claims of level %d removed %d/%d",pc_lie-1,y,K); puts("");}}
