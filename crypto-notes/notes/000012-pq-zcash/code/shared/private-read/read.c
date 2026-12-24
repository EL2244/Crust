// Private read of a 1,638-byte record by its position. Blocks are in chain order and whitened.
// Each read of a table needs its own secret seed sd, which fixes the secret, errors and dithers: two queries under one seed reveal both positions.
#include "pack.h"
#include "wire.h"
#define RW 1638
#define NO_REPLY 255   // last byte of a reply that stands for no reply
typedef struct{size_t R;int nb,b0,id;u32 par[8];Blk B[N],T[2];}Gt;
static int TH=1;void gt_threads(int t){TH=t;}static void jg(void*a,int i){Gt*t=a;int b=t->b0+i*VL;prep(pubs(t->par,16+2*t->id,t->R,1),t->B+b,t->nb-b<VL?t->nb-b:VL);}
long gt_up(long R,int nb){return R*ubits(R)/8+3*nb+(TD+2)*4*N+32;} long gt_down(){return 3*2560+2*N+1;}
#define OK (ND<=6100&&NU<=LU&&NW<=LW&&NR<=190&&UMX<32768)
 long gt_shared(){return 4*N;}
Gt*gt_new(const u32*par,long R,int id){Gt*t=calloc(1,sizeof*t);t->R=R;t->id=id; // tables of distinct id have distinct A, errors and nonces, so one secret (one copy of the last 40,960 B) may serve the reads of ONE payment
memcpy(t->par,par,32);for(int k=0;k<2;k++)t->T[k].D=al(N*N),memset(t->T[k].D,128,N*N);return t;}
int gt_put(Gt*t,int b0,int m,const u8*rec,long n,const u32*salt){ // (re)write blocks b0.. from n records; salt[8] a block
 ND=NU=NW=NR=UMX=0;for(int b=0;b<m;b++){Blk*B=t->B+b0+b;if(!B->D)B->D=al(t->R*N),memset(B->D,128,t->R*N);for(size_t r=0;r<t->R;r++){u8 x[RW];xof(x,RW,salt+8*b,6,b0+b,r);long i=b*t->R+r;if(i<n)for(int j=0;j<RW;j++)x[j]+=rec[i*RW+j];u8*d=B->D+dof(r,0);for(int j=0;j<RW;j++)d[j/64*KB*256+j%64*4]=x[j]^128;}}
 pubs(t->par,16+2*t->id,t->R,1);int nb=t->nb;t->b0=b0;t->nb=b0+m;pfor(TH,(m+VL-1)/VL,jg,t);if(nb>t->nb)t->nb=nb;for(int k=0;k<2;k++)for(int b=b0;b<b0+m;b++)for(int i=0;i<N;i++)t->T[k].D[dof(b,i)]=(t->B[b].a[i]>>8*k)^128;prep(pubs(t->par,17+2*t->id,N,1),t->T,2);return OK;}
void gt_pub(const Gt*t,u8*sh){put(put(sh,t->T[0].a,N,16,0),t->T[1].a,N,16,0);}
void gt_query(const u32*par,long R,int nb,int id,long pl,const u32*sd,u8*up){Pub*p=pubs(par,16+2*id,R,0),*p2=pubs(par,17+2*id,N,0);u32 x[2]={pl%R,pl/R},*q=al(4*(R+N));Qry*k=al(sizeof(Qry));int b=ubits(R);keys(p,k,sd);enc(p,k,sd,16+2*id,x,1,b,q);enc(p2,k,sd,17+2*id,x+1,1,24,q+R);
 up=put(put(up,q,R,b,32-b),q+R,nb,24,8);xof(up,32,sd,4,id,0);up+=32;memcpy(up,k->y1,TD*4*N);memcpy(up+TD*4*N,k->y2,8*N);memset(k,0,sizeof(Qry));free(q);free(k);}
void gt_answer(const Gt*t,const u8*up,int C,u8*out,const int*id,int nc){size_t R=t->R;int nb=t->nb,b=ubits(R);Blk*S=al(sizeof(Blk)*nb);for(int j=0;j<nc;j++)S[j]=t->B[id[j]]; // only the nc blocks of the public cover are scanned
 Pub*p=pubs(t->par,16+2*t->id,R,1),*p2=pubs(t->par,17+2*t->id,N,1);Qry*Q_=al(sizeof(Qry)*C),**q=malloc(8*C);const u32**qv=malloc(8*C),**q2=malloc(8*C);u32*w=al(4*(R+N)*C),*Y=al(4*N),z[3*N];memset(w,0,4*(R+N)*C);
 u16*o=al(2*(size_t)C*nb*N),*oa=al(4*C*N);static i32*H[VL];static Blk L[VL];vd(*yk)[N]=al(TD*N*sizeof(vd)),*bo=al(N*sizeof(vd));
 for(int i=0;i<C;i++){u32*x=w+i*(R+N);q[i]=Q_+i;qv[i]=x;q2[i]=x+R;const u8*u=get(get(up+i*gt_up(R,nb),x,R,b,32-b),x+R,nb,24,8);memcpy(q[i]->nu,u,20*N+32);}TM=(1u<<26)-1;answer(p,S,nc,q,qv,C,b,o);free(S);TM=~0u;answer(p2,t->T,2,q,q2,C,24,oa);
 for(int g=0;g<C;g+=VL)for(int tr=0,ct[VL]={0};tr<4&&(!tr||FM);tr++){if(tr)for(int l=0;l<VL;l++)ct[l]+=FM>>l&1;FM=0;Blk*bl[VL];int m=C-g<VL?C-g:VL;for(int l=0;l<m;l++){if(!H[l])H[l]=al(4*N*HS),L[l].D=al(N*N),L[l].U=l?L->U:al(2*TD*N*N);bl[l]=L+l;FS=l;u8*D=L[l].D;memset(D,128,N*N);
   for(int e=0;e<nc;e++){int j=id[e];const u16*y=o+((size_t)(g+l)*nc+e)*N;u8 x[N];xof(x,N,q[g+l]->nu,8,j,ct[l]);for(int i=0;i<RW;i++)D[dof(j,i)]=(y[i]>>2)+x[i]^128;for(int i=0;i<410;i++)D[dof(j,RW+i)]=(y[4*i]&3|(y[4*i+1]&3)<<2|(y[4*i+2]&3)<<4|y[4*i+3]<<6)+x[RW+i]^128;}hint(p2,D,H[l]);}
  ykey(yk,q+g,m);chain(p2,H,bl,m,yk,bo);for(int i=0;i<N;i++)for(int k=0;k<2;k++){vd a={0},c={0};for(int l=0;l<m;l++)a[l]=q[g+l]->y2[k][i],c[l]=L[l].d2[k][i];bo[i]+=mv(a,c);}intt(bo);
  for(int l=0;l<m;l++){Co cq=cohort(q2+g+l,1,N,0,24);memset(Y,0,4*N);scan(L[l].D,&cq,Y);cofree(&cq);u32 s=0;for(int r=0;r<N;r++)s+=q2[g+l][r];for(int i=0;i<2*N;i++)z[i]=oa[(g+l)*2*N+i];for(int i=0;i<N;i++)z[2*N+i]=(Y[i]-128*s+sw(bo[i][l],32)+(1u<<21))>>22;
   u8*re=out+(g+l)*gt_down(),*last=put(put(re,z,3*N,10,0),L[l].a,N,16,0);
   *last=ct[l];                                                       // which candidate for the online block this reply uses
   if(tr==3&&FM>>l&1)memset(re,0,gt_down()),*last=NO_REPLY;}}          // all four failed the norm tests
 free(Q_);free(q);free(qv);free(q2);free(w);free(Y);free(o);free(oa);free(yk);free(bo);}
void gt_decode(const u32*par,long R,int id,long pl,const u32*salt,const u32*sd,const u8*sh,const u8*re,u8*rec){if(re[gt_down()-1]==NO_REPLY){memset(rec,0,RW);return;}
 Qry*k=al(sizeof(Qry));keys(pubs(par,16+2*id,R,0),k,sd);u32 a[4][N],z[3*N];u16 b[3*N];u8 m[3*N],r[N];get(sh,a[0],2*N,16,0);int ct=*get(get(re,z,3*N,10,0),a[2],N,16,0);u32 nu[8];xof(nu,32,sd,4,id,0);xof(r,N,nu,8,pl/R,ct);for(int i=0;i<3*N;i++)b[i]=z[i];
 const u32*ap[3]={a[0],a[1],a[2]};recover(k,ap,b,3,m);for(int j=0;j<N;j++)m[2*N+j]-=r[j];for(int j=0;j<N;j++)a[3][j]=m[j]|m[N+j]<<8,b[j]=j<RW?m[2*N+j]<<2|m[2*N+RW+j/4]>>2*(j&3)&3:0;ap[0]=a[3];recover(k,ap,b,1,r);xof(rec,RW,salt,6,pl/R,pl%R);for(int j=0;j<RW;j++)rec[j]=r[j]-rec[j];memset(k,0,sizeof(Qry));free(k);}
// Extends a table to nb blocks by repeating its first m, so that a full-size read can be sized and timed in little memory.
void gt_fill(Gt*t,int nb,int m){for(int b=m;b<nb;b++)if(!t->B[b].D){t->B[b]=t->B[b%m];for(int k=0;k<2;k++)for(int i=0;i<N;i++)t->T[k].D[dof(b,i)]=t->T[k].D[dof(b%m,i)];}t->nb=nb;prep(pubs(t->par,17+2*t->id,N,1),t->T,2);}
void gt_free(Gt*t,int m){for(int b=0;b<m;b++)free(t->B[b].D),free(t->B[b].U);for(int k=0;k<2;k++)free(t->T[k].D),free(t->T[k].U);free(t);trim();}
