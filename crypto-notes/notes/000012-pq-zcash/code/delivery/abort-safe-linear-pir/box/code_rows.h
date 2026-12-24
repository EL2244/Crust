// RS rows over F_p (s = 1) or F_p^2 = F_p(th), th^2 = GEN (s = 2), lane-chained BLAKE3 compression, Merkle tree
#include "box.h"
#define GEN 17 // generates F_p*
static const u32 IVB[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
#define RR(x,n) (((x)>>(n))|((x)<<(32-(n))))
#define GG(a,b,c,d,x,y) v[a]+=v[b]+m[x];v[d]=RR(v[d]^v[a],16);v[c]+=v[d];v[b]=RR(v[b]^v[c],12);v[a]+=v[b]+m[y];v[d]=RR(v[d]^v[a],8);v[c]+=v[d];v[b]=RR(v[b]^v[c],7);
#define RO(a,b,c,d,e,f,g,h,i,j,k,l,n,o,p,q) GG(0,4,8,12,a,b)GG(1,5,9,13,c,d)GG(2,6,10,14,e,f)GG(3,7,11,15,g,h)GG(0,5,10,15,i,j)GG(1,6,11,12,k,l)GG(2,7,8,13,n,o)GG(3,4,9,14,p,q)
#define B3 RO(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)RO(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)RO(3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1)RO(10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6)RO(12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4)RO(9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7)RO(11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13)
static void c1(u32*o,const u32*cv,const u32*m,u32 t0,u32 t1,u32 fl){u32 v[16];for(int i=0;i<8;i++)v[i]=cv[i];for(int i=0;i<4;i++)v[8+i]=IVB[i];v[12]=t0;v[13]=t1;v[14]=64;v[15]=fl;B3 for(int i=0;i<8;i++)o[i]=v[i]^v[i+8];}
static void leafh(u32*o,const u16*x,long lp,u32 id){vx cv[8],z={0},ln={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};for(int i=0;i<8;i++)cv[i]=z+IVB[i]; // x 64-aligned, lp a multiple of 512; lane l chains word l of each 64 bytes
 for(long b=0;b<lp/512;b++){const vx*m=(const vx*)x+16*b;vx v[16];for(int i=0;i<8;i++)v[i]=cv[i];for(int i=0;i<4;i++)v[8+i]=z+IVB[i];v[12]=z+(u32)b;v[13]=ln;v[14]=z+64;v[15]=z+0x100;B3 for(int i=0;i<8;i++)cv[i]=v[i]^v[i+8];}
 u32 h[8];memcpy(h,IVB,32);for(int i=0;i<8;i++)c1(h,h,(u32*)(cv+i),id,i,0x200);memcpy(o,h,32);}
IL void node(u32*o,const u32*l,u32 id){c1(o,IVB,l,id,0,0x400);}
static u16 PW[61440];IL u32 mm(u32 a,u32 b){return a*b%PP;}
typedef struct{int a,b,b0,s,nc,dep;long lp;i16*D,*X;Lin L,Lt;u32*tr;u16*ex;int bad,at;double fr;u16*U;}Tb; // U: stored code rows (else recomputed); // bad: 1 add 1 at row 'at', 2 random rows, 3 add a least-weight codeword at 'at' (s = 1), 4 random symbol at 'at', on a share fr of the code rows
static void exps(u16*ex,u16*tw,int k,int n,int e,int o){if(n==1){ex[o]=e;return;}if(tw)tw[k]=e/2;exps(ex,tw,2*k,n/2,e/2,o);exps(ex,tw,2*k+1,n/2,e/2+30720,o+n/2);}
static void shp(Tb*t,int a,int b0,int s,int nc){if(!PW[0]){PW[0]=1;for(int i=1;i<61440;i++)if((PW[i]=mm(PW[i-1],GEN))==1)puts("gen"),exit(1);}memset(t,0,sizeof*t);t->a=a;t->b0=b0;t->s=s;t->b=s*b0;t->nc=nc;t->lp=((long)s*a+511)&~511;while(1<<t->dep<nc)t->dep++;t->ex=al(2*61440);for(int c=0;c<15;c++)exps(t->ex+4096*c,0,1,4096,4096*c,0);t->L.rows=a;t->L.tiles=t->b/32;}
// powers of u_sup g^e, u_0 = 1, u_i = i - 1 + th
static void pows(u16*A,u16*B,int n,int sup,int e){u32 g=PW[e],x=sup?mm(sup-1,g):g,y=sup?g:0,yg=mm(y,GEN),a=1,b=0;if(!sup){for(int j=0,k=0;j<n;j++,k+=e,k-=k>=61440?61440:0)A[j]=PW[k];memset(B,0,2*n);return;}for(int j=0;j<n;j++){A[j]=a;B[j]=b;u32 c=((u64)a*x+(u64)b*yg)%PP;b=((u64)a*y+(u64)b*x)%PP;a=c;}}
static void vecs(const Tb*t,int xi,u16**v){int n=t->b0;static __thread u16*B;if(!B)B=al(131072);pows(v[0],B,n,xi/61440,t->ex[xi%61440]);if(t->s==2){for(int j=0;j<n;j++)v[0][n+j]=mm(B[j],GEN);memcpy(v[1],B,2*n);memcpy(v[1]+n,v[0],2*n);}}
static void spoil(const Tb*t,int xi,u16*x){if(!t->bad)return;u32 k[8]={77},h[16];xof(h,64,k,xi,0,0);if(h[0]>=t->fr*0x1p32)return;if(t->bad==1)x[t->at]=mp(x[t->at]+1);else if(t->bad==4)x[t->at]=h[1]%PP;else if(t->bad==3){u64 s=0;for(int j=0,e=0;j<t->b0;j++,e=(e+t->ex[xi])%61440)s+=PW[e];x[t->at]=(x[t->at]+s)%PP;}else unip(x,(long)t->s*t->a,k,xi,1);}
static Tb*TJ;static u32 DS[8];
static void flj(void*_,int i){Tb*t=TJ;u16*d=(u16*)t->D+32L*t->a*i;unip(d,32L*t->a,DS,5,i);for(long j=0;j<32L*t->a;j++)d[j]=cen(d[j]);}
static void xj(void*_,int g){Tb*t=TJ;for(int i=0;i<t->b/32;i++){const i16*d=t->D+32L*t->a*i+1024L*g;i16*x=t->X+32L*t->b*g+1024L*i;for(int r=0;r<32;r++)for(int c=0;c<32;c++)x[32*c+r]=d[32*r+c];}}
static void flip(Tb*t,int th){TJ=t;if(!t->X)t->X=al(2L*t->a*t->b+64),t->Lt=dense(t->X,t->b,t->a/32);pfor(th,t->a/32,xj,0);}
static void fill(Tb*t,u32 seed,int th){t->D=al(2L*t->a*t->b+64);DS[0]=seed;TJ=t;pfor(th,t->b/32,flj,0);t->L=dense(t->D,t->a,t->b/32);}
typedef __m512 F;
#define F1 _mm512_set1_ps
IL F fm(F x,float w,float q){F W=F1(w),h=x*W,l=_mm512_fmsub_ps(x,W,h),u=_mm512_fmadd_ps(x,F1(q),F1(12582912.f))-F1(12582912.f);return _mm512_fnmadd_ps(u,F1(PP),h)+l;}
#define FB(x,y,k) {F u=fm(y,w[k][0],w[k][1]);y=x-u;x=x+u;}
static void r4(F*a,int n,int k,float(*w)[2]){int h=n/4;for(int j=0;j<h;j++){F x0=a[j],x1=a[j+h],x2=a[j+2*h],x3=a[j+3*h];FB(x0,x2,k)FB(x1,x3,k)FB(x0,x1,2*k)FB(x2,x3,2*k+1)a[j]=x0;a[j+h]=x1;a[j+2*h]=x2;a[j+3*h]=x3;}
 if(h>4)for(int i=0;i<4;i++)r4(a+i*h,h,4*k+i,w);else for(int i=0;i<4;i++){F*p=a+4*i;int e=4*k+i;F x0=p[0],x1=p[1],x2=p[2],x3=p[3];FB(x0,x2,e)FB(x1,x3,e)FB(x0,x1,2*e)FB(x2,x3,2*e+1)p[0]=x0;p[1]=x1;p[2]=x2;p[3]=x3;}}
IL F ld(const i16*p){return _mm512_cvtepi32_ps(_mm512_cvtepi16_epi32(_mm256_load_si256((void*)p)));}
IL __m256i fin(F x){F u=_mm512_fmadd_ps(x,F1(1.f/PP),F1(12582912.f))-F1(12582912.f);x=_mm512_fnmadd_ps(u,F1(PP),x);__m512i y=_mm512_cvtps_epi32(x);y=_mm512_mask_add_epi32(y,_mm512_movepi32_mask(y),y,_mm512_set1_epi32(PP));return _mm512_cvtepi32_epi16(y);}
static double T_e,T_l;
static void cj(void*_,int C){Tb*t=TJ;int c=C%15,sup=C/15,n=t->b0,s=t->s;u16 e[4096],tw[4096],*A=al(131072),*B=al(131072),*U=t->U?t->U+4096*t->lp*C:al(8192*t->lp);float(*w)[2]=al(8*4096),(*k)[6]=al(24L*n);F*y=al(4L*4096*64);double t0=now();
 exps(e,tw,1,4096,4096*c,0);for(int i=1;i<4096;i++)w[i][0]=cen(PW[tw[i]]),w[i][1]=w[i][0]/PP;pows(A,B,n,sup,0);
 for(int j=0;j<n;j++){u32 z=PW[4096*(c*(j/4096)%15)],b=mm(B[j],z);k[j][0]=cen(mm(A[j],z));k[j][2]=cen(b);k[j][4]=cen(mm(b,GEN));for(int i=0;i<6;i+=2)k[j][i+1]=k[j][i]/PP;}
 if(t->lp>(long)s*t->a)for(int i=0;i<4096;i++)memset(U+i*t->lp+(long)s*t->a,0,2*(t->lp-(long)s*t->a));
 for(int g=0;g<t->a/32;g++){const i16*X=t->X+32L*t->b*g;
  for(int j=0;j<4096;j++){F a0={0},a1={0},b0={0},b1={0};for(int i=j;i<n;i+=4096){const float*q=k[i];F x0=ld(X+32*i),x1=ld(X+32*i+16);if(s==1){a0+=fm(x0,q[0],q[1]);a1+=fm(x1,q[0],q[1]);continue;}
     F z0=ld(X+32L*(n+i)),z1=ld(X+32L*(n+i)+16);if(q[0]!=0)a0+=fm(x0,q[0],q[1]),a1+=fm(x1,q[0],q[1]),b0+=fm(z0,q[0],q[1]),b1+=fm(z1,q[0],q[1]);if(q[2]!=0)a0+=fm(z0,q[4],q[5]),a1+=fm(z1,q[4],q[5]),b0+=fm(x0,q[2],q[3]),b1+=fm(x1,q[2],q[3]);}
   y[j]=a0;y[4096+j]=a1;if(s==2)y[8192+j]=b0,y[12288+j]=b1;}
  for(int h=0;h<s;h++){F*p=y+8192*h;r4(p,4096,1,w);r4(p+4096,4096,1,w);u16*o=U+(long)h*t->a+32*g;for(int j=0;j<4096;j++)_mm512_stream_si512((void*)(o+j*t->lp),_mm512_inserti64x4(_mm512_castsi256_si512(fin(p[j])),fin(p[4096+j]),1));}}
 _mm_sfence();double t1=now();for(int i=0;i<4096;i++){spoil(t,4096*C+i,U+i*t->lp);leafh(t->tr+8*((1L<<t->dep)+4096*C+i),U+i*t->lp,t->lp,4096*C+i);}
 LK;T_e+=t1-t0;T_l+=now()-t1;UL;free(A);free(B);if(!t->U)free(U);free(w);free(k);free(y);}
static void commit(Tb*t,int th){if(!t->tr)t->tr=al(64L<<t->dep);memset(t->tr,0,64L<<t->dep);TJ=t;pfor(th,t->nc/4096,cj,0);for(long i=(1L<<t->dep)-1;i;i--)node(t->tr+8*i,t->tr+16*i,i);} // root = tr + 8
static int capb(int c){int k=0;while(1<<k<c)k++;return k;}
static long b_open(const Tb*t,int c){int k=capb(c);return c*(2L*t->s*t->a+32*(t->dep-k))+(32<<k);}
static void draw(const Tb*t,const u32*sd,int c,int*xi){u32 b[1024];xof(b,4096,sd,9,0,0);u32 M=(1u<<t->dep)-1;for(int i=0,j=0;i<c;j++){u32 x=b[j]&M;int ok=x<t->nc;for(int l=0;l<i;l++)ok&=xi[l]!=x;if(ok)xi[i++]=x;}}
// rows recomputed from the flipped table
static void openr(const Tb*t,const u32*sd,int c,u8*o,int th){int xi[c],k=capb(c),s=t->s;draw(t,sd,c,xi);u16*v[c*s],*r[c*s],*V=al(2L*c*s*t->b);for(int i=0;i<c*s;i++)v[i]=V+(long)i*t->b,r[i]=(u16*)o+(long)i*t->a;if(t->U)for(int i=0;i<c;i++)memcpy(r[i*s],t->U+t->lp*xi[i],2L*s*t->a);
 else{for(int i=0;i<c;i++)vecs(t,xi[i],v+i*s);lin(&t->Lt,(void*)v,c*s,r,th);for(int i=0;i<c;i++)spoil(t,xi[i],r[i*s]);}o+=2L*c*s*t->a;memcpy(o,t->tr+(8<<k),32<<k);o+=32<<k;for(int i=0;i<c;i++)for(long p=(1L<<t->dep)+xi[i];p>>k+1;p/=2,o+=32)memcpy(o,t->tr+8*(p^1),32);free(V);}
IL u32 dot(const u16*restrict x,const u16*restrict y,int n){u64 s=0;for(int i=0;i<n;i++)s+=(u32)x[i]*y[i];return s%PP;}
// m pairs (v, R); skip: pairs from this one on go untested (mutant)
static int test(const Tb*t,const u32*root,const u32*sd,int c,const u8*o,int m,u16**v,u16**R,int skip){int xi[c],k=capb(c),s=t->s,ok=1;draw(t,sd,c,xi);u16*x=al(2*t->lp),*V=al(4L*t->b),*e[2]={V,V+t->b};memset(x,0,2*t->lp);u32*cp=al(64<<k);const u8*q=o+2L*c*s*t->a;memcpy(cp+(8<<k),q,32<<k);q+=32<<k;for(int i=(1<<k)-1;i;i--)node(cp+8*i,cp+16*i,i);ok&=!memcmp(cp+8,root,32);
 for(int i=0;i<c;i++){memcpy(x,o+2L*i*s*t->a,2L*s*t->a);u32 h[16],y[8];leafh(y,x,t->lp,xi[i]);long p=(1L<<t->dep)+xi[i];for(;p>>k+1;p/=2,q+=32){memcpy(h+8*(p&1),y,32);memcpy(h+8*(~p&1),q,32);node(y,h,p/2);}ok&=!memcmp(y,cp+8*p,32);
  vecs(t,xi[i],e);for(int j=0;j<m&&j<skip;j++)for(int l=0;l<s;l++)ok&=dot(R[j],e[l],t->b)==dot(v[j],x+(long)l*t->a,t->a);}free(x);free(V);free(cp);return ok;}
static int ATX;
// one session; the extra masks go in clear, by a seed sent with delta.  lie: 1 spoilt row, 2 mask bit, 3 low bits, 4 top of a query, 5 top of an extra mask, 6 wrong root, 7 false path, 8 reply on St (other table), 9 first reply on St, clear pass on the true table, 10 false cap, 11 the last reply plus a codeword of least weight, 12 queries on St, extra replies true, 13 the same, told mu, with the top adjusted for 'ATX not asked'
typedef struct{Tb*t,*St;View*sv,*cv;int nq,J,c,lie,skip,th;long B[6];double S[3],C[4],P[4];int right,one,joint;}Ses;
static int run(Ses*z,u32 coin,const int*idx){Tb*t=z->t,*st=z->St?z->St:t;int nq=z->nq,J=z->J,m=nq+J,a=t->a,b=t->b,c=z->c;long*B=z->B;B[0]=b_m1(z->cv);B[1]=b_c(z->cv);B[2]=2L*nq*a+32*!!J;B[3]=2L*m*b;B[4]=c?32:0;B[5]=c?b_open(t,c):0;
 u8*m1=al(B[0]+4096),*m2=al(B[1]+4096),*m6=al(B[5]+4096);u16*rr=al(2L*m*a+64),*dl=al(B[2]+64),*tp=al(B[3]+8192),*w=al(B[3]+8192),*y=al(2L*m*b+64),*sr=al(2L*J*a+64),*r[m],*d[m],*R[m],*Y[m],mu[nq*J+1];Sec*s=al(sizeof(Sec));u32 sd[8]={coin,1},s2[8]={coin,2},s3[8]={coin,3},root[8];
 for(int j=0;j<m;j++)r[j]=rr+(long)j*a,R[j]=w+(long)j*b;for(int j=0;j<m;j++)d[j]=j<nq?dl+(long)j*a:sr+(long)(j-nq)*a,Y[j]=y+(long)j*b;u32*s4=(u32*)(dl+(long)nq*a);if(c)memcpy(root,t->tr+8,32);if(z->lie==6)root[3]^=1;
 double t0=now();gen(z->cv,s,sd,m1,r);int one=!J&&(!c||z->one);if(one)for(int i=0;i<nq;i++)for(int x=0;x<a;x++)d[i][x]=(PP-r[i][x]+(x==idx[i]))%PP;double t1=now();T_k=T_s=T_p=T_f=0;first2(z->sv,m1,m2,tp,z->th,one?(void*)d:0);double t2=now();if(!z->S[0]||t2-t1<z->S[0])z->P[0]=T_k,z->P[1]=T_s,z->P[2]=T_p,z->P[3]=T_f;if(z->lie==2)m2[3+rnd()%64*29]^=16;if(z->lie==3)m2[B[1]-1-rnd()%(b/4)]^=0xaa;
 double t3=now();if(J){xof(s4,32,s2,2,0,0);unip(r[nq],(long)J*a,s4,1,0);}unip(mu,nq*J,s2,1,0);for(int i=0;i<nq;i++){for(int x=0;x<a;x++){u64 u=r[i][x];for(int j=0;j<J;j++)u+=(u32)mu[i*J+j]*r[nq+j][x];d[i][x]=(PP-u%PP+(x==idx[i]))%PP;}for(int x=0;x<a;x++)r[i][x]=(r[i][x]+d[i][x])%PP;}double t4=now();
 if(!one){if(J)unip(sr,(long)J*a,s4,1,0);lin(z->lie==9?&t->L:&st->L,(void*)d,m,Y,z->th);if(z->lie>11)lin(&t->L,(void*)(d+nq),J,Y+nq,z->th);for(long i=0;i<(long)nq*b;i++)tp[i]=(tp[i]+y[i])%PP;memcpy(tp+(long)nq*b,Y[nq-1]+b,2L*J*b);if(z->lie==13)for(int j=0;j<J;j++)tp[0]=(tp[0]+mm(mu[j],d[nq+j][ATX]))%PP;}double t5=now();if(z->lie==4||z->lie==5){long i=(z->lie==5?(long)nq*b:0)+rnd()%b;tp[i]=(tp[i]+1)%PP;}if(z->lie==11)for(long i=(long)(m-1)*b;i<(long)(m-1)*b+t->b0;i++)tp[i]=(tp[i]+1)%PP;
 if(c)openr(t,s3,c,m6,z->th);double t6=now();if(z->lie==1)((u16*)m6)[idx[0]]=mp(((u16*)m6)[idx[0]]+1);if(z->lie==7)m6[B[5]-5]^=1;if(z->lie==10)m6[2L*c*t->s*a+40]^=1;
 double t8=now();dec(z->cv,s,m2,w);memset(w+(long)nq*b,0,2L*J*b);double t9=now(); // Dec and all tests after the last byte
 int ok=1;for(long i=0;i<(long)m*b;i++)ok&=tp[i]<PP,w[i]=(w[i]+tp[i])%PP;if(c&&!z->joint)ok&=test(t,root,s3,c,m6,m,r,R,z->skip?z->skip:m);
 for(int i=0;i<nq;i++)for(int x=0;x<b;x++){u64 u=R[i][x];for(int j=0;j<J;j++)u+=(u32)mu[i*J+j]*R[nq+j][x];Y[i][x]=u%PP;}if(z->joint){for(int i=0;i<nq;i++)memset(r[i],0,2*a),r[i][idx[i]]=1;ok&=test(t,root,s3,c,m6,nq,r,Y,nq);}double t7=now();
 z->right=1;for(int i=0;i<nq;i++)for(int x=0;x<b;x++)z->right&=Y[i][x]==mp(t->D[t->L.co[x/32]+32L*idx[i]+x%32]);
 double S[3]={t2-t1,t5-t4,t6-t5},C[4]={t1-t0,t4-t3,t9-t8,t7-t9};for(int i=0;i<3;i++)if(!z->S[i]||S[i]<z->S[i])z->S[i]=S[i];for(int i=0;i<4;i++)if(!z->C[i]||C[i]<z->C[i])z->C[i]=C[i];
 free(m1);free(m2);free(m6);free(rr);free(dl);free(tp);free(w);free(y);free(sr);free(s);return ok;}
static View*sub(View*big,View*v){memcpy(v->B,big->B,sizeof(Blk)*v->K);if(!NCK)share(v);return v;} // a prefix of big's masks (2,048 | b)
static void unsub(View*v){for(int b=0;b<v->K;b++)v->B[b].V=0,v->B[b].W=0;vfree(v);}
static View*mkv(Par*p,Tb*t,int m,int k,int srv){const Lin**L=malloc(8*m);for(int j=0;j<m;j++)L[j]=&t->L;return view(p,m,L,k,srv);}
