// power sums, one upload, twisted r', rows carry their path, a witness hashes R'.  usage: power_sums rows cols Q needs J k workers [neg]; LIES=a,b runs lies a to b - 1; NCK: no circular key; J = 0: no check (no path columns, one message)
#include "box.h"
#include "blake3.h"
typedef __m512i Z;static u16 PW[61440];static int a,b,Qn,dp,nl,PT;static i16*M,*X;static u32*RT,ROOT2[8];
IL u32 mm(u32 x,u32 y){return x*y%PP;}static u32 inv(u32 d){u32 r=1;for(int z=PP-2;z;z>>=1,d=mm(d,d))if(z&1)r=mm(r,d);return r;}
IL Z sb(Z x,Z y){Z r=_mm512_sub_epi16(x,y);return _mm512_mask_add_epi16(r,_mm512_cmplt_epu16_mask(x,y),r,_mm512_set1_epi16(PP));}
static const vx LN={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
#define CMP(t0,t1,fl) {vx v[16],z={0};for(int i=0;i<8;i++)v[i]=cv[i];for(int i=0;i<4;i++)v[8+i]=z+IVB[i];v[12]=t0;v[13]=z+(u32)(t1);v[14]=z+64;v[15]=z+(u32)(fl);B3 for(int i=0;i<8;i++)cv[i]=v[i]^v[i+8];}
typedef vx vxu __attribute__((aligned(4)));
static void up(u32*o,long so,const u32*x,long sx,int n,u32 id,u32 fl){for(int j=0;j<n/2;j+=16){vx m[16],cv[8],z={0};for(int i=0;i<8;i++)m[i]=*(vxu*)(x+i*sx+j),m[8+i]=*(vxu*)(x+i*sx+j+n/2),cv[i]=z+IVB[i];CMP(LN+(u32)(j+n/2),id,fl)for(int i=0;i<8;i++)*(vxu*)(o+i*so+j)=cv[i];}} // node j = H(j, j + n/2); words apart
static const u32*climb(u32*h,const u32*q,int j,int n,int e,u32 id,u32 fl){for(;n>e;n/=2,j%=n,q+=8){u32 x[16];int r=j>=n/2;memcpy(x+8*r,h,32);memcpy(x+8-8*r,q,32);c1(h,IVB,x,j%(n/2)+n/2,id,fl);}return q;}
#define RS (2L*nl+64)
static void fl(void*_,int t){u32 k[8]={9};u16*d=(u16*)M+32L*b*t;if(t<a/32-PT){unip(d,32L*b,k,5,t);for(long j=0;j<32L*b;j++)d[j]=cen(d[j]);}}
static void rh(void*_,int g){Z ix=(Z)(LN*16u);vx cv[8],m[16],z={0};Z y[16];for(int i=0;i<8;i++)cv[i]=z+IVB[i];for(int t=0;t<a/32-PT;t++){const Z*d=(Z*)M+(long)t*b+16*g;for(int i=0;i<16;i++)y[i]=_mm512_mask_add_epi16(d[i],_mm512_movepi16_mask(d[i]),d[i],_mm512_set1_epi16(PP));for(int i=0;i<16;i++)m[i]=(vx)_mm512_i32gather_epi32(ix,(u32*)y+i,4);CMP(LN+(u32)(16*g),t,0x800)}for(int i=0;i<8;i++)*(vxu*)(RT+i*RS+16*g)=cv[i];}
static void pj(void*_,int r){u32 q[8*12+2]={0};u64 s[256]={0};int j=r,k=0;for(long n=nl,f=0;n>32;f+=n,n/=2,j%=n)for(int w=0;w<8;w++)q[k++]=RT[w*RS+f+(j^n/2)];get((u8*)q,s,(256*dp+14)/15,15);for(int i=0;i<32*PT;i++)M[32L*b*(a/32-PT+i/32)+32L*r+i%32]=cen(s[i]);}
static void xj(void*_,int t){Z P=_mm512_set1_epi16(PP);for(int j=0;j<Qn;j++){const Z*d=(Z*)M+(long)t*b;Z*o=(Z*)X+((long)j*(a/32)+t)*b;for(int i=0;i<b;i++){u32 w=((u32)PW[(long)i*j%61440]<<16)%PP;Z y=_mm512_mask_add_epi16(d[i],_mm512_movepi16_mask(d[i]),d[i],P);y=sb(_mm512_mulhi_epu16(y,_mm512_set1_epi16(w)),_mm512_mulhi_epu16(_mm512_mullo_epi16(y,_mm512_set1_epi16(w*4097u)),P));o[i]=_mm512_mask_sub_epi16(y,_mm512_cmpgt_epu16_mask(y,_mm512_set1_epi16(PP/2)),y,P);}}}
static int LIE;
static int ver(int r,const u16*y,const u32*cap){u32 h[8],q[128]={0};u64 s[256];int ok=1;memcpy(h,IVB,32);for(int t=0;t<a/32-PT;t++)c1(h,h,(u32*)(y+32*t),r,t,0x800);for(int i=0;i<32*PT;i++)s[i]=y[a-32*PT+i]&32767,ok&=y[a-32*PT+i]<32768|LIE==12;put((u8*)q,s,32*PT,15);for(int i=8*dp;i<128;i++)ok&=!q[i]|LIE==10&r==1;climb(h,q,r,nl,32,1,0x1000);return ok&!memcmp(h,cap+8*(r&31),32);}
static void hw(u32*h,const u16*y,long n,const u32*sd){u32 x[16];memcpy(x,ROOT2,32);memcpy(x+8,sd,32);c1(h,IVB,x,n,0,0x2000);for(long i=0;i<n;i+=32)c1(h,h,(u32*)(y+i),i,1,0x2000);}
static void nz(u16*r,const u32*k){unip(r,b+64,k,1,0);for(int i=0,j=b;i<b;i++)while(!r[i])r[i]=r[j++];}
static void tw(u16**o,const u16*x,int n){for(int t=0;t<n;t++)for(int i=0,e=0;i<b;i++,e+=t,e-=e>=61440?61440:0)o[t][i]=mm(x[i],PW[e]);}
int main(int n,char**g){if(n<8)return fputs("usage: power_sums rows cols Q needs J k workers [neg]\n",stderr),2;b=atoi(g[1]);a=atoi(g[2]);Qn=atoi(g[3]);int nd=atoi(g[4]),J=atoi(g[5]),k=atoi(g[6]),th=atoi(g[7]),neg=n>8?atoi(g[8]):0,m=J?Qn+J-1:0;if(Qn<1||nd<0||nd>Qn||J<0||Qn>64||J>63||Qn+m>64||k<1||k>KM)return fputs("Q, needs, J or k out of range\n",stderr),2;NCK=!!getenv("NCK");for(nl=32;nl<b;nl*=2)dp++;PT=J?(256*dp/15+33)/32:0;
 PW[0]=1;for(int i=1;i<61440;i++)PW[i]=mm(PW[i-1],17);u32 sd[8]={1};Par*p=par(sd);M=al(2L*a*b+(1<<22));X=al(2L*a*b*Qn+(1<<22));RT=al(32*RS);pfor(th,a/32,fl,0);Lin L=dense(M,b,a/32),LX=dense(X,b,a/32*Qn);
 if(J){pfor(th,b/16,rh,0);for(long n=nl,o=0;n>1;o+=n,n/=2)up(RT+o+n,RS,RT+o,RS,n,1,0x1000);for(int i=0;i<8;i++)ROOT2[i]=RT[i*RS+2*nl-2];pfor(th,b,pj,0);}pfor(th,a/32,xj,0);
 printf("SUMS rows %d cols %d (payload %.1f MB) Q %d needs %d J %d k %d NCK %d | copies %.2f GB",b,a,b*(double)(a-32*PT)*127/64e6,Qn,nd,J,k,NCK,2e-9*a*b*Qn);
 const Lin*Ls[1]={&LX};View*V=view(p,1,Ls,k,1);long nq=(long)Qn*a,nc=nq+(long)m*a;prep(V,th);printf(" | prep core-s %.1f, %d blocks, %.2f GB\n",T_h+T_c+T_u,V->K,b_hint(V)/1e9);
 u8*q1=al(b_m1(V)+64),*q2=al(b_c(V)+64);u16*r=al(2*b),*dl=al(2*b),*rp=al(2*b+256),*old=al(2*b+256),*z[64],*o[64],*tp=al(2*nc+64),*w=al(2*nc+64),*S_=al(2*nq),*wr_=al(2*nc),mu[64];u32 cap[256],h1[8],h2[8];for(int j=0;j<Qn+m;j++)z[j]=al(2*b),o[j]=al(2*a);Sec*S=al(sizeof(Sec));
 printf("up m1 %ld (keys %ld) dl %d seeds %d; down c %ld tops %ld R' %ld cap %d witness %d; total %ld\n",b_m1(V),b_key(k),2*b,64*!!J,b_c(V),2*nq,2L*m*a,1024*!!J,32*!!J,b_m1(V)+2*b+b_c(V)+2*nc+1120*!!J);
 const char*nm[]={"true","top + 1","mask bit","low bits","R' + 1","row cap","top >= p","fill of row 1","other table, honest witness","form that kills a stale r'","C slack in row 1 unread","C pads untested","C second coding","C r' early","C zero in r'","C lying witness"};
 int l0=0,l1=neg?16:1;if(getenv("LIES"))sscanf(getenv("LIES"),"%d,%d",&l0,&l1);if(l0<0||l1>16)return fputs("LIES out of range\n",stderr),2;for(LIE=l0;LIE<l1;LIE++){int ps[2]={0},bad=0,it=neg?neg:4;double ts[12]={0};for(int e=0;e<it;e++){sd[1]=1000*LIE+e+5;u32 ck[3][8],cs[8]={7,LIE,e};xof(ck,96,cs,99,0,0);int id[64],ask=e&1;T_k=T_s=T_p=T_f=0;double x[13];
   for(int i=0;i<Qn;i++){id[i]=!i&&ask?1:LIE==11&&i==nd&&!ask?1:64+rnd()%(b-64);for(int j=0;j<i;j++)if(id[j]==id[i])i--,j=99;}x[0]=now();
   gen(V,S,sd,q1,&r);x[1]=now();if(J)first(V,q1,q2,tp,1);if(LIE==2)q2[rnd()%7000]^=1<<rnd()%8;if(LIE==3)q2[b_c(V)-1-rnd()%999]^=2;x[2]=now();
   unip(mu,J+1,ck[0],0,0);if(J)nz(rp,ck[1]);if(LIE==14)rp[1]=0;for(int i=0;i<b;i++){u32 s=0;for(int j=J-1;j>=0;j--)s=(s*PW[i]+mu[j])%PP;dl[i]=(2*PP-r[i]-mm(s,rp[i]))%PP;}for(int i=0;i<nd;i++)dl[id[i]]=(dl[id[i]]+1)%PP;x[3]=now();
   if(J){tw(z,dl,Qn);tw(z+Qn,rp,m);lin(&L,(void*)z,Qn+m,o,1);for(int i=0;i<Qn+m;i++)for(int y=0;y<a;y++)tp[i*a+y]=((i<Qn)*tp[i*a+y]+o[i][y])%PP;for(int j=0;j<32;j++)for(int i=0;i<8;i++)cap[8*j+i]=RT[i*RS+2*nl-64+j];}else first2(V,q1,q2,tp,1,(void*)&dl);x[4]=now();
   if(J){tw(z,rp,m);lin(&L,(void*)z,m,o,1);for(int i=0;i<m;i++)memcpy(wr_+i*a,o[i],2*a);hw(h1,wr_,(long)m*a,ck[1]);}x[5]=now(); // the witness
#define AD(y,v) y=(y+(v))%PP
   if(LIE==1)AD(tp[7],1);if(LIE==4)AD(tp[nq+5],1);if(LIE==5)cap[rnd()%256]^=1;if(LIE==6)tp[3]=PP+tp[3]%4000;if(LIE==7||LIE==10||LIE==11)for(int j=0;j<Qn;j++)AD(tp[j*a+a-1],PW[j]);if(LIE==12)for(int j=0;j<Qn;j++)AD(tp[j*a+a-1],mm(PW[j],32768));
   if(LIE==8||LIE==15){for(int j=0;j<Qn;j++)AD(tp[j*a],mm(PW[j],(r[1]+dl[1])%PP));for(int j=0;j<m;j++)AD(tp[nq+j*a],mm(PW[j],rp[1]));if(LIE==15)hw(h1,tp+nq,(long)m*a,ck[1]);} // liars are handed their form of r
   if(LIE==9||LIE==13){nz(old,ck[LIE==9?2:1]);for(int i=1;i<=J+1;i++){u32 d=old[i];for(int j=1;j<=J+1;j++)if(j!=i)d=mm(d,(PP+PW[i]-PW[j])%PP);AD(tp[0],mm(inv(d),(r[i]+dl[i])%PP));}}if(LIE==14)AD(tp[0],r[1]+dl[1]);x[6]=now();
   dec(V,S,q2,w);int ok=1;for(long y=0;y<nc;y++)ok&=tp[y]<PP,w[y]=((y<nq)*w[y]+tp[y])%PP;x[7]=now();
   if(J){hw(h2,w+nq,(long)m*a,ck[1]);ok&=!memcmp(h1,h2,32);u32 t[8*96];for(int j=0;j<32;j++)for(int i=0;i<8;i++)t[i*96+j]=cap[8*j+i];for(int n=32,o=0;n>1;o+=n,n/=2)up(t+o+n,96,t+o,96,n,1,0x1000);for(int i=0;i<8;i++)ok&=t[i*96+62]==ROOT2[i];}
   for(long y=0;y<nq;y++){u64 s=w[y];for(int j=0;j<J;j++)s+=(u32)mu[j]*w[nq+y+j*a];S_[y]=s%PP;}
   for(int i=0;i<Qn;i++){u32 l[65]={1},d=1;for(int j=0,n=1;j<Qn;j++)if(j!=i){u32 y=PP-PW[id[j]];for(int z=n;z>=0;z--)l[z]=((z?l[z-1]:0)+mm(z<n?l[z]:0,y))%PP;n++;d=mm(d,(PW[id[i]]+y)%PP);}d=inv(d);for(int j=0;j<Qn;j++)l[j]=mm(l[j],d);int zr=0;
    for(int y=0;y<a;y++){u64 s=0;for(int j=0;j<Qn;j++)s+=l[j]*S_[j*a+y];zr|=o[i][y]=s%PP;}if(J){int f=ver(id[i],o[i],cap);ok&=i<nd?f:!zr|LIE==11;}}x[8]=now();
   int wr=0;for(int i=0;i<nd;i++)for(int y=0;y<a-32*PT;y++)wr|=o[i][y]!=mp(M[L.ro[id[i]]+L.co[y/32]+y%32]);ps[ask]+=ok;bad+=ok&wr;if(e)for(int i=0;i<8;i++)ts[i]+=(x[i+1]-x[i])*1e3/(it-1);if(e)ts[9]+=T_s*1e3/(it-1),ts[10]+=(T_p+T_f)*1e3/(it-1);}
  printf("%s: pass asked %d, not %d of %d, false %d",nm[LIE],ps[1],ps[0],it/2,bad);if(!LIE)printf("; client ms gen %.1f dl %.1f dec %.1f test %.1f = %.1f; server ms first %.0f (scan %.0f pack %.0f) shift %.0f = %.0f; witness %.0f; z %.1f max %.3f",ts[0],ts[2],ts[6],ts[7],ts[0]+ts[2]+ts[6]+ts[7],ts[1],ts[9],ts[10],ts[3],ts[1]+ts[3],ts[4],zm(),ZM);puts("");}}
