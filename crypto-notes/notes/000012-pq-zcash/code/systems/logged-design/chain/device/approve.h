// approve.h: one text of Approve, compiled twice. E collects refusals (bit = rule)
#define E A_(E_)
#define rp A_(rp_)
#define re_ A_(re_)
#define wp A_(wp_)
#define sc A_(sc_)
static u32 E;static P_ rp,re_;static u8*wp,*sc;
#define NO(b,x) (E|=!!(x)<<(b))
#define D(t,f) static NI t A_(f)
#define U4(p) ({u32 u4_;__builtin_memcpy(&u4_,p,4);u4_;}) // p need not be aligned
#define U8(p) (U4(p)|(u64)U4((P_)(p)+4)<<32)
D(int,ne)(const void*a,const void*b,int n){F(i,n)if(((P_)a)[i]!=((P_)b)[i])return((P_)a)[i]-((P_)b)[i];return 0;} D(void,xb)(u8*a,P_ b,int n){F(i,n)a[i]^=b[i];}
D(P_,tk)(u32 n){P_ p=rp;if(n>re_-p)return E|=1,W->q;rp+=n;return p;} D(u32,pL)(int t,u32 m){P_ p=A_(tk)(5);u32 n=U4(p+1);return *p!=t||n>m?E|=1,0:n;} D(P_,pB)(u32 n){NO(0,A_(pL)('B',n)!=n);return A_(tk)(n);}
D(s64,pI)(s64 a,s64 b){P_ p=A_(tk)(17);s64 x=U8(p+1);return *p!='I'||U8(p+9)!=x>>63||x<a||x>=b?E|=1,a:x;} D(int,pN)(void){return rp<re_&&*rp=='N'&&rp++;} D(void,pX)(int n){NO(0,A_(pL)('L',n)!=n);}
D(void,ky)(const char*s){int n=0;while(s[n])n++;A_(pX)(2);NO(0,A_(pL)('S',n)!=n||A_(ne)(A_(tk)(n),s,n));}
D(void,eR)(const void*p,int n){cb(wp,p,n);wp+=n;} D(void,eB)(const void*p,u32 n){*wp++='B';A_(eR)(&n,4);A_(eR)(p,n);} D(void,eI)(u32 x){u32 t[4]={x};*wp++='I';A_(eR)(t,16);} D(void,go)(void*o,int n,const char*r){gs(o,n,r,W->b,wp-W->b);zap(W->b,wp-W->b+7&~7);wp=W->b;} D(void,ho)(void*o,u64 w,int k){hl(o,w|wp-W->b,W->b,wp-W->b,k);wp=W->b;}
#define ne A_(ne)
#define xb A_(xb)
#define tk A_(tk)
#define pL A_(pL)
#define pB A_(pB)
#define pI A_(pI)
#define pN A_(pN)
#define pX A_(pX)
#define ky A_(ky)
#define eR A_(eR)
#define eB A_(eB)
#define eI A_(eI)
#define go_ A_(go)
#define ho A_(ho)
D(void,gd)(void*o,int n,const char*r,int k){eB(RQ_,32);eB(PID,31);eR(W->kn+5,k-5);go_(o,n,r);} D(void,gv)(void*o,int n,const char*r,P_ x,int k){if(x){u32 l=40+k;eR("B",1);eR(&l,4);eR(W->vr,32);eR(PAR,8);eR(x,k);}else eB(W->vr,32),eB(PAR,8);go_(o,n,r);}
D(void,ae)(u32*o,const void*k,int n){u32 w[60],rc=1,y[4];cb(w,k,32);for(int i=8;i<60;i++){u32 t=w[i-1];if(i%4==0)t=sb4(i%8?t:R32(t,8))^0x63636363;if(i%8==0)t^=rc,rc*=2;w[i]=t^w[i-8];}
 F(q,n){F(i,4)o[i]=w[i]^q>>i&1;for(int r=1;r<15;r++){F(i,4)y[i]=sb4(o[i]);F(i,4){u32 a=y[i]&255|y[i+1&3]&0xff00|y[i+2&3]&0xff0000|y[i+3&3]&0xff000000,b=R32(a,8);o[i]=w[4*r+i]^0x63636363^(r<14?xt4(a^b)^b^R32(a,16)^R32(a,24):a);}}o+=4;}zap(w,240);}
D(void,kl)(u8*o,Ap*a,int k){u8(*t)[64]=W->t,*x=W->pt;u32 y[14]A8;eR(W->kn,k);go_(a->nm,32,"kn");y[1]=0; // leaf of the key: Y and the upgrade word uw, which is 0
 zap(t+1,64);
 gen((u32*)x,2,RQ_,a->nm);A_(ae)(y+2,x,3);y[13]&=0xffffff;cpw(a->y,y+2,8);*y=1;hl(t,TG_(1)|56,y,56,64);hl(o,TG_(2),t,128,64);zap(x,128);zap(y,56);}
D(void,ow)(u8*o,P_ kd,int kind,P_ x,P_ rc){u8(*t)[64]=W->t;A_(gv)(t+2,64,kind>'h'?"ad":kind>'c'?"mh":"cg",x,kind=='h'?12:kind=='c'?RBW:LBW);h2(t,TG_(3),t+2,32,kd,64,64);h2(t+1,TG_(4),t[2]+32,32,PID,31,64);hl(t,TG_(5),t,128,64);h2(o,TG_(6),rc,32,t,64,64);}
D(void,cm)(u8*o,P_ ow,P_ al,u32 j,u64 v){u8*t=W->t[3];cb(t,al,32);t[32]=j;cb(t+33,PID,31);h2(o,TG_(7)|v,ow,64,t,64,62);}
// ML-KEM-1024 Encaps_internal (coins are known to the host)
D(void,ntt)(u16*f,int inv){for(int l=inv?2:128,k=inv?127:1;l>1&&l<256;l=inv?2*l:l/2)for(int s=0;s<256;s+=2*l){u32 z=ZT[inv?k--:k++];for(u16*p=f+s;p<f+s+l;p++){u32 a=*p,b=p[l];if(inv)*p=(a+b)%QK,p[l]=z*(b+QK-a)%QK;else b=b*z%QK,*p=(a+b)%QK,p[l]=(a+QK-b)%QK;}}}
D(void,cbd)(u16*f,u32 m,int n,u8*co){u32*s=(u32*)W->b+128;co[32]=n;sh3(s,co,33,136,31);ul(s,s,16);F(i,256){u32 b=s[i/8]>>i%8*4;f[i]=(f[i]*m+QK+(b&1)+(b>>1&1)-(b>>2&1)-(b>>3&1))%QK;}}
D(void,bm)(u16*c,const u16*r,u32 a,u32 b,int i){u32 g=ZT[64+i/4];c[i]=(c[i]+a*r[i]+b*r[i+1]%QK*(i&2?QK-g:g))%QK;c[i+1]=(c[i+1]+a*r[i+1]+b*r[i])%QK;}
D(void,pk)(u8*o,u16*f,int d,int n,u8*co){A_(ntt)(f,1);A_(cbd)(f,3303,n,co);u32 a=0,k=0;F(i,256)for(a|=((((f[i]+(d<6&co[i/8-96]>>i%8)*1665)%QK<<d)+QK/2)/QK&(1<<d)-1)<<k,k+=d;k>7;k-=8,a>>=8)*o++=a;zap(f,512);}
D(void,enc)(u8*ct,u8*m,P_ ek){u32*b=(u32*)W->b,*s=b+64;u16*c=W->r[4];u8*co=m+96;sh3(s,ek,1568,136,6);ul((u32*)m+8,s,4);sh3(s,m,64,72,6);ul((u32*)m+16,s,8);F(i,4)A_(cbd)(W->r[i],0,i,co),A_(ntt)(W->r[i],0); // m: coin, H(ek), K, r
 zap(c,512);F(j,512){u32 v=U4(ek+3*j),a=v&4095;v=v>>12&4095;NO(1,a>=QK|v>=QK);A_(bm)(c,W->r[j/128],a,v,j%128*2);}A_(pk)(ct+1408,c,5,8,co);
 F(i,4){F(j,4){cb(b,ek+1536,32);b[8]=i|j<<8;sh3(s,(P_)b,34,168,31);for(u32 n=0,a,k=0;n<256;k++){if(k>111)kf24(s,s,25),k=0;if(!k)ul(b,s,21);u32 v=U4((P_)b+k*3/2)>>k%2*4&4095;if(v<QK){if(n&1)A_(bm)(c,W->r[j],a,v,n-1);a=v;n++;}}}A_(pk)(ct+352*i,c,11,4+i,co);}}
D(void,tx)(const char*s){while(*s)*sc++=*s++;} D(void,hx)(P_ p,int n){*sc++=32;F(i,2*n)*sc++="0123456789abcdef"[p[i/2]>>(~i&1)*4&15];} D(void,nu)(s64 x){u8 d[20]={0};*sc++=32;if(x<0)*sc++='-',x=-x;F(b,64){u32 k=x>>63-b&1;F(i,20)k+=2*d[i],d[i]=k%10,k/=10;}int i=19;while(i&&!d[i])i--;for(;i>=0;i--)*sc++=48+d[i];}
#define tx A_(tx)
#define hx A_(hx)
#define nu A_(nu)
D(void,pP)(void){ky("par");NO(3,ne(pB(8),PAR,8));}
D(u32,front)(void){Ap*a=AP+LB_;u32 ln=((vu*)RQ_)[10];zap(WORK,sizeof WORK);E=ln>RM-5;ln*=!E;wp=W->q;eB(RQ_+16,ln);rp=W->q+5;re_=wp;gs(a->rq,32,"rq",W->q,ln+5);wp=W->b;sc=SCREEN+SCR*LB_; // one read of the port; all below reads the copy
 In_*I=W->I;Ou*O=W->O;s64 tv=0,sm=0;P_ th[NM/2],R_=0,Re,n0,n1,en,kd=0;int st[NM/2],nl=1,ft=1,pl=0,ac=0;u8(*t)[64]=W->t;
 NO(0,*tk(1)!='D');u32 bk=0,nk=pL('L',24);NO(0,nk<23);ky("R");int R=pI(1,17);ky("bid");cb(a->bid,pB(32),32);NO(2,ne(a->bid,bid,32));if(nk>23){ky("bk");int m=pL('L',NM);NO(0,!m);F(i,m){u32 b=1<<pI(1,NM);NO(0,b<=bk);bk|=b;}}ky("br");NO(3,ne(pB(32),BR,32));ky("cap");s64 cap=pI(0,LIM);ky("exp");s64 ex=pI(0,1ll<<32);
 ky("file");if(*rp=='I')ac=pI(0,5);else{pX(2);R_=rp;pX(3);n0=rp;tk(pL(*rp=='S'?'S':'B',32));n1=rp;ft=pI(2,17);nl=pL('L',16);NO(4,ft>nl);en=rp;F(i,nl){pX(2);cb(W->lv[i],pB(64),64);pB(32);h2(t,TS_(3)|i,0,0,0,0,64);NO(4,!ne(t,W->lv[i],64)||i&&ne(W->lv[i-1],W->lv[i],64)>=0);}Re=rp;pl=pI(0,nl);}
 ky("g");int g=a->g=pI(0,NM/2);ky("in");int n=pL('L',NM),C_=n+1>>1;F(i,n)if(!pN()){pX(6);NO(0,pL('S',1)!=1);int k=I[i].k=*tk(1);NO(0,k!='u'&&k!='c'&&k!='h');I[i].x=pB(k=='h'?12:k=='c'?RBW:LBW);I[i].rc=pB(32);I[i].v=pI(0,LIM);I[i].al=pB(32);I[i].j=pI(0,256);a->re=1;}
 ky("k");cb(a->k,pB(32),32);ky("kd");if(!pN())kd=pB(64);ky("lm");s64 lm=pI(0,1ll<<56);ky("n");NO(0,pI(2,NM+1)!=n||g>=C_);ky("out");pX(n-1);
 for(int x=1;x<n;x++){pX(3);if(pN())O[x].pk=pB(64),O[x].t=pB(LP);else{O[x].d=rp;NO(0,*tk(1)!='D');pX(5);ky("ek");O[x].ek=pB(1568);ky("lb");O[x].lb=pB(LBW);A_(pP)();ky("pk");O[x].pk=pB(64);ky("sa");O[x].sa=pB(32);O[x].v=pI(0,LIM);O[x].t=pB(24);}}
 A_(pP)();F(x,NM)NO(12,bk>>x&!O[x].d);ky("pid");NO(3,ne(pB(31),PID,31));ky("r");P_ r=pB(RBW);ky("seat");pX(C_);F(i,C_)st[i]=pN()?-1:pI(0,16);ky("t");int T_=pI(1,17);ky("th");pX(C_);F(i,C_)th[i]=pB(32);ky("tin");pX(0); /* this image takes no clear input */
 ky("tp");int lt=pL('B',3+52*6);P_ tp=tk(lt);ky("vbal");s64 vb=pI(1-LIM,LIM);ky("w");s64 w=O->v=pI(0,LIM);NO(0,rp!=re_);int no=lt>2?tp[2]:0;NO(0,lt&&(lt!=3+52*no||!no||*tp|tp[1]));if(E)return E;
 // file
 int k;wp=W->kn;eR(R_?"L\2\0\0\0S\1\0\0\0m":"L\2\0\0\0S\1\0\0\0s",11);if(R_)wp=W->b,eB(PID,31),eR(n0,n1-n0),go_(t,32,"lb"),wp=W->kn+11,eB(t,32);else eI(ac);k=wp-W->kn;wp=W->b;MK(70);A_(kl)(W->ak,a,k);
 if(R_)A_(gd)(t,32,"dpt",k),NO(4,ne(W->ak,W->lv[pl],64)||ne(t,en+111*pl+79,32)),eB(PID,31),eR(R_,Re-R_),go_(W->vr,32,"vr");else A_(gd)(W->vr,32,"dvr",k),cb(W->lv,W->ak,64);
 if(R_){for(int i=nl;i<16;i++)h2(W->lv[i],TS_(3)|i,0,0,0,0,64);F(j,4)F(i,8>>j)hl(W->lv[i],TS_(2)|j+1,W->lv[2*i],128,64);}else F(j,4)h2(W->lv,TS_(2)|j+1,W->lv,64,PD+64*j,64,64);
 eB(W->vr,32);go_(W->lv[1],64,"hv");hl(W->ak,TS_(1)|(1<<ft)-1,W->lv,128,64);A_(gv)(W->ok,32,"ok",0,0);eB(W->vr,32);go_(W->og,32,"og");NO(5,kd||!a->re);kd=W->ak;
 // inputs, records, change
 F(i,n)if(I[i].k){A_(ow)(W->ow,kd,I[i].k,I[i].x,I[i].rc);A_(cm)(W->ci[i],W->ow,I[i].al,I[i].j,I[i].v);W->ci[i][63]=16;F(j,i)NO(6,!ne(W->ci[i],W->ci[j],64));}
 MK(71);int ls=58*n-58;u8*sl=W->sl+32,*mm=W->mm,*pa=mm+108,*pc=pa+32*C_-62,*pm=pc+62*n;A_(gv)(sl,ls,"sl",r,RBW);
 for(int x=1;x<n;x++)if(O[x].d){u8*p=sl+58*x-58;u64 v=bk>>x&1?2*LIM:O[x].v+LIM;eR(O[x].sa,32);eR(PAR,8);eR(O[x].pk,64);eR(O[x].ek,1568);eR(O[x].lb,LBW);ho(t,TG_(17),32);xb(p,(P_)&v,7);if(~bk>>x&1)xb(p+7,*t,32),xb(p+39,O[x].t,19);tx("pay");if(bk>>x&1)tx(" blank");hx(*t,32);nu(O[x].v);*sc++=32;int e=24;while(e&&!O[x].t[e-1])e--;F(i,e)NO(7,O[x].t[i]-32u>94),*sc++=O[x].t[i];tx("\n");}
 eR(r,RBW);eR(&w,7);eR(sl,ls);ho(t,TG_(17)|3ull<<32,64);h2(W->K,TG_(18),W->ok,32,t,64,32);A_(ow)(W->ow,W->ak,'c',r,W->K);
 // groups
 u32 acc=0,rm=(1<<T_)-1,on=0;F(i,C_){u64 f[6]={O[2*i].v,i?0:cap,lm};sm+=I[2*i].v+I[2*i+1].v-O[2*i].v-O[2*i+1].v-(i?0:vb);if(st[i]>=0)NO(8,acc>>st[i]&1||st[i]>=nl||i>=R),acc|=1<<st[i],rm>>=1,on++;
  h2(t,TG_(15),W->ow,64*!i,f,24,64);zap(t+1,64);hl(t,TG_(15)|1,t,128,64);F(j,3)h2(t,TG_(14)|j+1,t,64,j>1?kd:W->ci[2*i+j],64,64);cb(f,th[i],32);f[4]=sm;f[5]=acc|rm<<16;h2(t,TG_(13)|n|i<<12,f,48,t,64,64);u8*p=pa+32*i;hl(p,TG_(12),t,64,32);*p=*p&254|~*p>>1&1;}
 NO(8,T_!=ft||on!=ft||st[a->re?g:0]!=pl);hl(t,TS_(4)|C_,pa,32*C_,64);F(i,C_)hl(W->al[i],TS_(4)|1ull<<39|i,t,64,32);
 cb(t,W->al,32);cb(*t+32,r+RBW-16,16);u8*y=sl+ls;h2(y,TG_(19),W->ok,32,t,48,16);xb(y,(P_)&w,7);cb(y+16,r+RBW-16,16);cb(sl+16-RBW,r,RBW-16);hl(pm,TS_(0)|RBW+16+ls,sl+16-RBW,RBW+16+ls,32);
 for(int x=1;x<n;x++){P_ al=W->al[x/2],p=O[x].t,ow=O[x].pk;if(O[x].d){u8*q=W->pt,*K=W->K;eB(W->og,32);eB(PAR,8);eR(O[x].d,O[x].sa+32-O[x].d);eB(r,RBW);eI(x);go_(t,32,"ec");A_(enc)(q+31,*t,O[x].ek);hl(t,TG_(17)|1ull<<32|1568,O[x].ek,1568,32); // t: he, -, k. Addresses share KEM keys; the digest binds the key to one address string
   eR(O[x].sa,32);eR(q+31,1568);eR(t,32);eR(ow,64);eR(O[x].lb,LBW);ho(t+2,TG_(17)|2ull<<32,64);eB(t+1,32);eB(PAR,8);eB(t+2,64);go_(K,32,"k1");cb(K+32,al,32);
   hl(q,TG_(19)|x,K,64,31);xb(q,(P_)&O[x].v,7);xb(q+7,p,24);eB(t+1,32);eB(PAR,8);eB(t,32);eB(al,32);eI(x);go_(q+1599,LBW+3,"hd");xb(q+1599,O[x].lb,LBW);p=q;}
  hl(pm+32*x,TS_(0)|LP,p,LP,32);if(O[x].d)h2(t,TG_(18)|x,W->K,64,pm+32*x,32,32),h2(W->ow,TG_(6),t,32,ow,64,64),ow=W->ow;A_(cm)(pc+62*x,ow,al,x%2,O[x].v);}
 eR(&ex,8);eR(tp,lt);hl(mm+76,TS_(0)|1ull<<38|lt,W->b,8+lt,32);wp=mm;u32 f=n|R<<16;eR(PID,32);eR(BR,32);eR(&f,4);eR(&vb,8);k=pm+32*n-mm;hl(a->m,TG_(16)|k,mm,k,32);
 // ranges, floor, balance, screen
 int lr=C_<2?C_:2;NO(9,R<lr||R>C_);NO(10,9+2*(n>4||R!=lr)+1+(n>2)+2*n-2+32*C_+126*n+16+RBW+(58+LP)*(n-1)+420+180*R+7*!!vb+4*!!ex+(lt?lt+1+(lt>127):0)>cap||cap>w);
 tx("vbal");nu(vb);F(i,no){P_ p=tp+3+52*i;u64 v=U8(p);NO(11,v-1>=LIM-1);tv-=v;tx("\nout");hx(p+8,44);nu(v);}NO(11,sm||tv+vb);tx("\nbranch");hx(BR,32);
 tx("\ncap");nu(cap);tx("\nlast");nu(1+(ex&&ex<lm+LA?ex:lm+LA-1));tx("\ntext " TX);if(R_)tx("\nmember"),hx(W->kn+16,32);else tx("\nsolo"),nu(ac);tx("\nseat");nu(ft);nu(nl);nu(pl);tx("\nm");hx((P_)a->m,32);a->sl=sc-SCREEN-SCR*LB_;a->ok=*KAT_^E;return E;}
#undef ne
#undef xb
#undef tk
#undef pL
#undef pB
#undef pI
#undef pN
#undef pX
#undef ky
#undef eR
#undef eB
#undef eI
#undef ho
#undef tx
#undef hx
#undef nu
