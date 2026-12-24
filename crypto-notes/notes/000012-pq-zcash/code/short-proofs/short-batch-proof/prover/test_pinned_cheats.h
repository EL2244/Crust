// cheating provers for the pinned commitment; mode 0 is honest
static int mode; static u16 BI[NP];
static void zh(){if(mode==3)for(int a=0;a<PS;a++)for(int h=0;h<2;h++)((u8*)(ZP+2L*a*W_*rho+h))[5]=0; if(mode==4)for(int a=0;a<PS;a++)for(int h=0;h<2;h++)((u8*)(ZP+2L*(a*W_*rho+rho-1)+h))[5]=0;}
static u16 xk(u32 x){u16 r=1; for(int b=0;kk>>b;b++)if(kk>>b&1)r=bm(r,OM[x>>b]); return r;}
static u16 dev(u32 x){return mode==3?bm(0x1234,BI[OM[x]]):mode==4?bm(0x1234,xk(x)):mode==5?(x>=2*k_&&(x&1)?0x77:0):0;}
static void ad(V*p,u16 d){((u8*)p)[5]^=d;((u8*)(p+1))[5]^=d>>8;}
static F DL,*AA;
static void hook(int id,void*a,void*b){ if(id==0)for(int x=0;x<k_;x++)ad((V*)a+2*x,dev(*(u32*)b+x)); if(id==300)ad(a,dev(*(u32*)b));
 if(id>=100&&id<110&&mode==3){static u16 l[8192]; memset(l,0,4*k_); l[0]=1; bifft(l,LE); u16*g=a,c=bm(g[(1<<LE)-1],BI[l[(1<<LE)-1]]); for(int i=0;i<1<<LE;i++)g[i]^=bm(c,l[i]);}
 if(id==100+PS-1&&mode==6)((u16*)a)[0]^=1;
 if(id==200){AA=b; DL=fdot(a,b,kk>>lmu);} if(id==201)DL=fm(fx(DL,*(F*)a),finv(AA[0]));
 if(id==202&&mode==2){F ep[128],col[128],inv[128]; static LM q; int m=kk>>lmu; eql(RS,lmu,ep); for(int i=0;i<128;i++)col[i]=fm(TB_[i&15],i<112?fm(ep[0],XZ[m+i/16]):fm(ep[1],XZ[m])); if(!lm_inv(col,inv))return; lm_make(&q,inv); F s=lm_ap(&q,DL); for(int e=0;e<7;e++)Z_[kk+(e<<lmu)]^=((u16*)&s)[e]; Z_[kk+1]^=((u16*)&s)[7];}}
static int neg(int n){for(int a=1;a<NP;a++){u16 x=a,r=1; for(int j=1;j<16;j++)x=bm(x,x),r=bm(r,x); BI[a]=r;} pp_hook=hook; pp_zh=zh; fresh(1); P(v); printf("t %d honest %d\n",tq,Vf(v)); int c=0;
 if(!pp_tcut){for(int i=0;i<20*n;i++){size_t p=rn()%np; u8 b=1<<rn()%8; pf[p]^=b; c+=Vf(v); pf[p]^=b;} printf("flips %d/%d\n",c,20*n);
  c=0; for(int i=0;i<n;i++){F*q=i%4==0?r1+rn()%LJ:i%4==1?r2+rn()%LJ:i%4==2?U1+rn()%1024:U2+rn()%1024,s=*q; *q=rf(); c+=Vf(v); *q=s;} printf("other weights %d/%d\n",c,n);
  c=0; int ids[]={1,20,22,19+LR,40,39+lmu}; for(int i=0;i<6;i++){pp_cheat=ids[i]; P(v); pp_cheat=0; c+=Vf(v);} printf("one lie %d/6\n",c);}
 const char*nm[]={"","false v, y and z solved by V","false v, z patched on k points","row f+c/X, pin coins forced","row of degree k, pin coins forced","half the columns off-code"};
 for(mode=1;mode<6;mode++){int a=0,b=0; for(int i=0;i<n;i++){r1[0]=rf(); if(mode>2){((u64*)OI)[3]=rn(); v=truth();} else v=rf(); P(v); a+=Vf(v); pp_cheat=90+PS; b+=Vf(v); pp_cheat=0;} printf("%s: %d/%d (z check removed %d) law %.1f\n",nm[mode],a,n,b,mode==2&&tq==1?1.*n*k_/NP:mode==5?n*pow(.5,tq)*(1+2.*k_/(NP>>sa)):0);}
 int a=0,b=0; for(int i=0;i<n;i++){r1[0]=rf(); v=truth(); P(v); a+=Vf(v); pp_cheat=90+PS-1; b+=Vf(v); pp_cheat=0;} printf("true v, a wrong pin: %d/%d (check of the pin removed %d)\n",a,n,b); return 0;}
