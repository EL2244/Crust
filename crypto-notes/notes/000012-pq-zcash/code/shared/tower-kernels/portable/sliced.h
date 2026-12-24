// sliced.h: round 1 bit-sliced. A word is a lane (64 bits), a vector holds NW places of one parity, GF(256) = GF(16)[y]/(y^2+y+x^3) on 8 planes
#ifdef A2
typedef Y T; constexpr int NW=4; AI T trol(T a,int r){return yrol(a,r&63);} AI T tset(u64 x){return _mm256_set1_epi64x(x);} AI T tsg(T a){return _mm256_cmpgt_epi64(_mm256_setzero_si256(),a);}
#define X3(a,b,c) ((a)^(b)^(c))
#define AX(c,a,b) ((c)^((a)&(b)))
AI void t44q(const Y*a,long s,Y*o,long t){Y p=_mm256_unpacklo_epi64(a[0],a[s]),q=_mm256_unpackhi_epi64(a[0],a[s]),u=_mm256_unpacklo_epi64(a[2*s],a[3*s]),v=_mm256_unpackhi_epi64(a[2*s],a[3*s]); o[0]=P2(p,u,0x20);o[t]=P2(q,v,0x20);o[2*t]=P2(p,u,0x31);o[3*t]=P2(q,v,0x31);}
AI void v2t(const V*a,T*o){t44q(&a->a,2,o,1);t44q(&a->b,2,o+4,1);} AI void t2v(const T*a,V*o){t44q(a,1,&o->a,2);t44q(a+4,1,&o->b,2);} AI T tlu(const void*p){return _mm256_loadu_si256((const Y*)p);}
#else
typedef V T; constexpr int NW=8; AI T trol(T a,int r){return r&63?_mm512_rol_epi64(a,r&63):a;} AI T tset(u64 x){return S1(x);} AI T tsg(T a){return _mm512_srai_epi64(a,63);}
#define X3(a,b,c) vx3(a,b,c)
#define AX(c,a,b) _mm512_ternarylogic_epi64(c,a,b,0x78)
AI void v2t(const V*a,T*o){tq8(a,o);} AI void t2v(const T*a,V*o){tq8(a,o);} AI T tlu(const void*p){return VL(p);}
#endif
typedef T E8[8]; constexpr int PB_=512/NW/2; // points a pass
@GEN@
#define BAR asm volatile("":::"memory");
// o = u + (a + n) b
template<int n,int z> AI void bmul(const T*RS a,const T*RS b,const T*RS u,T*RS o){T x[4],p[10],h[7]; UN for(int i=0;i<4;i++)x[i]=a[i]; if(n)x[0]=~x[0];
 UN for(int j=0;j<4;j++){T y=b[j]; UN for(int i=0;i<4;i++)p[i+j]=!j||i==3?x[i]&y:AX(p[i+j],x[i],y);}
 {T r[4]={p[0]^p[4],X3(p[1],p[4],p[5]),X3(p[2],p[5],p[6]),p[3]^p[6]}; UN for(int i=0;i<4;i++)p[i]=h[i]=r[i];}
 UN for(int i=0;i<4;i++)x[i]^=a[4+i]; UN for(int j=0;j<4;j++){T y=b[j]^b[4+j]; UN for(int i=0;i<4;i++)h[i+j]=j&&i==3?x[i]&y:AX(h[i+j],x[i],y);}
 if(z)o[4]=X3(h[0],h[4],u[4]),o[5]=X3(h[1],h[4],h[5])^u[5],o[6]=X3(h[2],h[5],h[6])^u[6],o[7]=X3(h[3],h[6],u[7]); else o[4]=h[0]^h[4],o[5]=X3(h[1],h[4],h[5]),o[6]=X3(h[2],h[5],h[6]),o[7]=h[3]^h[6];
 UN for(int i=0;i<4;i++)x[i]=a[4+i]; UN for(int j=0;j<4;j++){T y=b[4+j]; UN for(int i=0;i<4;i++)p[3+i+j]=(i|j)&&(!j||i==3)?x[i]&y:AX(p[3+i+j],x[i],y);}
 T s=p[4]^p[7],t=p[5]^p[9],e=p[6]^p[9]; // x^4..x^9 = 3, 6, 12, 11, 5, 10
 if(z)o[0]=X3(p[0],s,p[8])^u[0],o[1]=X3(p[1],s,t)^u[1],o[2]=X3(X3(p[2],p[5],p[6]),p[8],u[2]),o[3]=X3(p[3],e,p[7])^u[3]; else o[0]=X3(p[0],s,p[8]),o[1]=X3(p[1],s,t),o[2]=X3(p[2],p[5],p[6])^p[8],o[3]=X3(p[3],e,p[7]);}
static const u8 NX1[25]={1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20};
NI void bchi(const E8*RS u,const E8*RS b,E8*RS o,int n){for(int l=0;l<n;l++)bmul<1,1>(u[NX1[l]],b[NX1[NX1[l]]],u[l],o[l]);}
NI void bpr(const T*RS a,const T*RS b,T*RS o){bmul<0,0>(a,b,0,o);}
NI void blin(const E8*RS A,T rc,E8*RS B){for(int p=0;p<8;p++){T C[5],D[5],a=A[0][p]^rc; rc^=rc; UN for(int x=0;x<5;x++)C[x]=X3(X3(x?A[x][p]:a,A[x+5][p],A[x+10][p]),A[x+15][p],A[x+20][p]); UN for(int x=0;x<5;x++)D[x]=C[(x+4)%5]^trol(C[(x+1)%5],1);
#ifdef A2
  BAR
#endif
  UN for(int l=0;l<25;l++)B[PIx(l%5,l/5)][p]=trol((l?A[l][p]:a)^D[l%5],RHO[l]);}}
NI void blinv(const E8*RS B,E8*RS A){for(int p=0;p<8;p++){T P[5],C[5]; UN for(int l=0;l<25;l++){T t=trol(B[PIx(l%5,l/5)][p],64-RHO[l]); A[l][p]=t; P[l%5]=l<5?t:P[l%5]^t;} UN for(int x=0;x<5;x++)C[x]=X3(P[x],P[(x+2)%5],P[(x+3)%5]);
  UN for(int i=0;i<6;i++){T D[5]; UN for(int x=0;x<5;x++)D[x]=X3(C[x],C[(x+80-(1<<i))%5],trol(C[(x+(1<<i))%5],1<<i)); UN for(int x=0;x<5;x++)C[x]=D[x];} UN for(int x=0;x<5;x++)C[x]^=P[x]; BAR UN for(int l=0;l<25;l++)A[l][p]^=C[l%5];}}
NI void bpk(const E8*A,int n,int sh,T*o){T r[8]; UN for(int i=0;i<8;i++)r[i]=A[n-1][i]; for(n-=2;n>=0;n--){mulg(r); UN for(int i=0;i<8;i++)r[i]^=A[n][i];} for(;sh;sh--)mulg(r); UN for(int i=0;i<8;i++)o[i]=r[i];}
AI void bp4(const E8*A,E8*y){for(int g=0;g<3;g++)bpk(A+8*g,8,0,y[g]); memcpy(y[3],A[24],sizeof(E8));}
struct Sb{E8 a[25],b[25],y[NSY],z_; T x[PB_][NL*8+64/sizeof(T)],w[2][4][NL][64],tab[16][16]; E8 k[8][2][PB_][16]; u64 n[8][256][16][8],c[8][PB_][16][8][2*NW];}; static TL_ Sb*SB; static u16 NIB[4][8][4][16];
static void bsym(const E8*x,const u64*rc,int m,E8*y){E8*A=SB->a,*B=SB->b; if(m&15){bchi(x,x,B,25); bchi(x,B,A,25); if(m&mX)bp4(A,y+yX); if(m&mIN){blinv(A,B); bp4(B,y+yIa); if(m&12){for(int i=0;i<8;i++)A[0][i]=tsg(x[25][i]),A[1][i]=y[yIa][i]^y[yIb][i]; bpr(A[0],A[1],y[yMX]);}
   if(m&mS2){bpk(B+4,8,0,A[1]); for(int i=0;i<8;i++)A[2][i]=tsg(x[25][i]+x[25][i]),A[1][i]^=y[yIa][i]; bpr(A[2],A[1],y[yM2]); bpr(A[2],A[0],y[yQ]);}}}
 if(m&112){blin(x,tset(rc[0]),B); bchi(B,B,A,25); blin(A,tset(rc[1]),B); bchi(B,B,A,m&(mLF|mO)?25:8); A[0][0]^=tset(rc[2]); if(m&(mO|mO8)){static const int o[8]={0,2,4,8,16,17,24,25}; for(int g=0;g<(m&mO?7:3);g++)bpk(A+o[g],o[g+1]-o[g],o[g]&7,y[yOa+g]);} if(m&mLF){blin(A,tset(0),B); bp4(B,y);}}
 if(m&mAN){for(int u=0;u<8;u++)bpr(x[u],x[8+u],A[u]); bpk(A,8,0,y[yAN]);}}
// values on a coset are an XOR-convolution of the 64 words with L_0: subset sums on four index bits, tables on two
NI void bld(const V*g,int nl,T(*w)[64]){for(int l=0;l<nl;l++){T*o=w[l]; for(int j=0;j<8;j++){V a[NW]; UN for(int k=0;k<NW;k++)a[k]=p2l(g[2*k*NL*8+8*l+j]); v2t(a,o+8*j);} for(int d=0;d<4;d++){T r[16]; UN for(int i=0;i<16;i++)r[i]=o[4*i+d]; UN for(int k=1;k<16;k*=2)UN for(int i=0;i<16;i++)if(!(i&k))r[i]^=r[i+k]; UN for(int i=0;i<16;i++)o[4*i+d]=r[i];}}}
NI void bext(const T*RS w,int cs,int d0,T*RS o){auto t=SB->tab; for(int s=0;s<16;s++){T a=w[4*s],b=w[4*s+1],c=a^b,e[4]={a^a,w[4*s+2],w[4*s+3],w[4*s+2]^w[4*s+3]}; UN for(int i=0;i<4;i++)t[s][4*i]=e[i],t[s][4*i+1]=e[i]^a,t[s][4*i+2]=e[i]^b,t[s][4*i+3]=e[i]^c;}
 for(int p=0;p<8;p++)for(int d=0;d<PB_/16;d++){const u16*nb=NIB[cs][p][d0+d]; T r[16]; UN for(int u=0;u<16;u++){const T*q=(const T*)((u8*)t+nb[u]); asm("":"+r"(q)); UN for(int s=0;s<16;s++)if(!(s&u))r[s|u]=u?r[s|u]^q[16*s]:q[16*s];}
   UN for(int k=1;k<16;k*=2)UN for(int i=0;i<16;i++)if(!(i&k))r[i]^=r[i+k]; UN for(int i=0;i<16;i++)o[(16*d+i)*(NL*8+64/sizeof(T))+p]=r[i];}}
static void b_init(){for(int cs=0;cs<4;cs++){K t[64]; memcpy(t,L0C[0],1024); kn(t,6,64*cs,0); u8 k[64]; for(int i=0;i<64;i++)k[i]=PHI[_mm_cvtsi128_si32(t[i])&255]; for(int b=4;b<64;b*=2)for(int i=0;i<64;i++)if(!(i&b))k[i]^=k[i+b]; for(int p=0;p<8;p++)for(int d=0;d<4;d++)for(int u=0;u<16;u++){int n=0; for(int a=0;a<4;a++)n|=(k[4*u+(a^d)]>>p&1)<<a; NIB[cs][p][d][u]=n*sizeof(T);}}}
struct Rb{T m; int j,nx,pl,sh,y;};
static void round1(const C2*c){memset(T1,0,sizeof T1); PF for(int tk=0;tk<BETA;tk++){if(!SB)SB=(Sb*)big(sizeof(Sb)); Sb*S=SB; int h=(tk+12)%BETA; BC&b=BK[h]; int c0=FAST&&b.n==1; static TL_ V(*LZ)[256][54]; if(!LZ)LZ=(V(*)[256][54])big(8*sizeof*LZ); for(int j=0;j<b.n;j++)memset(LZ[j][64*c0],0,3456*(256-64*c0)); u32 pn[8]={};
  for(int i0=0;i0<32;i0+=2*NW){Rb r[2][4][64]; int m[2][4]={},n[2][4]={}; u32 us[8][3]={}; SE se[8][2*NW]; for(int j=0;j<b.n;j++)for(int i=i0;i<i0+2*NW;i++){int k=b.cl[j]; sex(sm(c->et[h],c->de[k][i]),se[j]+i-i0); for(int s=0;s<4;s++){m[i&1][s]|=MK1[k][i][s]; for(auto&t:TS[k][i][s]){int nx=(i&1)+t.to-i,e=0,&N=n[i&1][s]; if(t.to!=i&&t.to!=i+1||N>63){puts("far term");exit(1);} Rb*q=r[i&1][s]; while(e<N&&!(q[e].j==j&&q[e].nx==nx&&q[e].pl==t.pl&&q[e].sh==t.sh&&q[e].y==t.y))e++; if(e==N)q[N++]=Rb{tset(0),j,nx,t.pl,t.sh,t.y}; ((u64*)&q[e].m)[(i-i0)/2]^=~0ULL; us[j][nx]|=1<<t.pl;}}}
   for(int e=0;e<8;e++){int w=m[e>>2][e&3]; if(w)bld(PG(GR(h,i0+(e>>2),e&3)),w==mAN?16:w&12?26:25,S->w[e>>2][e&3]);}
   for(int p0=64*c0;p0<256;p0+=PB_){int cs=p0>>6,d0=(p0&63)/16; for(int e=0;e<8;e++){int o=e>>2,s=e&3,w=m[o][s]; if(!w)continue; for(int l=w==mAN?15:w&12?25:24;l>=0;l--)bext(S->w[o][s][l],cs,d0,S->x[0]+8*l);
     for(int p=0;p<PB_;p++){bsym((E8*)S->x[p],RC+rcix(h,o,s,0),w,S->y); for(int t=0;t<n[o][s];t++){Rb&q=r[o][s][t]; T v[8]; UN for(int i=0;i<8;i++)v[i]=S->y[q.y][i]; for(int k=q.sh;k;k--)mulg(v); if(q.nx<2){T*d=S->k[q.j][q.nx][p][q.pl]; UN for(int i=0;i<8;i++)d[i]=AX(d[i],v[i],q.m);} else UN for(int i=0;i<8;i++){T*d=(T*)(S->c[q.j][p][q.pl][i]+NW); *d=AX(*d,v[i],q.m);}}}}
    for(int j=0;j<b.n;j++)for(int p=0;p<PB_;p++){int x=64*cs+4*(p&15)+d0+(p>>4); for(int o=0;o<2;o++){u32 cy=o?0:us[j][2]|pn[j],u=us[j][o]|cy; if(!u)continue; V k[NW][16]; for(int pl=0;pl<16;pl++){if(!(u>>pl&1)){UN for(int i=0;i<NW;i++)k[i][pl]=ZV; continue;} T v[8],*d=S->k[j][o][p][pl]; UN for(int i=0;i<8;i++)v[i]=d[i],d[i]=tset(0);
        if(cy>>pl&1)for(int i=0;i<8;i++){u64*q=S->c[j][p][pl][i],&g=S->n[j][x][pl][i]; q[NW-1]=pn[j]>>pl&1?g:0; g=q[2*NW-1]; v[i]^=tlu(q+NW-1); *(T*)(q+NW)=tset(0);} tostd(v); V a[NW]; t2v(v,a); UN for(int i=0;i<NW;i++)k[i][pl]=l2p(a[i]);}
       for(int i=0;i<NW;i++)if(USED[b.cl[j]]>>(i0+2*i+o)&1)lac(k[i],se[j]+2*i+o,LZ[j][x]);}}} for(int j=0;j<b.n;j++)pn[j]=us[j][2];}
  for(int f=0;f<b.n;f++){K o[256]; for(int p=64*c0;p<256;p++){KV t; Ln a; lfin(LZ[f][p],t.p); kv2p(&t,a); o[p]=p2t(gdt(a));} _Pragma("omp critical") for(int p=64*c0;p<256;p++)T1[b.pf[f]][p]^=o[p];}}}
