// kernels: trace, head
#define PQ(m,i,a) _mm512_maskz_permutexvar_epi64(m,i,a)
#define Q8 _mm512_setr_epi64
#define P2Q _mm512_permutex2var_epi64
#define RL _mm512_rol_epi64
#define U7 _Pragma("unroll")for(int x=0;x<7;x++)
static struct{Z FX[3][10][60];K8 TT[2][9][25];Z PF[25][25],NX[9][25];}AR_;
#define FX AR_.FX
#define TT AR_.TT
#define PF AR_.PF
#define NX AR_.NX
static Z PP[2][105],PD_[25][5],LA[10][15],KB[18][3];alignas(64) static u64 DM[40];
IN void lin5(const Z*s,Z*a){Z C[5],D[5];U5 C[x]=X3(X3(s[x],s[x+5],s[x+10]),s[x+15],s[x+20]);U5 D[x]=RL(C[x],1);
 _Pragma("unroll")for(int i=0;i<25;i++){int x=i%5,y=i/5;Z t=X3(s[i],C[(x+4)%5],D[(x+1)%5]);a[PI(x,y)]=i?(Z)((__v8du)t<<RHO[i]|(__v8du)t>>(64-RHO[i])):t;}}
IN void chi5(const Z*a,Z*s){_Pragma("unroll")for(int i=0;i<25;i++){int x=i%5,y=i-x;s[i]=TL(a[i],a[y+(x+1)%5],a[y+(x+2)%5],0xD2);}}
IN void st6(K*p,Z l,Z h,int n){_mm512_mask_storeu_epi64(p,n>3?255:63,P2Q(l,Q8(0,8,1,9,2,10,3,11),h));_mm512_mask_storeu_epi64(p+4,n>3?15:0,P2Q(l,Q8(4,12,5,13,6,14,7,15),h));}
template<int S>static __attribute__((noinline)) void seg(Z*p,Z*t,int G,int sg,int n,K*c){Z s[25],a[25];__mmask8 m=(1<<n)-1;Z*o=FX[sg/2][2*G];
 #define EM(i,v) {if(S)o[i]=_mm512_maskz_permutex2var_epi64(63,t[i],Q8(0,8,1,9,2,10,0,0),v),o[60+(i)]=_mm512_maskz_permutex2var_epi64(63,t[i],Q8(3,11,4,12,5,13,0,0),v);else t[i]=v;}
 // test hooks: fC, fD and fH, set only by the cheating provers, flip a state bit or a hint
 lin5(p,a);_Pragma("unroll")for(int i=0;i<25;i++)EM(i,a[i])chi5(a,s);s[0]^=_mm512_maskz_set1_epi64(m,RC[12+2*sg]);s[7]^=_mm512_maskz_set1_epi64(fD==2*sg&&fC>=0&&fC/6==G?1<<fC%6:0,32);
 lin5(s,a);if(S&&sg==5)for(int i=0;i<15;i++)LA[2*G][i]=PQ(0x2a,Q8(0,0,0,1,0,2,0,0),a[10+i]),LA[2*G+1][i]=PQ(0x2a,Q8(0,3,0,4,0,5,0,0),a[10+i]);
 chi5(a,s);s[7]^=_mm512_maskz_set1_epi64(fD==2*sg+1&&fC>=0&&fC/6==G?1<<fC%6:0,32);int L=S&&sg==5;
 _Pragma("unroll")for(int y=0;y<5;y++){Z*b=s+5*y,h=TL(b[2],b[0],b[3],0x60),g=TL(b[1]&b[3],b[2],b[4],0x78);if(!y)h^=_mm512_maskz_set1_epi64(fH==sg&&!G,4);
  if(L&&y>1){U7 EM(25+7*y+x,Z{})}else{U5 EM(25+7*y+x,b[x])EM(30+7*y,h)EM(31+7*y,g)st6(c+27*(L?5+y:13+y),h,g,n);}}
 s[0]^=_mm512_maskz_set1_epi64(m,RC[13+2*sg]);_Pragma("unroll")for(int q=0;q<13;q++)if(q<5||!L)st6(c+27*q,s[2*q],q<12?s[2*q+1]:Z{},n);_Pragma("unroll")for(int i=0;i<25;i++)p[i]=s[i];}
static void trace(const K(*in)[10],K*c){Z s[32],t[60];for(int g=0;g<5;g++){int n=g<4?6:3;for(int k=0;k<3;k++){for(int i=0;i<8;i++)s[8*k+i]=_mm512_maskz_loadu_epi64(i>=n?0:k<2?255:15,in[6*g+i]+4*k);q88(s+8*k);}s[20]=_mm512_maskz_loadu_epi64((1<<n)-1,DM+6*g);s[24]=Z{};
 for(int j=0;j<6;j+=2)seg<0>(s,t,g,j,n,c+486*j+6*g),seg<1>(s,t,g,j+1,n,c+486*(j+1)+6*g);}}
template<int G,int n>static __attribute__((noinline)) void lb(int l){const Z*u=FX[0][0]+l;for(int o=0;o<9;o++,u+=60)for(int i=0;i<n;i++){
 #define GS(g) ((g)<3?u[600*(g)+i]:u[600*((g)%3)+i]^u[600*(((g)+1)%3)+i])
 if(G<6){Z x=GS(G);NX[o][i]=_mm512_shuffle_i64x2(x,x,0x24)^_mm512_shuffle_i64x2(x,x,0xbf);}else{Z x=GS(2*G-12),y=GS(2*G-11);NX[o][i]=_mm512_shuffle_i64x2(x,y,0x44)^_mm512_shuffle_i64x2(x,y,0x99);}}}
#define AX(s,a,b) TL(s,a,b,0x78)
template<int sr>IN void eq7(Z*o,const Z*s,const Z*u){Z p=u[1]^u[6],q=u[1]^u[4];
 #define F_(i,a,b,c) (sr?AX(s[i],a,(b)^(c)):TL(a,b,c,0x60))
 o[0]=AX(F_(0,u[1],u[2],u[3]),u[4],p^u[3]);o[1]=AX(F_(1,u[4],u[0],u[5]),u[3],p);o[2]=AX(F_(2,u[0],p,u[4]),u[3],q);o[3]=AX(F_(3,u[1],u[2],u[6]),u[0],u[4]);
 o[4]=sr?AX(s[4],u[0],X3(u[1],u[3],u[5])):u[0]&X3(u[1],u[3],u[5]);o[5]=F_(5,u[2],u[0],u[3]);o[6]=AX(sr?AX(s[6],u[1],u[3]):u[1]&u[3],u[4],u[2]);}
template<int sr,int w,int B>static __attribute__((noinline)) void tf(Z*o,const Z*s,const Z*u,const Z*v){
 if(B<0)for(int y=0;y<-B;y++,o+=5,s+=5,u+=5,v+=5){Z a[5],b[5],c[5];U5{a[x]=u[x];b[x]=u[25+x];c[x]=u[50+x];if(w)a[x]^=v[x],b[x]^=v[25+x],c[x]^=v[50+x];}
  #define PD(j,e) o[25*j+x]=sr?AX(s[25*j+x],e[m],e[n]):e[m]&e[n];
  U5{int m=(x+1)%5,n=(x+2)%5;PD(0,a)PD(1,b)PD(2,c)}U5{Z t=a[x]^b[x];b[x]^=c[x];c[x]^=a[x];a[x]=t;}
  U5{int m=(x+1)%5,n=(x+2)%5;if(!sr){Z q=c[m]&c[n];o[75+x]=AX(q,a[m],a[n]);o[100+x]=AX(q,b[m],b[n]);}else{o[75+x]=AX(AX(s[75+x],c[m],c[n]),a[m],a[n]);o[100+x]=AX(AX(s[100+x],c[m],c[n]),b[m],b[n]);}}}
 else for(int y=0;y<B;y++,o+=7,s+=7,u+=7,v+=7){Z a[7],b[7],c[7],q[7],t[7];U7{a[x]=u[x];b[x]=u[25+x];c[x]=u[50+x];if(w)a[x]^=v[x],b[x]^=v[25+x],c[x]^=v[50+x];}
  eq7<sr>(o,s,a);eq7<sr>(o+21,s+21,b);eq7<sr>(o+42,s+42,c);U7{a[x]^=b[x];b[x]^=c[x];c[x]=a[x]^b[x];}eq7<0>(q,q,c);
  if(sr){U7 t[x]=q[x]^s[63+x];eq7<1>(o+63,t,a);U7 t[x]=q[x]^s[84+x];eq7<1>(o+84,t,b);}else eq7<1>(o+63,q,a),eq7<1>(o+84,q,b);}}
IN void w2(W8&c,Z u,Z v,const Z*k,Z s,Z t,const Z*l){Z m=u^v,n=s^t;c.le=X3(c.le,CL(u,k[0],0),CL(s,l[0],0));c.lo=X3(c.lo,CL(u,k[0],1),CL(s,l[0],1));c.me=X3(c.me,CL(m,k[2],0),CL(n,l[2],0));c.mo=X3(c.mo,CL(m,k[2],1),CL(n,l[2],1));c.he=X3(c.he,CL(v,k[1],0),CL(t,l[1],0));c.ho=X3(c.ho,CL(v,k[1],1),CL(t,l[1],1));}
IN W8 w1(Z u,Z v,const Z*k){Z m=u^v;return {CL(u,k[0],0),CL(u,k[0],1),CL(m,k[2],0),CL(m,k[2],1),CL(v,k[1],0),CL(v,k[1],1)};}
IN K8 whi(const Z*e){W8 c={CL(e[34],KB[17][0],0),CL(e[34],KB[17][0],1),CL(e[34],KB[17][2],0),CL(e[34],KB[17][2],1),Z{},Z{}};_Pragma("unroll")for(int i=7;i<17;i+=2)w2(c,e[2*i],e[2*i+1],KB[i],e[2*i+2],e[2*i+3],KB[i+1]);return red(c);}
static constexpr int PS[25]={0,6,12,18,24,3,9,10,16,22,1,7,13,19,20,4,5,11,17,23,2,8,14,15,21};
template<int Y>static __attribute__((noinline)) void wp(const Z*p,K8*T,int k0){for(int k=k0;k<k0+5;k++,p+=21){Z e[35],*f=PF[k],*d=PD_[k];
  _Pragma("unroll")for(int y=Y;y<(Y?5:2);y++){Z a[5];U5{const int i=PS[5*y+x];Z t=f[i]^d[i%5];a[x]=i?(Z)((__v8du)t<<RHO[i]|(__v8du)t>>(64-RHO[i])):t;}U7{Z t=p[7*(y-Y)+x];e[7*y+x]=x==2?X3(t,a[1],a[2]):x<5?t^a[x]:t;}}
  if(Y)T[k]=whi(e);else{W8 c=w1(e[0],e[1],KB[0]);_Pragma("unroll")for(int i=1;i<7;i+=2)w2(c,e[2*i],e[2*i+1],KB[i],e[2*i+2],e[2*i+3],KB[i+1]);T[k]=red(c);}}}
template<int Y>IN void hb(K8*T){Z*P=PP[0],*Q=PP[1];const int B=Y?3:2;
 for(int u=0;u<3;u++){tf<0,0,B>(P,P,NX[3*u],P);wp<Y>(P,T,5*u);}tf<0,1,B>(Q,Q,NX[0],NX[6]);tf<1,1,B>(P,Q,NX[3],NX[6]);wp<Y>(P,T,20);tf<1,1,B>(Q,Q,NX[0],NX[3]);wp<Y>(Q,T,15);}
IN void par5(int k0){for(int k=k0;k<k0+5;k++){Z*s=PF[k],C[5];U5 C[x]=X3(X3(s[x],s[x+5],s[x+10]),s[x+15],s[x+20]);U5 PD_[k][x]=C[(x+4)%5]^RL(C[(x+1)%5],1);}}
template<int G>static void hd(){lb<G,25>(0);for(int u=0;u<3;u++)tf<0,0,-5>(PF[5*u],0,NX[3*u],0),par5(5*u);tf<0,1,-5>(PF[15],0,NX[0],NX[6]);tf<1,1,-5>(PF[20],PF[15],NX[3],NX[6]);par5(20);tf<1,1,-5>(PF[15],PF[15],NX[0],NX[3]);par5(15);
 lb<G,14>(25);hb<0>(TT[0][G]);lb<G,21>(39);hb<2>(TT[1][G]);}
static void head(const K*kap){for(int i=0;i<18;i++)KB[i][0]=BQ(kap[i][0]),KB[i][1]=BQ(kap[i][1]),KB[i][2]=KB[i][0]^KB[i][1];
 hd<0>();hd<1>();hd<2>();hd<3>();hd<4>();hd<5>();hd<6>();hd<7>();hd<8>();
 for(int o=0;o<9;o++){int k=o/3*5+o%3;for(int i=0;i<6;i++)TT[i/3][i%3][k]=mz(0xc0,TT[i/3][i%3][k]);Z e[35],*a=LA[o];for(int y=0;y<3;y++){U5 e[14+7*y+x]=a[5*y+x];e[16+7*y]^=a[5*y+1];e[19+7*y]=e[20+7*y]=Z{};}TT[1][2][k]=TT[1][2][k]^whi(e);}}
