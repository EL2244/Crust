// the protocol; isP=1 prover, 0 verifier
static K AL ty[MI];static u8 em[2][4][MI/4];
#define MX_(a,k,c) a=_mm512_mask_xor_epi64(a,k,a,c)
#define G4(D,p) _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_loadu2_m128i((__m128i*)(D+p[1]),(__m128i*)(D+p[0]))),_mm256_loadu2_m128i((__m128i*)(D+p[3]),(__m128i*)(D+p[2])),1)
static u8 sgm[MI/4];static K sck;static int sbad,adq;static uint32_t seed[8];static K AL om[400],o2[400],avf[MI];
// step 5: the n coefficients o span K over F
static int span(const K*o,int n){static K AL p[128];u16 B[8][8];int pv[8],r=0;memcpy(p,o,16*n);pl_cv(p,n,BM);for(int i=0;i<n&&r<8;i++){u16 v[8];for(int a=0;a<8;a++)v[a]=pl_sy(p[i],a);
  for(int j=0;j<r;j++){u16 l=v[pv[j]];for(int a=0;a<8;a++)v[a]^=f16(l,B[j][a]);}int c=0;while(c<8&&!v[c])c++;if(c==8)continue;u16 iv=EX[65535-LG[v[c]]];for(int a=0;a<8;a++)B[r][a]=f16(v[a],iv);pv[r++]=c;}return r==8;}
static int run(u8*pf,long*len){static K AL Sh[26][64],U[26][64],Mj[16][128],Uj[16][128],hi[16][32],lo[16][304];K t0[64],tau[32],r[40],u[25],t=2,tp[65],v=0,b[25],o,c[16],x;pp=pf;
 nm=np=ne=bad=rounds=0;vp=0;nS=0;tq_=__rdtsc();memcpy(ST,IV,32);int pa[10]={LVE,R4,GG,J,C,CL_,kd,NC,gb64,GB};h1(ST,pa,40,1);{static K AL q[2*MI];int n=0;for(int i=0;i<NI;i++)if(par[i]==NI&&!SEG(perm[i]))q[n++]=pub[0][i],q[n++]=pub[1][i];while(n&3)q[n++]=0;hash(ST,(Z*)q,n/4,2);}
 K*mp=(K*)(pf+0);pp+=16*NP;
 if(isP){ly_trace(in,26,rc,out);LP(0)static Z rb[MI*2+64];int nr=Rp+1;
  for(int i=0;i<NI;i+=4){for(int h=0;h<2;h++){u64*s[4];for(int j=0;j<4;j++)s[j]=h?out[perm[i+j]]:in[perm[i+j]];K(*D)[MI]=h?OC:IC;for(int p=0;p<(h&&C<2?4:12);p+=4){Z a[4]={LDU(s[0]+2*p),LDU(s[1]+2*p),LDU(s[2]+2*p),LDU(s[3]+2*p)};tr4(a);for(int j=0;j<4;j++)STU(D[p+j]+i,a[j]);}if(!h){Z e=_mm512_set_epi64(s[3][25],s[3][25],s[2][25],s[2][25],s[1][25],s[1][25],s[0][25],s[0][25]);for(int k=0;k<4;k++)em[0][k][i/4]=_mm512_test_epi64_mask(e,B64(1<<k)),em[1][k][i/4]=em[0][k][i/4]&sgm[i/4];}STU(D[12]+i,_mm512_set_epi64(0,s[3][24],0,s[2][24],0,s[1][24],0,s[0][24]));}}
  uint32_t sd[8];memcpy(sd,ST,32);h1(sd,seed,32,3);int pq[9]={pl_n,pl_t,pl_s,pl_rho,pl_g,pl_mu,pl_T,pl_gz,Rp};h1(sd,pq,36,4);for(int g=0,n=C>1?4*KI:NI;g<NI;g+=C*n)hash(sd,(Z*)in[g],n*13/4,5);memcpy(pl_seed,sd,32);h1(sd,pq,4,8);pl_xof(sd,rb,((kd*nr+(kd-NB)*NT)/4+16)&~15,7);K*q=(K*)rb;
  for(int i=0;i<kd;i++){K*z=col+i*NC;if(i<NB)for(int g=0;g<GB;g++){u64*s=in[perm[g*NB+i]];K*y=z+g*ND;STU(y,LDU(s));STU(y+4,LDU(s+8));if(C<2)memcpy(y+8,s+16,32),y[10]=s[25];else STU(y+8,LDU(s+16)),memcpy(y+12,s+24,16);}else memcpy(z,q,16*NT),q+=NT;for(int j=0;j<nr;j++)z[NT+j]=*q++;}
  #define PDC(i) col[ps[i]*NC+NT+(i)/(kd-1)]
  if(!dry){x=0;for(int j=15;j>0;j--){x^=appc(FW,PDC(PD+j-1));x=M(x,x);}PDC(PD+15)=appc(BW,x);}LP(1)
  if(!dry&&!xp){pl_commit(col,ST,&pp);LP(2)for(int q=0;q<nr;q++){for(int i=0;i<pl_k;i++)yp[q][i]=((K*)&PC(i,(NT+q)/4))[(NT+q)%4];pl_cv(yp[q],pl_k,FM);}for(int q=0,i=0;q<Rp;q++)for(int e=q<Rp-1?i+kd-1:NQ_;i<e;i++)pv[i]=yp[q][pl_tl+ps[i]];}LP(1)}
 else{memcpy(ms,mp,16*NP);if(!xp)pl_vcommit(&pp,ST);}
 grind(4,0);coins(t0,48);K*u0=t0+16,*u1=t0+29,*uf=t0+31,*be=t0+34,sg[2]={1,0};memcpy(tau,t0,256);tab_(w0,t0,1,sg,0,NA);w0[NI]=0;tp[0]=1;for(int i=1;i<65;i++)tp[i]=tp[i-1]<<1;
 if(ad>0)er0=M(u1[0],w0[adq]);o=1;for(int a=0;a<4;a++)if(rad[a]>2)o=M(o,M(tau[a],tau[a])^tau[a]^1);
 if(!isP)vp=M(u1[0],dot(w0,pub[0],NI))^M(u1[1],dot(w0,pub[1],NI))^(C>1?M(olv(tau,o),M(uf[0],TAG)):0);
 {K S[2][13],q[13];if(C>1){sg[0]=0;sg[1]=1;tab_(w1,t0,1,sg,0,NA);if(isP){for(int p=0;p<13;p++)dot2(w0,OC[p],w1,OC[p],NI,c),S[0][p]=c[0],S[1][p]=c[1];c[0]=dot(S[0],u1,2);c[1]=dot(S[1],u0,13);}x=halve(c);tau[6]=M(x,INV(x^1));
   for(int p=0;p<13;p++){q[p]=M(x,u0[p])^(p<2?u1[p]:0);if(isP)v^=M(q[p],S[0][p]^M(x,S[1][p]));q[p]=M(q[p],x^1);}}
  else{memset(q,0,sizeof q);if(isP){dot2(w0,OC[0],w0,OC[1],NI,S[0]);sck=dot(S[0],u1,2);for(int i=0;i<NI;i+=4)STU(OC[2]+i,_mm512_maskz_mov_epi64(0x55,LDU(OC[2]+i)));c[0]=dot(w0,OC[2],NI);}K*m=snd(c,1,&x);wt(x,m[0]);q[0]=u1[0];q[1]=u1[1];q[2]=x;v=sck^M(x,c[0]);}
  for(int l=0;l<25;l++)u[l]=l&1?M(q[l/2],X64):q[l/2];if(C<2)u[5]=0;}
 K cm=since(0),ye[4],yr[4],r1[32],sx[2];int eM=0;LP(3)
 for(int d=J-1;;d--){int top=d==J-1,e0=ne;x=geo(rc[d][0],tp);x^=M(tau[6],x^geo(rc[d][7],tp));x=M(M(x,olv(tau,o)),u[0]);v^=x;vp^=x;
  {K q[6],T=t,s=1;for(int i=0;i<6;i++)q[i]=T^1,s=M(s,T^1),T=M(T,T);binv(q,6);for(int i=0;i<6;i++)tau[NA+i]=q[i]^1;x=s;}K sc=x;ctau=tau;
  if(top){sinit(tau,4,0);if(isP){K k[2]={M(cm,u1[0]),M(cm,u1[1])},bb[6];for(int i=0;i<6;i++)bb[i]=M(cm,be[i]);for(int s=0;s<5;s++)lin(Ds[s],IC[2*s],MI,k,2,NI),Ds[s][NI]=0;for(int s=1;s<5;s++)for(int i=0;i<NI;i+=4)STU(Ds[s]+i,X(LDU(Ds[s]+i),LDU(Ds[0]+i)));
    for(int i=0;i<NI;i+=4){const int*q=par+i;Z w=LDU(w0+i),a[4]={G4(Ds[1],q),G4(Ds[2],q),G4(Ds[3],q),G4(Ds[4],q)};u8 m1=em[1][1][i/4],m2=em[1][2][i/4],m3=em[1][3][i/4];MX_(a[0],m1,bk(bb[0]));MX_(a[0],m2,bk(bb[1]));MX_(a[0],m3,bk(bb[2]));MX_(a[1],m2,bk(bb[3]));MX_(a[1],m3,bk(bb[4]));MX_(a[2],m3,bk(bb[5]));
     for(int s=0;s<4;s++){AC c={ZZ,ZZ,ZZ};mac(&c,a[s],w);STU(sA[s]+i,acr(&c));STU(sB[s]+i,_mm512_maskz_mov_epi64(em[1][s][i/4],bk(1)));}}if(C<2){for(int i=0;i<NI;i+=4)STU(av+i,G4(w0,(chd+i)));dot2(w0,pub[0],w0,pub[1],NI,c);sck^=dot(c,u1,2)^dot(av,Ds[0],NI);for(int s=0;s<4;s+=2)dot2(sA[s],sB[s],sA[s+1],sB[s+1],NI,c),sck^=c[0]^c[1];sbad=sck!=0;}}}
  K ae[4];if(!d){sinit(tau,C>1?5:3,1);K c1=since(C-1),c0=M(c1,cm),c2=since(eM);tab_(w1,r1,c2,sx,0,NA);w1[NI]=0;axp(av,0,w0,c1,NI+1);for(int i=0;i<NI;i++)sA[0][i]=av[chd[i]],sA[1][i]=w1[chd[i]],sA[2][i]=w1[i];
   if(C>1){tab_(sA[3],t0,c0,sg,0,NA);axp(sA[4],0,w0,c0,NI);}for(int s=0;s<4;s++)ae[s]=ye[s];for(int s=0,k=0;s<3;s++)for(int q=s+1;q<4;q++)ae[q]^=M(yr[s],M(cm,be[k++]));
   if(isP){memcpy(sB[0],Ds[0],16*NI);lin(sB[1],Ds[1],MI,yr,4,NI);for(int i=0;i<NI;i+=4){Z a=ZZ;for(int s=0;s<4;s++)MX_(a,em[0][s][i/4],bk(ae[s]));STU(sB[2]+i,a);}if(C>1)lin(sB[3],IC[0],MI,u0,13,NI),lin(sB[4],IC[10],MI,uf,3,NI);}}LP(3)
  ly_ny=top&&C<2?1:5;if(isP)ly_core(d,tau,u,t,v,r,b,Sh[0],&o);else{for(int i=0;i<NA+6;i++){int a=ord[i];r[a]=ly_round(0,a<NA&&rad[a]>2?4:2,a);}o=1;for(int a=0;a<4;a++)if(rad[a]>2)o=M(o,M(r[a],r[a])^r[a]^1);}LP(4)
  int m=top?7:5,pb=np;K Y[28]={0},w[28]={0},W[25],ra,rb,rh;np+=m;for(int l=0;l<25;l++)u[l]=M(u[l],sc);
  if(isP){memcpy(Y,pv+pb,16*m);for(int y=0;y<5;y++){K*p=b+5*y,*q=u+5*y,*A=Y+m+3*y,*B=w+m+3*y;A[0]=p[1];A[1]=p[3];A[2]=p[0];B[0]=M(q[0],p[2])^M(q[4],p[0]);B[1]=M(q[1],p[2])^M(q[2],p[4]);B[2]=M(q[3],p[4]);}if(top)for(int s=0;s<4;s++)Y[m+15+s]=sB[s][0],w[m+15+s]=sA[s][0];dot2(Y,w+2*m,Y+2*m,w,2*m,c);}
  ra=halve(c);if(isP){axp(Y,Y,Y+2*m,ra,2*m);axp(w,w+2*m,w,ra,2*m);dot2(Y,w+m,Y+m,w,m,c);}rb=halve(c);K*ys=ms+nm;if(isP){axp(ys,Y,Y+m,rb,m);if(xp)for(int i=0;i<m;i++)pv[pb+i]^=ys[i]^tg[nm+i],ys[i]=xp>1?ys[i]:tg[nm+i];if(cheat_at>=nm&&cheat_at<nm+m)ms[cheat_at]^=cheat_d;}nm+=m;rh=coin(ys,m,3);
  {K f[4]={1,rb,ra,M(ra,rb)},p=1;for(int i=0;i<m;i++){p=M(p,rh);pw[pb+i]=p;pe[pb+i]=ne;if(!isP)vp^=M(p,ys[i]);for(int h=0;h<4;h++)Y[h*m+i]=M(p,f[h]),w[h*m+i]=M(ys[i],f[3-h]);}x=M(f[3],o);
   for(int y=0;y<5;y++){K*q=u+5*y,*A=Y+m+3*y,*B=w+m+3*y,*g=W+5*y;for(int i=0;i<5;i++)g[i]=M(x,q[i]^q[(i+3)%5]);g[1]^=A[0];g[3]^=A[1];g[0]^=A[2]^M(B[0],q[4]);g[2]^=M(B[0],q[0])^M(B[1],q[1]);g[4]^=M(B[1],q[2])^M(B[2],q[3]);}
   if(top){eM=ne;memcpy(r1,r,512);sx[0]=M(r[6]^1,ia[6][0]);sx[1]=0;for(int s=0;s<4;s++)ye[s]=C>1?M(Y[m+15+s],tau[6]^1):Y[m+15+s],yr[s]=w[m+15+s];}}nS=0;
  {static K AL E[128],Cx[5][72];E[0]=1;for(int i=0;i<6;i++){axp(E+(1<<i),0,E,r[NA+i],1<<i);for(int j=0;j<1<<i;j++)E[j]^=E[j+(1<<i)];}memcpy(E+64,E,1024);for(int l=0;l<25;l++)axp(U[l],0,E+ROt[l],W[PIw(l)],64);
   for(int y=0;y<5;y++){for(int z=0;z<64;z+=4)STU(Cx[y]+z,X3(X3(LDU(U[y]+z),LDU(U[y+5]+z),LDU(U[y+10]+z)),LDU(U[y+15]+z),LDU(U[y+20]+z)));Cx[y][64]=Cx[y][0];}for(int l=0;l<25;l++)for(int z=0;z<64;z+=4)STU(U[l]+z,X3(LDU(U[l]+z),LDU(Cx[(l+1)%5]+z),LDU(Cx[(l+4)%5]+z+1)));}LP(5)
  memcpy(tau,r,16*NA);if(!d){x=since(e0);int ax=C>1?25:20;memset(U[25],0,1024);if(C<2){if(!isP)vp^=M(olv(tau,o),geo(TAG,U[20]));memset(U[20],0,2048);}K g[5];for(int k=0;k<5;k++)g[k]=M(x,sA[k][0]);K g1=M(g[1],cm),z0=M(g[0],cm)^M(g1,yr[0]^yr[1]^yr[2]^yr[3]);
   for(int p=0;p<(C>1?13:10);p++)addc(U,p,(p<10?M(u1[p&1],p<2?z0:M(g1,yr[p/2-1])):M(g[4],uf[p-10]))^(C>1?M(g[3],u0[p]):0),p<12?2:1);for(int s=0;s<4;s++)U[ax][s]=M(g[2],ae[s]);
   if(isP){tab_(w1,r,1,0,0,NA);memset(Sh[ax],0,C>1?1024:2048);for(int s=0;s<4;s++){Z a=ZZ;for(int i=0;i<NI;i+=4)MX_(a,em[0][s][i/4],LDU(w1+i));Sh[ax][s]=hx(a);}}break;}
  int pos[25];for(int l=0;l<25;l++)u[l]=1,pos[l]=l;for(int n=25;n>1;){int h=(n+1)/2,k=64*(n-h);if(isP)dot2(Sh[0],U[h],Sh[h],U[0],k,c);x=halve(c);if(isP)axp(Sh[0],Sh[0],Sh[h],x,k);axp(U[0],U[h],U[0],x,k);if(n&1)axp(U[h-1],0,U[h-1],x,64);for(int l=0;l<25;l++)if(pos[l]>=h)pos[l]-=h,u[l]=M(u[l],x);n=h;}
  K*hz=Sh[0];if(rounds+1==ad&&isP){adk=64;apol(64);axp(hz=Sh[1],Sh[0],apo,M(M(er0,since(0)),INV(1^dot(U[0],apo,64))),64);}K*mz=snd(hz,64,&t);
  tp[1]=t;for(int i=1;i<64;i*=2){axp(tp+i+1,0,tp+1,tp[i],i);}scl(tp[64]);axp(U[1],tp,U[0],tp[64],64);for(int z=0;z<64;z++)wt(U[1][z],mz[z]);if(isP)v=dot(tp,Sh[0],64);LP(6)}
 LP(3)K ga,la[16];int R=8*ND;coins(&ga,1);frt(Uj,U,1);PD=np;K*m=ms+nm;nm+=15;if(isP){frt(Mj,Sh,0);for(int j=1;j<16;j++){x=dot(Mj[j],Uj[j],R);if(xp)pv[np+j-1]=SQ(M(x^tg[nm-16+j],INV(ga)),128-j),pv[np+15]=(j>1?pv[np+15]:0)^SQ(pv[np+j-1],j);m[j-1]=x^M(ga,SQ(pv[np+j-1],j));if(nm-16+j==cheat_at)m[j-1]^=cheat_d;}}coin(m,15,0);coins(la,16);
 for(int j=1;j<16;j++){axp(Uj[j],0,Uj[j],la[j],R);x=M(la[j],ga);for(int i=0;i<j;i++)x=RT_(x);wt(x,0);c[j]=M(la[j],m[j-1]);if(!isP)vp^=m[j-1];}wt(ga,0);c[0]=0;if(!isP)vp^=unt(c);
 {int pos[128];memset(om,0,sizeof om);for(int l=0;l<R;l++)om[l]=1,pos[l]=l;for(int n=R;n>1;){int h=(n+1)/2,k=n-h;if(isP){K a[16],e[16];for(int j=0;j<16;j++)dot2(Mj[j],Uj[j]+h,Mj[j]+h,Uj[j],k,c),a[j]=c[0],e[j]=c[1];c[0]=unt(a);c[1]=unt(e);}x=halve(c);for(int l=0;l<R;l++)if(pos[l]>=h)pos[l]-=h,om[l]=M(om[l],x);
   for(int j=0;j<16;j++){if(isP)axp(Mj[j],Mj[j],Mj[j]+h,x,k);axp(Uj[j],Uj[j]+h,Uj[j],x,k);if(n&1)Uj[j][h-1]=M(x,Uj[j][h-1]);x=M(x,x);}n=h;}}
 {int nl;for(int j=0;j<16;j++){x=Uj[j][0];for(int i=0;i<j;i++)x=RT_(x);tab_(hi[j],tau,x,0,0,3);nl=tab_(lo[j],tau,1,0,3,NA);for(int a=0;a<NA;a++)tau[a]=RT_(tau[a]);}for(int h=0;h*nl<NB*GB;h++){for(int j=0;j<16;j++)c[j]=hi[j][h];lin(avf+h*nl,lo[0],304,c,16,nl);}memcpy(av,avf,16*NB);memset(av+NB,0,16*(kd-NB));}LP(7)
 if(dry){NP=nm;PD|=np<<16;return 0;}
 if(!span(om,R))bad=1;int kk=pl_k;K*G=ya+pl_tl;if(isP)pl_fold(om,ya);for(int g=1,e=ne;g<GB;g++){K*l=lv[0];axp(l,0,avf+g*NB,since(e),NB);if(isP){memset(o2,0,sizeof o2);memcpy(o2+g*R,om,16*R);pl_fold(o2,yp[7]);dot2(G,l,yp[7]+pl_tl,av,NB,c);}x=halve(c);axp(om+g*R,0,om,x,R);if(isP)axp(ya,ya,yp[7],x,kk);axp(av,l,av,x,NB);}LP(8)
 for(int q=0;q<Rp;q++){K*l=lv[0],*p=yp[q]+pl_tl,*mm=yp[Rp]+pl_tl;padw(q,l);if(xp&&isP){for(int i=q*(kd-1);i<np&&i<(q+1)*(kd-1);i++)p[ps[i]]=pv[i];if(q==Rp-1){uint32_t s2[8];memcpy(s2,ST,32);x=coin(tg+nm,3,0);memcpy(ST,s2,32);K d=M(dot(G,l,kd)^tg[nm],INV(l[NB]));G[NB]^=d;K y=INV(M(x,x));for(int e=0;e<2;e++){for(int i=0;i<kd;i++)mm[i]=M(y,ty[i]^G[i]^M(x,p[i]));if(!e)p[0]^=M(M(dot(av,mm,kd)^tg[nm+2],x),INV(av[0]));}}}if(isP)dot2(G,l,p,av,kd,c);
  if(q<Rp-1)x=halve(c);else{m=ms+nm;nm+=3;if(isP){dot2(l,mm,av,mm,kd,m+1);m[0]=c[0];m[1]^=c[1];if(cheat_at>=nm-3&&cheat_at<nm)ms[cheat_at]^=cheat_d;}x=coin(m,3,2);vp=m[0]^M(x,vp^M(x,m[1]^M(x,m[2])));if(!l[NB]||!av[0])bad=1;K y=M(x,x);for(int a=0;a<8;a++)om[8*(NT+Rp)+a]=M(y,1<<a);if(isP)axp(ya,ya,yp[Rp],y,kk);}
  for(int a=0;a<8;a++)om[8*(NT+q)+a]=M(x,1<<a);if(isP)axp(ya,ya,yp[q],x,kk);axp(av,l,av,x,kd);}
 if(bad)return 2;if(xp){if(!isP)ty[0]^=M(vp^dot(av,ty,kd),INV(av[0]));return 0;}if(isP){vp=dot(av,G,kd);memcpy(mp,ms,16*NP);LP(9)pl_open(om,ya,av,vp,ST,&pp);LP(10)*len=pp-pf;return 0;}
 int rv=pl_vopen(om,av,vp,ST,&pp);return rv?100+rv:pp-pf!=*len?3:0;}
