// Honest and cheating witnesses of the benchmark statement; the end of main in a driver that defines run, nt, sd, w2 and x2.
 int g=0;for(int i=0;i<nt;i++){mkw(w2,x2,i%4!=1&&i%4!=3,i%4<2);g+=!run<1>(&w2,x2,sd)&&!run<0>(0,x2,0);}printf("honest (4 dummy patterns) accepted %d/%d\n",g,nt);
 const char*nm[]={"sbox fault","y=0 fault","mint out+1","mint fee","dummy value","sibling","pos","row","col","nk0","ak0","v_in","aux bit","bad tag","tau flip"};
 for(int k=0;k<15;k++){int ac=0,sf=0,N=k==12?nt*8:nt;for(int i=0;i<N;i++){int l=i&1;fJ=fA=-1;if(k<2){fJ=rn()%31;fR=rn()%10;fP=fR==9?32+rn()%32:rn()%64;fV=k?0:1+rn()%255;}u64 sv_=rs;mkw(w2,x2,k!=4||l,k!=4||!l);
   if(k==1){fV=((u8*)&YS[fR+1][fJ])[fP];if(!fV)fV=1;rs=sv_;mkw(w2,x2,1,1);}if(k==2)w2.v[2+l]+=1ULL<<rn()%45;if(k==3)x2.misc[0]^=1ULL<<rn()%51;if(k==4)w2.v[l]=5,w2.v[2]+=5;if(k==5){int i=rn()%10;w2.blk[l][1+i][((w2.pos[l]>>(1+2*i)&3)+1+rn()%2)%3]^=XP[rn()%128];}if(k==6)w2.pos[l]^=1<<rn()%21;if(k==7)w2.row[l]^=1<<rn()%6;
   if(k==8)w2.col[l]=(w2.col[l]+1+rn()%159)%160;if(k==9)w2.nk[rn()%4]^=XP[rn()%128];if(k==10)w2.ak[0]^=XP[rn()%128];if(k==11)w2.v[l]^=1,w2.v[2]+=(w2.v[l]&1)*2-1;
   if(k==12){fA=rn()%7;do fB=rn()%128;while((fA<3&&fB%64>50)||(fA==3&&!(0xffffffff011fffffULL>>fB%64&1)));}if(k==13){w2.ak[1][1]^=1ULL<<(56+rn()%8);gen(w2,x2);rows(w2);}if(k==14)w2.tau[l]=0,w2.row[l]=0;
   sf+=run<1>(&w2,x2,sd);ac+=!run<0>(0,x2,0);}printf("%s: accepted %d/%d selfcheck caught %d\n",nm[k],ac,N,sf);}
 const char*n2[]={"u weight3 (xor of rows)","v weight3 (xor of columns)","s0=s1=1","x=0,y!=0","dummy with value","value with bit 51"};int ln[]={244,246,115,-2,189}; // ln: the check removed in the control run; values have 51 bit wires, so the last cheat has no single check
 for(int k=0;k<6;k++){int ac[2]={};for(int z=0;z<1+(k<5);z++)for(int i=0;i<nt/2;i++){fJ=fA=off=-1;xo=zero;mkw(w2,x2,k!=4,1);w2.col[1]=140;if(k<3)w2.col[0]=7,w2.row[0]=7;
  if(k==2){int c=7;w2.pos[0]|=6;w2.blk[0][1][1]=tb(65,c);w2.blk[0][1][2]=tb(66,c);memcpy((u8*)&w2.blk[0][1][3]+5,&tx(65,c),5);memcpy((u8*)&w2.blk[0][1][3]+10,&tx(66,c),5);}
  if(k==3){gen(w2,x2);for(int t=0;t<9*31*64&&fJ<0;t++)if(!((u8*)&XS[t/64%9][t/576])[t%64])fJ=t/576,fR=t/64%9,fP=t%64,fV=1+rn()%255;}if(k==4)w2.v[0]=5,w2.v[2]+=5;if(k==5)w2.v[0]+=1ULL<<51,w2.v[2]+=1ULL<<51;
  gen(w2,x2);rows(w2);if(k==0){put(Tb(4,0),7,tb(7,7)^tb(1,7)^tb(2,7));tx(4,7)=tx(7,7)^tx(1,7)^tx(2,7);put(Tb(7,0),7,rk());fA=4;fB=7;xo=K{22,0};}
  if(k==1){for(int p=0;p<96;p++)put(Tb(p,0),4,tb(p,7)^tb(p,1)^tb(p,2)),tx(p,4)=tx(p,7)^tx(p,1)^tx(p,2);for(int h=0;h<2;h++)put(TL[h][0],4,get(TL[h][0],7)^get(TL[h][0],1)^get(TL[h][0],2));put(Tb(7,0),7,rk());fA=5;fB=7;xo=K{22,0};}
  if(z)off=ln[k];run<1>(&w2,x2,sd);ac[z]+=!run<0>(0,x2,0);}printf("%s: accepted %d/%d",n2[k],ac[0],nt/2);if(k<5)printf(", with its check removed %d",ac[1]);puts("");}}
