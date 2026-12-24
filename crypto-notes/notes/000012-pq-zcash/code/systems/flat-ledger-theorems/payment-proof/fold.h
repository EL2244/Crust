// fold.h: sum be_q db_k ds_m R[q][k][m] without R
static K fold(const K*be,const K*db,const K*ds){static KV c[16],t,u,im[2][2],zt[2]; static K ca[1024],cp[128]; static u64 TQ8[8][16][16],Mx[16][16]; K ex=K0; memset(c,0,sizeof c);
 constexpr int n=SWD<512?1:2; // strata of 512 points pair up
 for(int q=0;q<TQ;q+=n){KV y[2][8]; for(int e=0;e<n;e++){int x=xq[q+e]; u16 w[64]; w[0]=1; for(int k=0;k<6;k++){u16 s=WB[x>>k]; for(int i=0;i<(1<<k);i++)w[i+(1<<k)]=b16(w[i],s);} V a=VL(w),b=VL(w+32); KV*o=y[e]; k0(o); kxb(LDK(be+q+e),_mm512_permutex2var_epi8(a,DE0,b),_mm512_permutex2var_epi8(a,DE1,b),o);
   for(int k=0;k<3;k++){u16 s=WB[x>>(6+k)]; for(int i=0;i<(1<<k);i++){if(k==2)kc8(o+i,s,o+i+4); else k0(o+i+(1<<k)),kc16(o+i,s,o+i+(1<<k));}} ex=kx(ex,k8(LDK(be+q+e),WB[x>>10]));}
  u64 m=MM[WB[xq[q]>>9]]; for(int i=0;i<8;i++)UN for(int p=0;p<16;p++){V b=n>1?y[1][i].p[p]:ZV,s=vx(y[0][i].p[p],b); c[i].p[p]=vx(c[i].p[p],s); c[8+i].p[p]=vx3(c[8+i].p[p],af(s,m),b);}}
 for(int i=0;i<16;i++)kv2aos(c+i,ca+64*i); tha(ZK,zt); tha(ZK+1,zt+1);
 for(int p=0;p<8;p++){for(int j=0;j<128;j++){K s=K0; for(int r=0;r<8;r++)if(DD[p]>>r&1)s=kx(s,ca[8*j+r]); cp[j]=s;} mats(cp,Mx); for(int h=0;h<2;h++){tha(zt+h,&t,Mx); for(int o=0;o<16;o++)matv(t.p[o],TQ8[p][o]+8*h);}}
 memset(im,0,sizeof im); for(int a=0;a<64;a++){SE e; sex(La[a],&e); for(int h=0;h<2;h++){dots(ZK[h].p,0,&e,0,1,u.p); for(int g=0;g<2;g++){tha(&u,&t,TQ8[4*g+(a>>4)]); kc16(&t,DU[a&15],im[g]+h);}}}
 ykv(Lb,Lc); static KV w[BETA]; static SE s[BETA]; for(int g=0;g<2;g++){for(int h=0;h<2;h++)for(int o=0;o<16;o++)matv(im[g][h].p[o],Mx[o]+8*h); for(int h=0;h<BETA;h++){if(g)tha(YK[h]+1,&t,Mx),ka(w+h,&t); else tha(YK[h],w+h,Mx),sex(LDK(db+1+h),s+h);}} dots(w->p,16,s,1,BETA,t.p); aos2kv(ds,&u); K r=kdot(&t,&u,1),z=K0;
 wide(SW); for(int j=0;j<5;j++){KV a; k0(&a); K b[64]; for(int p=1;p<8;p++){for(int m=0;m<4;m++)memcpy(b+16*m,GW+112*(4*j+m)+16*(p-1),256); aos2kv(b,&u); tha(&u,&t,TQ8[p]); ka(&a,&t);} for(int i=0;i<64;i++)b[i]=kb16(LDK(ds+16+4*j+(i>>4)),DU[i&15]); aos2kv(b,&u); z=kx(z,kdot(&a,&u,1));}
 k0(&u); kset(&u,0,SW[0]); kset(&u,1,kget(XH+2,0)); tha(&u,&t,TQ8[7]); z=kx(z,kx(sm(kb16(kget(&t,0),DU[0]),LDK(ds+36)),sm(kx(kget(&t,1),ex),LDK(ds+37)))); return kx(r,sm(z,LDK(db)));}
