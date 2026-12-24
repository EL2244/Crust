struct Ctx{K tab[2],td[2],nat[2],b[2],par;u64 j,cap,nb;u8 cid[32];};static Ctx VC;static int LCB;typedef std::vector<K> VK;
static K vinv(K a){K r=one;for(int i=1;i<128;i++)a=mul(a,a),r=mul(r,a);return r;}static K vpw(K a,int n){K r=one;while(n--)r=mul(r,a);return r;}
static VK vLT(const VK&a){VK N(1664,zero);for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<64;z++){K w=a[PI(x,y)*64+(z+RHO[x+5*y])%64];N[(x+5*y)*64+z]^=w;for(int k=0;k<5;k++)N[((x+4)%5+5*k)*64+z]^=w,N[((x+1)%5+5*k)*64+(z+63)%64]^=w;}return N;}
static K val3(K t,int i){return i==0?t^one:i==1?t:t^mul(t,t);}static K vphi(K r,int i){K a=mul(r,r),b=mul(a,r);return i==0?one^b:i==1?r^a^b:i==2?r^mul(a,a):i==3?r^a:a^b;}static K vlam(K t,int i){return !i?one:i<4?t:mul(t,t);}
static const int8_t LINE[7]={0x55,0x2b,0x3d,0x4d,0x3a,0x20,0x40},TA_[4]={0,1,3,4},TBm[4][7]={{0,0,0x52,0x10,0x2a,4,0},{0xc,0,0,0x44,0,0,8},{0,0x42,0x12,0,0,4,0},{0x4a,0x21,0,0,0,0,4}}; // masks over (b0..b4,h,g)
static int verify(const Pub&x,const u8*pf,int len){if(len!=16*(NM+129)+LCB)return 10;VK mm(NM+129);memcpy(mm.data(),pf,16*(NM+129));const K*ms=mm.data(),*sv=ms+NM+1;const u8*lc=pf+16*(NM+129);
 if(x.fee>>VB||x.cap>>VB||x.nb>1||x.sg>1||x.z||!x.j||x.j>>40||(uint32_t)x.bk[0][0]||(uint32_t)x.bk[1][0])return 9;if(memcmp(x.tab,VC.tab,32)||memcmp(x.td,VC.td,32)||memcmp(x.nat,VC.nat,32)||memcmp(x.b,VC.b,32)||memcmp(&x.par,&VC.par,16)||x.j!=VC.j||x.cap!=VC.cap||x.nb!=VC.nb)return 8;
 alignas(64) u8 st[32],pre[416];alignas(64) K top[24],c[132];memcpy(pre,VC.cid,32);memcpy(pre+32,&x,384);if(lcv_commit(lc,st,pre,416,top,21))return 7;K*tau=top+17;VK w_(NM+1,zero);int p=0,rd=3;K cs=zero; // claim v=cs+<w_,ms>
 auto sc=[&](K r){for(int i=0;i<p;i++)w_[i]=mul(w_[i],r);cs=mul(cs,r);};auto lau=[&](int R){fsv_long(st,ms+p,2*R-2,16+rd++,c,1);K r=c[0];sc(vpw(r,R-1));for(int e=0;e<2*R-1;e++)if(e!=R-1)w_[p++]=vpw(r,e);return r;};
 fsv_long(st,ms,9,16+rd++,c,3);K rg=c[0],ch=c[1],ts=c[2];for(int h=0;h<2;h++)for(int s=0;s<2;s++)for(int g=h&&s?2:3;g<5;g++)w_[p++]=mul(mul(val3(ts,s),vphi(rg,g)),h?ch:one);
 fsv_long(st,ms+p,24,16+rd++,c,2);K r2=c[0],r3=c[1];for(int j=0;j<5;j++)for(int i=!j;i<5;i++)w_[p++]=mul(vpw(r2,i),vpw(r3,j))^mul(vlam(tau[2],i),vlam(tau[3],j));
 K gc[88];fsv_long(st,ms+p,4,16+rd++,c,1);K r1=c[0];for(int i=1;i<5;i++)w_[p++]=vpw(r1,i)^vlam(tau[1],i);fsv_kept(st,ms+p,32,c,87);rd++;K rs=c[0];memcpy(gc,c+1,16*86);w_[p++]=rs^ts;w_[p++]=mul(rs,rs)^ts;K ee=one,e[6][27],es[6]={};for(K r:{r1,r2,r3,rg})ee=mul(ee,one^r^mul(r,r));
 for(int s=0;s<6;s++)for(int i=0;i<27;i++)es[s]^=e[s][i]=mul(mul(mul(val3(r1,i%3),val3(r2,i/3%3)),val3(r3,i/9)),mul(val3(rs,s%2),val3(rg,s/2)));
 K k[5][7];for(int i=0;i<35;i++)k[i/7][i%7]=mul(mul(top[i/2],XP[64*(i&1)]),i>13?ch:one);VK Wa(1600);for(int i=0;i<1600;i++){int l=i/64;Wa[i]=mul(XP[i%64],k[l/5][l%5]^(l%5==1?k[l/5][2]:zero));}VK U=vLT(Wa);
 for(int s=0;s<6;s++)for(int z=0;z<64;z++)if(RC[12+2*s]>>z&1)cs^=mul(mul(ee,es[s]),U[z]);
 K S=ee,tr[8];for(int q=0;q<nTR;q++)tr[q]=lau(TRD[q]),S=mul(S,vpw(tr[q],TRD[q]-1));K a=ms[NM];fsv_kept(st,&a,16,c,1);rd++;if(!(S[0]|S[1]))return 5;K iv=vinv(S),rho=c[0];sc(iv);cs^=mul(rho,a);
 VK wA(1,rho),wB(1,mul(iv,a));for(int q=0;q<nTR;q++){int R=TRD[q];VK s,t;for(size_t i=0;i<wA.size();i++)for(int j=0;j<R;j++)s.push_back(mul(wA[i],vpw(tr[q],j))),t.push_back(mul(wB[i],vpw(tr[q],R-1-j)));wA=s;wB=t;}if(wA.size()!=3072)return 6;
 int G=1;for(int q=0;q<nMR;q++)G*=MRD[q];if(G!=48)return 6;VK g(128*G,zero),W(cPAD+NM+1+64,zero),of(cMU,zero);auto ix=[](int j,int z){return (z/8*48+j)*8+z%8;};
 for(int y=0;y<5;y++)for(int z=0;z<64;z++){K*u=&U[320*y+z],*w=&Wa[320*y+z];int i=ix(3*y,z);for(int t=0;t<5;t++)w[64*t]=u[64*t]^u[64*((t+3)%5)];w[64]^=wA[i];w[192]^=wA[i+8];w[0]^=wA[i+16]^mul(wB[i],u[256]);w[128]^=mul(wB[i],u[0])^mul(wB[i+8],u[64]);w[256]^=mul(wB[i+8],u[128])^mul(wB[i+16],u[192]);
  K b[7]={};for(int t=0;t<4;t++)b[TA_[t]]^=mul(XP[z],wA[ix(15+4*y+t,z)]);for(int q=0;q<7;q++)for(int j=0;j<7;j++){if(LINE[q]>>j&1)b[j]^=mul(k[y][q],XP[z]);for(int t=0;t<4;t++)if(TBm[t][q]>>j&1)b[j]^=mul(k[y][q],wB[ix(15+4*y+t,z)]);}for(int j=0;j<7;j++)g[128*14+64*(j<5?5*y+j:21+2*y+j)+z]=b[j];}
 U=vLT(Wa);std::copy(U.begin(),U.end(),g.begin()+128);VK al(256);for(int i=0;i<256;i++)al[i]=mul(gc[54+i%16],gc[70+i/16]);std::vector<Eq> E;relV(x,gc[52],al.data(),E);
 auto add=[&](const Fm&f,K m){for(auto&t:f)(t.first<0?cs:t.first<4000?g[4096+t.first]:W[t.first-4000])^=mul(m,t.second);};
 // test hook: off is -1 except in tests.h, which switches off one constraint to show that it is the one that stops a cheat
 for(int n=0;n<640;n++){K l=n==off?zero:mul(gc[n%32],n/32==12?mul(gc[45],gc[53]):gc[32+n/32]);int i=ix(35+n/64,n%64);add(E[n].L,l);add(E[n].A,wA[i]);add(E[n].B,mul(mul(l,ee),wB[i]));}
 VK tc(1,one);K F=one;for(int q=0;q<nMR;q++){int R=MRD[q];K r=lau(R);F=mul(F,vpw(r,R-1));G/=R;VK s,t(128*G,zero);for(K u:tc)for(int j=0;j<R;j++)s.push_back(mul(u,vpw(r,j)));tc=s;for(int j=0;j<R;j++){K u=vpw(r,R-1-j);for(int i=0;i<128*G;i++)t[i]^=mul(u,g[128*G*j+i]);}g=t;}if(p!=NM)return 6;
 fsv_long(st,sv,128,16+rd++,c,129);auto ph=[&](K e){K a=zero;for(int u=0;u<128;u++)if(e[u/64]>>(u%64)&1)a^=c[u];return a;};
 for(int i=0;i<27;i++){for(int q=0;q<13;q++){K t=mul(tc[1+q],e[0][i]);if(q<10&&mp[i][q]>=0)of[mp[i][q]]^=t;else if(q<11)cs^=mul(ph(t),q==10?tg(dom(i)):pubc(x,i,q));for(int s=1;s<6;s++)of[SC(s,q,i)]^=mul(tc[1+q],e[s][i]);}
  for(int s=0;s<6;s++)for(int q=0;q<18;q++)if(s<5||q<5||q==13||q==14)of[SC(s+1,q,i)]^=mul(tc[14+q],e[s][i]);}for(int s=0;s<6;s++)cs^=mul(ph(mul(tc[14],es[s])),tg(RC[13+2*s]));
 for(int i=0;i<16;i++)of[cAUX+i]=tc[32+i];for(int i=0;i<cMU;i++)W[i]=mul(W[i],F)^ph(of[i]);K v=cs;for(int i=0;i<NM;i++)W[cPAD+i]=w_[i],v^=mul(w_[i],ms[i]);W[cPAD+NM]=mul(wA[376],F);
 for(int u=0;u<128;u++){K t=zero;for(int i=0;i<128;i++)if(sv[u][i/64]>>(i%64)&1)t^=g[i];v^=mul(t,XP[u])^mul(c[u],sv[u]);W[cMU+u]=c[u];}return lcv_open(lc,st,W.data(),c+128,&v);}
