// slh_dsa.h: SLH-DSA-SHA2-128f Verify (FIPS 205, pure), SHA-256 (FIPS 180-4)
static u32 K2[64],I2[8];
static void s2init(){int n=0;for(u32 p=2;n<64;p++){bool q=1;for(u32 d=2;d*d<=p;d++)q&=p%d>0;if(!q)continue;typedef unsigned __int128 X;for(int r=2;r<4;r++){u64 x=0;for(int b=36;b--;){u64 y=x|1ull<<b;X v=(X)y*y;if(r==3)v*=y;if(v<=(X)p<<32*r)x=y;}if(r==3)K2[n]=x;else if(n<8)I2[n]=x;}n++;}}
static void s2b(u32*h,const u8*p){u32 w[64],v[8];auto r=[](u32 x,int n){return x>>n|x<<(32-n);};for(int i=0;i<16;i++)w[i]=__builtin_bswap32(LE(p+4*i,4));for(int i=16;i<64;i++)w[i]=w[i-16]+(r(w[i-15],7)^r(w[i-15],18)^w[i-15]>>3)+w[i-7]+(r(w[i-2],17)^r(w[i-2],19)^w[i-2]>>10);memcpy(v,h,32);
#pragma GCC unroll 64
 for(int i=0;i<64;i++){u32&a=v[-i&7],&b=v[(1-i)&7],&c=v[(2-i)&7],&d=v[(3-i)&7],&e=v[(4-i)&7],&f=v[(5-i)&7],&g=v[(6-i)&7],&k=v[(7-i)&7];k+=(r(e,6)^r(e,11)^r(e,25))+((e&f)^(~e&g))+K2[i]+w[i];d+=k;k+=(r(a,2)^r(a,13)^r(a,22))+((a&b)^(a&c)^(b&c));}for(int i=0;i<8;i++)h[i]+=v[i];}
static B sha(B d,const u32*iv=I2,u64 pre=0){u32 h[8];memcpy(h,iv,32);u64 n=__builtin_bswap64(8*(pre+d.size()));d+=(char)128;d.resize((d.size()+71)/64*64-8,0);d+=le(n,8);for(size_t i=0;i<d.size();i+=64)s2b(h,U(d)+i);for(auto&x:h)x=__builtin_bswap32(x);return B((char*)h,32);}
static bool slh(const B&pk,const B&ctx,const B&msg,const B&sig){if(sig.size()!=17088)return 0;B sd=pk.substr(0,16),R=sig.substr(0,16),x=R+sd+sha(R+pk+'\0'+(char)ctx.size()+ctx+msg),dg=sha(x+B(4,0))+sha(x+B(3,0)+'\1');u32 iv[8];memcpy(iv,I2,32);s2b(iv,U(zf(sd,64)));
 u64 tr=__builtin_bswap64(LE(&dg[25],8))<<1>>1;u32 lf=dg[33]&7,ly=0;size_t p=16;auto nx=[&]{p+=16;return sig.substr(p-16,16);};
 auto T=[&](int ty,u32 a,u32 b,u32 c,const B&m){return sha(B(1,ly)+le(__builtin_bswap64(tr),8)+(char)ty+le(__builtin_bswap32(a),4)+le(__builtin_bswap32(b),4)+le(__builtin_bswap32(c),4)+m,iv,64).substr(0,16);};
 auto climb=[&](int ty,u32 kp,B n,u32 i,int h){for(int k=1;k<=h;k++){B s=nx();n=T(ty,kp,k,i/2,i&1?s+n:n+s);i/=2;}return n;};
 B rs;for(u32 i=0;i<33;i++){u32 o=6*i,j=64*i+((((u8)dg[o/8]<<8|(u8)dg[o/8+1])>>(10-o%8))&63);B n=T(3,lf,0,j,nx());rs+=climb(3,lf,n,j,6);}B n=T(4,lf,0,0,rs);
 for(;ly<22;ly++){u32 d[35],cs=0;for(int i=0;i<32;i++)cs+=15-(d[i]=(u8)n[i/2]>>(i&1?0:4)&15);for(int i=0;i<3;i++)d[32+i]=cs>>(8-4*i)&15;B c;for(u32 i=0;i<35;i++){B y=nx();for(u32 j=d[i];j<15;j++)y=T(0,lf,i,j,y);c+=y;}n=climb(2,0,T(1,lf,0,0,c),lf,3);lf=tr&7;tr>>=3;}
 return n==pk.substr(16);}
