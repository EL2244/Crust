// transforms.h: table-driven transforms on pairs
static BM TW[32768]; // TW[x>>1]=bm(WB[x]), x even
AI void f16(V*r,const V*m){UN for(int i=0;i<8;i++){r[i]=vx(r[i],GA(r[i+8],m[0]));r[i+8]=vx(r[i+8],r[i]);} UN for(int k=2;k>=0;k--)UN for(int h=0;h<(8>>k);h++)UN for(int i=0;i<(1<<k);i++){V&x=r[(h<<(k+1))+i],&y=r[(h<<(k+1))+i+(1<<k)]; x=vx(x,GA(y,m[(8>>k)-1+h])); y=vx(y,x);}}
template<int Z> AI void i16(V*r,const V*m){UN for(int k=0;k<4;k++)UN for(int h=0;h<(8>>k);h++)UN for(int i=0;i<(1<<k);i++){V&x=r[(h<<(k+1))+i],&y=r[(h<<(k+1))+i+(1<<k)]; y=vx(y,x); if(!Z||h)x=vx(x,GA(y,m[(8>>k)-1+h]));}}
AI void tw16(V*m,int q){UN for(int k=3;k>=0;k--)UN for(int h=0;h<(8>>k);h++)m[(8>>k)-1+h]=_mm512_set1_epi64(TW[(q>>(k+1))+h].a);}
// layers 6..3 of a 128-point transform on pairs (G8 twiddles, base<2048); PRE: first fold coefficients 128..128+8*PRE-1
template<int PRE> NI void up16(const V*R c,V*R t,int base){V m[15]; tw16(m,base>>3); u64 p=MM[WB[base>>7]]; for(int i=0;i<16;i++){V r[16]; UN for(int j=0;j<16;j++)r[j]=j<PRE?vx(c[i+16*j],af(c[256+i+16*j],p)):c[i+16*j]; f16(r,m); UN for(int j=0;j<16;j++)t[i+16*j]=r[j];}}
template<int Z> NI void iup16(V*R c,int base){V m[15]; tw16(m,base>>3); for(int i=0;i<16;i++){V r[16]; UN for(int j=0;j<16;j++)r[j]=c[i+16*j]; i16<Z>(r,m); UN for(int j=0;j<16;j++)c[i+16*j]=r[j];}}
// radix 8 on pairs; layers k<NBL use B twiddles
template<int NBL,int INV> AI void r8(V*r,int q){UN for(int kk=0;kk<3;kk++){int k=INV?kk:2-kk; UN for(int h=0;h<(4>>k);h++){const BM&m=TW[(q>>(k+1))+h]; UN for(int i=0;i<(1<<k);i++){V*x=r+2*((h<<(k+1))+i),*y=x+(2<<k);
   if(INV)y[0]=vx(y[0],x[0]),y[1]=vx(y[1],x[1]); if(k<NBL)bma(y[0],y[1],m,x[0],x[1]); else x[0]=vx(x[0],af(y[0],m.a)),x[1]=vx(x[1],af(y[1],m.a)); if(!INV)y[0]=vx(y[0],x[0]),y[1]=vx(y[1],x[1]);}}}}
template<int NBL,int NT> NI void lo8(const V*R t,V*R o,long so,int base,int n){for(int j=0;j<n;j++,t+=16,o+=8*so){V r[16]; UN for(int i=0;i<16;i++)r[i]=t[i]; r8<NBL,0>(r,base+8*j); UN for(int i=0;i<16;i++){V*d=o+(i>>1)*so+(i&1); if(NT)_mm512_stream_si512(d,r[i]); else *d=r[i];}}}
template<int NBL> NI void ilo8(const V*v,long si,V*c,int base){for(int j=0;j<16;j++,c+=16,v+=8*si){V r[16]; UN for(int i=0;i<16;i++)r[i]=v[(i>>1)*si+(i&1)]; r8<NBL,1>(r,base+8*j); UN for(int i=0;i<16;i++)c[i]=r[i];}}
template<int NBL> NI void mid8(const V*R s,V*R t,int base){for(int i=0;i<16;i+=2){V r[16]; UN for(int j=0;j<16;j++)r[j]=s[i+16*(j>>1)+(j&1)]; r8<NBL,0>(r,base>>3); UN for(int j=0;j<16;j++)t[i+16*(j>>1)+(j&1)]=r[j];}} // layers 5..3 of 64 points
template<int NT> AI void lo8x(const V*t,V*o,long so,int base,int n){if(base<256)lo8<0,NT>(t,o,so,base,n); else if(base<512)lo8<1,NT>(t,o,so,base,n); else if(base<1024)lo8<2,NT>(t,o,so,base,n); else lo8<3,NT>(t,o,so,base,n);}
AI void mid8x(const V*s,V*t,int base){if(base<2048)mid8<0>(s,t,base); else if(base<4096)mid8<1>(s,t,base); else if(base<8192)mid8<2>(s,t,base); else mid8<3>(s,t,base);}
template<int PRE=0,int NT=0> AI void pn128(const V*c,V*o,long so,int base){V t[256]; up16<PRE>(c,t,base); lo8x<NT>(t,o,so,base,16);}
static void pi128(const V*v,long si,V*c,int base){if(base<256)ilo8<0>(v,si,c,base); else ilo8<1>(v,si,c,base); if(base)iup16<0>(c,base); else iup16<1>(c,0);}
NI void lay2(V*x,int n,int k,int base){for(int s=0;s<n;s+=2<<k){BM m=TW[(base+s)>>(k+1)]; V*a=x+2*s,*b=a+(2<<k); for(int z=0;z<2<<k;z+=2){V l=a[z],h=a[z+1],p=b[z],q=b[z+1]; bma(p,q,m,l,h); a[z]=l;a[z+1]=h; b[z]=vx(p,l); b[z+1]=vx(q,h);}}}
// nc <= 2^(m+1) coefficients at the 2^m points from base
static void gnt(const V*c,int nc,int m,V*t,int base){int N=1<<m; BM w=bm(WB[base>>m]); for(int i=0;i<2*N;i+=2){V l=c[i],h=c[i+1]; if(i<2*(nc-N))bma(c[2*N+i],c[2*N+i+1],w,l,h); t[i]=l;t[i+1]=h;} for(int k=m-1;k>5;k--)lay2(t,N,k,base); for(int i=0;i<N;i+=64){V u[128]; mid8x(t+2*i,u,base+i); lo8x<0>(u,t+2*i,2,base+i,8);}}
AI K kb16(K y,u16 t){u8 a=t,b=t>>8; return kx(_mm_gf2p8mul_epi8(y,_mm_set1_epi16(a|(a^GM[B0][b])<<8)),_mm_gf2p8mul_epi8(_mm_or_si128(_mm_slli_epi16(y,8),_mm_srli_epi16(y,8)),_mm_set1_epi8(b)));}
static void knb(K*a,int m,int base,int inv){for(int j=0;j<m;j++){int k=inv?j:m-1-j; for(int s=0;s<(1<<m);s+=2<<k){u16 t=WB[(base+s)>>k]; for(int i=s;i<s+(1<<k);i++){K&x=a[i],&y=a[i+(1<<k)]; if(inv)y=kx(y,x); x=kx(x,kb16(y,t)); if(!inv)y=kx(y,x);}}}}
