#!/usr/bin/env python3
"""flat_neon.py DIR : in the sources that shared/tower-kernels/portable/port.py wrote for AVX2, puts NEON kernels in place of the hottest loops."""
import re, sys
if len(sys.argv) != 2: sys.exit("usage: flat_neon.py DIR")
def edit(name, *pairs):
    path = sys.argv[1] + "/" + name; s = open(path).read()
    for a, b in pairs:
        s, n = re.subn(a, lambda m: b, s); assert n, (name, a)
    open(path, "w").write(s)
edit("field.h", (r"template<int n=5> AI void kp8\(V\*A\).*", '#include "keccak4.h"\ntemplate<int n=5> AI void kp8(V*A){keccak4_12(&A->a,&A->a,25); keccak4_12(&A->b,&A->b,25);}'))
edit("blake3.h", (r"AI void b3c16\(.*", 'extern "C" void b3_half(V*,const V*,const V*,const V*,u32,u32),b3_full(V*,const V*,const V*,const V*,u32,u32);\n'
     'AI void b3c16(const V*cv,const V*m,V ctr,u32 len,u32 fl,V*out,V*hi){V t[2]={ctr,ctr^ctr},o[16]; if(!hi)return b3_half(out,cv,m,t,len,fl); b3_full(o,cv,m,t,len,fl); memcpy(out,o,512); memcpy(hi,o+8,512);}'))
# kernels that act lane by lane run on one register's share of a vector at a time, so that they do not spill
edit("bytes.h", (r"AI V nhi\(V a\)\{[^}]*\}", "AI K nhi(K a){return (K)vshrq_n_u8((uint8x16_t)a,4);} AI V nhi(V a){return{_mm256_set_m128i(nhi(neon_high(a.a)),nhi(NEON_LO(a.a))),_mm256_set_m128i(nhi(neon_high(a.b)),nhi(NEON_LO(a.b)))};}\n"
     "AI K vx(K a,K b){return a^b;} AI K vx3(K a,K b,K c){return a^b^c;} AI K af(K a,u64 m){return _mm_shuffle_epi8(*(K*)(NT_+m),a&_mm_set1_epi8(15))^_mm_shuffle_epi8(*(K*)(NT_+m+16),nhi(a));}"))
edit("transforms.h", (r"AI void f16\(V\*r", "template<class W> AI void f16(W*r"), (r"V&x=r", "auto&x=r"))
edit("field.h", (r"AI void bma\(V xl,V xh,const BM&m,V&l,V&h\)", "template<class W> AI void bma(W xl,W xh,const BM&m,W&l,W&h)"))
edit("kernels.h", (r"template<int NBL,int TP> AI void q8\(V\*r", "template<int NBL,int TP,class W> AI void q8(W*r"), (r"V\*x=r\+2\*", "W*x=r+2*"),
     (r"NI void p8\(.*", "NI void p8(const V*s,V*d,int k,int q){long st=2L<<k; for(long i=0;i<st;i+=2)for(int u=0;u<4;u++){K r[16]; UN for(int j=0;j<16;j++)r[j]=((K*)(s+i+st*(j>>1)+(j&1)))[u]; q8<NBL,TP>(r,q); UN for(int j=0;j<16;j++)((K*)(d+i+st*(j>>1)+(j&1)))[u]=r[j];}}"),
     (r"NI void l8\(.*", "NI void l8(const V*s,V*d,int q,int n){for(int i=0;i<n;i++,s+=16,d+=16,q+=8)for(int u=0;u<4;u++){K r[16]; UN for(int j=0;j<16;j++)r[j]=((K*)(s+j))[u]; q8<NBL,TP>(r,q); UN for(int j=0;j<16;j++)((K*)(d+j))[u]=r[j];}}"))
edit("commit.h", (r"AI void top\(.*", "NI void top(const V*RS c,const T31&w,int h,V*RS o){for(int u=0;u<4;u++){K r[16]; const K*p=(K*)c+u; UN for(int j=0;j<16;j++)r[j]=j<10?vx(p[4*j],GA(p[64+4*j],w.t)):p[4*j]; "
     "if(h)UN for(int j=0;j<10;j++)r[j]=vx(r[j],p[64+4*j]); f16(r,h?w.b:w.a); UN for(int j=0;j<16;j++)((K*)(o+j))[u]=r[j];}}"))
