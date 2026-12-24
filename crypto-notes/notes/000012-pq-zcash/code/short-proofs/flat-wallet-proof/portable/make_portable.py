# make_portable.py dst : writes the three-tree prover and checker for AVX2 or SSE4.2 with PCLMUL (no AVX-512, GFNI, VPCLMUL); test builds give the same bytes. Then bash dst/build.sh
import sys,os,re,glob,shutil
D=sys.argv[1]+'/'; H=os.path.dirname(os.path.abspath(__file__))+'/../'; S=[H+'three-trees/',H+'../../shared/flat-proof/',H+'../../shared/binary-kernels/']; L=S[1]+'portable/'
os.makedirs(D,exist_ok=True)
for x in S+[L]:
    for f in glob.glob(glob.escape(x)+'*.h'): shutil.copy(f,D)
open(D+'hashes.cpp','w').write(open(L+'keccak_lanes.cpp').read()+open(L+'blake3_lanes.cpp').read())
def cut(s,a,b,new):
    i=s.index(a); j=s.index(b,i); return s[:i]+new+s[j:]
def ed(s,l):
    for a,b in l:
        assert a in s,a[:60]; s=s.replace(a,b)
    return s
rd=lambda f:open(next(x+f for x in S if os.path.exists(x+f))).read().replace('V M[4]','V M[8]').replace('={ZE,ZE,ZE}','={}')
assert 'V M[4]' in open(S[0]+'prover.cpp').read() and '={ZE,ZE,ZE}' in open(S[0]+'prover_rounds.h').read(),'rd'
def wr(f,s): open(D+f,'w').write(s)
s=rd('field.h')
s=cut(s,'AI V vm(','#define VL(','AI V vm(V a,V b){V r;Q4 r.q[k]=fm(a.q[k],b.q[k]);return r;}AI V vs(V a){V r;Q4 r.q[k]=fs(a.q[k]);return r;}AI F vh(V a){return a.q[0]^a.q[1]^a.q[2]^a.q[3];}\n#define C1 _mm_clmulepi64_si128\nAI F rd1(F l,F h,F m){const F p={0x87,0x87};m^=C1(h,p,1);return l^_mm_slli_si128(m,8)^C1(h^_mm_srli_si128(m,8),p,0);}\n')
s=cut(s,'static F fdot(','// GF(256)','static F fdot(const F*a,const F*b,int n){F l=F0,h=l,m=l;for(int i=0;i<n;i++){F x=_mm_loadu_si128(a+i),y=_mm_loadu_si128(b+i);l^=C1(x,y,0);h^=C1(x,y,0x11);m^=C1(x,y,1)^C1(x,y,0x10);}return rd1(l,h,m);}\n')
s=cut(s,'static int lm_inv(','// Keccak scalar','static int lm_inv(const F*col,F*s){F a[128];for(int k=0;k<128;k++)a[k]=col[k],s[k]=uf((u128)1<<k);for(int b=0;b<128;b++){int p=b;while(p<128&&!(a[p][b/64]>>b%64&1))p++;if(p==128)return 0;F t=a[p],u=s[p];a[p]=a[b];s[p]=s[b];for(int k=0;k<128;k++){ll m=-(a[k][b/64]>>b%64&1);a[k]^=t&m;s[k]^=u&m;}a[b]=t;s[b]=u;}return 1;}\n')
s=cut(s,'static void kp(','static double now','#define kp8(s,n) kq8(s)\n')
s=ed(s,[('return fred(fx(l,_mm_slli_si128(m,8)),fx(h,_mm_srli_si128(m,8)));}','const F p={0x87,0x87};m^=_mm_clmulepi64_si128(h,p,1);return l^_mm_slli_si128(m,8)^_mm_clmulepi64_si128(h^_mm_srli_si128(m,8),p,0);}')])
wr('field.h',s)
s=rd('field8.h')
s=cut(s,'AI void mac(','AI E et(',r'''AI void mac(Ac*c,const E&a,const E&b){Q4{F p=a.l.q[k],q=a.h.q[k],r=b.l.q[k],s=b.h.q[k],x=p^q,y=r^s;c->l0.q[k]^=C1(p,r,0);c->l1.q[k]^=C1(p,r,0x11);c->h0.q[k]^=C1(q,s,0);c->h1.q[k]^=C1(q,s,0x11);c->m0.q[k]^=C1(x,y,0);c->m1.q[k]^=C1(x,y,0x11);}}
AI void rd2(F&l,F&h,F a,F b,F c,F d,F e,F f){const F p={0x87,0x87};e^=a^c^C1(c,p,1);f^=b^d^C1(d,p,1);F u=_mm_unpacklo_epi64(c,d)^_mm_unpackhi_epi64(e,f);a^=C1(u,p,0);b^=C1(u,p,1);l=_mm_unpacklo_epi64(a,b);h=_mm_unpackhi_epi64(a,b)^_mm_unpacklo_epi64(e,f);}
AI E red(const Ac&c){E r;Q4 rd2(r.l.q[k],r.h.q[k],c.l0.q[k],c.l1.q[k],c.h0.q[k],c.h1.q[k],c.m0.q[k],c.m1.q[k]);return r;}
AI E em(const E&a,const E&b){E o;Q4{F p=a.l.q[k],q=a.h.q[k],r=b.l.q[k],s=b.h.q[k],x=p^q,y=r^s;rd2(o.l.q[k],o.h.q[k],C1(p,r,0),C1(p,r,0x11),C1(q,s,0),C1(q,s,0x11),C1(x,y,0),C1(x,y,0x11));}return o;}
''')
s=cut(s,'typedef struct{V l,h,m;}A3;','AI F eg(',r'''struct A3{F l,h,m;};AI void mc3(A3*c,const E&a,const E&b){Q4{F p=a.l.q[k],q=a.h.q[k],r=b.l.q[k],s=b.h.q[k],x=p^q,y=r^s;c->l^=C1(p,r,0)^C1(p,r,0x11);c->h^=C1(q,s,0)^C1(q,s,0x11);c->m^=C1(x,y,0)^C1(x,y,0x11);}}AI F rd3(A3 c){return rd1(c.l,c.h,c.m^c.l^c.h);}
''')
s=cut(s,'#define RS(s)','static void eqt','')
wr('field8.h',s)
wr('keccak8.h','static V Z1[4];AI void kl8(const V*a,const V*b,const V*c,const V*d,const V*e,V t,V*o){const V*p[6]={a,b,c,d,e,&t};kl8_(p,o);}AI void kd8(V*s){kl8(s,s+4,s+8,s+12,s+16,s[20],s);}AI int kn8(const V*s,V n,V m,int k,V*o){return kn8_(s,&n,m[0],k,o);}\n')
wr('keccak_search.h',r'''#pragma once
struct N4{F t[32][16];};static void n4m(F*t,const F*c,int n){for(;n--;t+=16,c+=4){t[0]=F0;U_ for(int i=1;i<16;i++)t[i]=t[i&i-1]^c[__builtin_ctz(i)];}}AI F n4(const N4&m,F a){u64 x=a[0],y=a[1];F r=F0,s=r;U_ for(int i=0;i<16;i++)r^=m.t[i][x>>4*i&15],s^=m.t[16+i][y>>4*i&15];return r^s;} // PUBLIC arguments only
static N4 FQ_[6];static void fq_init(){F c[128];for(int i=0;i<128;i++)c[i]=uf((u128)1<<i);for(int k=0,n=0;k<6;k++){for(;n<3<<k;n++)for(int i=0;i<128;i++)c[i]=fs(c[i]);n4m(*FQ_[k].t,c,32);}}static F fq(F a,int k){return n4(FQ_[k],a);}
'''+rd('keccak_search.h')[rd('keccak_search.h').index('static F fqn('):])
s=rd('kernels.h'); a=s[s.index('// rows (P, Q)'):s.index('// GF(2^16) products')]
s=cut(s,'AI V rd(','static F dot','AI V rd(V l,V h,V m){V r;Q4 r.q[k]=rd1(l.q[k],h.q[k],m.q[k]);return r;}\n')
s=s[:s.index('AI void m8(')]+a+'#include "table_kernels.h"\n'
s=cut(s,'static void axpy(','static void eql(','static void axpy(F*o,F c,const F*a,int n){F u=fm(c,F{0,1}),x=_mm_unpacklo_epi64(c,u),y=_mm_unpackhi_epi64(c,u),p={0x87,0x87};for(int i=0;i<n;i++){F t=_mm_loadu_si128(a+i),h=C1(t,y,0)^C1(t,y,0x11);o[i]^=C1(t,x,0)^C1(t,x,0x11)^_mm_slli_si128(h,8)^C1(h,p,1);}}\n')
wr('kernels.h',s)
s=rd('public_rounds.h')
s=cut(s,'AI void w3(','AI E esw(','AI void w3(A3&c,const E3&a,const E3&b){Q4 c.l^=C1(a.l.q[k],b.l.q[k],0)^C1(a.l.q[k],b.l.q[k],0x11),c.h^=C1(a.h.q[k],b.h.q[k],0)^C1(a.h.q[k],b.h.q[k],0x11),c.m^=C1(a.m.q[k],b.m.q[k],0)^C1(a.m.q[k],b.m.q[k],0x11);}AI V r4(A3*a){return{rd3(a[0]),rd3(a[1]),rd3(a[2]),rd3(a[3])};}\n')
s=cut(s,'AI E f2e(','static F hz_','AI E f2e(const F*p){E r;Q4 r.l.q[k]=_mm_unpacklo_epi64(p[2*k],p[2*k+1]),r.h.q[k]=_mm_unpackhi_epi64(p[2*k],p[2*k+1]);return r;}static void hp_init(){fq_init();}\n')
s=cut(s,'A3 p[4]={};for(int b=0;b<nb;b+=2){E3 u=','VS(c[s]+g,','A3 p[4];for(int k=0;k<4;k++){F a[3]={},*u=(F*)(U+s*nb),*q=(F*)Z[k];for(int b=0;b<nb;b+=2,u+=24,q+=24)U_ for(int i=0;i<12;i++){F x=u[i]^q[12+i],y=u[12+i]^q[i];a[i/4]^=C1(x,y,0)^C1(x,y,0x11);}p[k]={a[0],a[1],a[2]};}')
s=cut(s,' V ka=','for(int s=0;s<32;s++){F u=F1;',' ')
s=cut(s,'V x=_mm512_castsi256_si512(*(__m256i_u*)','mc3(&p,r=ex(r','F y[8];for(int i=0;i<8;i++)y[i]=i%4?fm(y[i&4],uf(KA[i%4])):c[s][2*o+i/4];E r=f2e(y);if(o<na){for(int i=0;i<8;i++)y[i]=sv(psy(col[s],8*o+i));E q=f2e(y);')
s=ed(s,[('Z[','Zt[')])
wr('public_rounds.h',s)
s=rd('codec.cpp')
s=cut(s,'static void k1(u64*x){','static void tw_init','static void k1(u64*x){memcpy(x+25,x,200);kp(x+25,24);}static F TC[128];static N4 TWM;\n')
s=ed(s,[('m32(TWM,iv);','n4m(*TWM.t,iv,32);')])
s=cut(s,' for(int i=0;i<128;i++)q[i]=uf((K)1<<i);for(int n=0;n<128;n++){if(n%8==0)m32','\n','}')
s=cut(s,'int dc_N8(','static int dc_B(','')
s=cut(s,'for(int i=0;i<MU/8;i++)a[0]=epb(',' u8*p=r+DC.d[1];','memset(bt,0,2048);for(int i=0;i<MU;i++){F t=n4(TWM,tb[i]);for(int e=0;e<128;e++)bt[e][i/32]|=(t[e/64]>>e%64&1)<<i%32;}for(int i=0;i<RD;i++)Ap[i]=n4(TWM,Ap[i]);for(int n=0;n<128;n++)ep(wn+n/8,n%8,fm(fqn(an[n],n),tn[n]));\n')
s=cut(s,'  for(int y=0;y<32;y++){V u[8];','}'*('B1_' in s)+'for(int i=RD;i<NS;i++){t=dt(','  for(int s=s0;s<tq&&s<s0+8;s++){static N4 M;F c[128];for(int e=0;e<128;e++)c[e]=eg(z+e,s-s0);n4m(*M.t,c,32);for(int i=0;i<2*MW;i++)ep(CC[s]+i/8,i%8,n4(M,Ap[i]));}')
wr('codec.cpp',s)
s=rd('check.cpp')
s=ed(s,[('struct Mp{V m[32];','struct Mp{F m[512];'),('(u64)az[i]<<32|np<<16|nx;','(u64)az[i]<<32|np<<16|nx;if(!w.t)key[i]|=w.map<<16;'),('return cl[x]<cl[y];','return cl[x]<cl[y]||cl[x]==cl[y]&&key[x]>>16<key[y]>>16;'),('key[o[b]]==key[o[a]]','key[o[b]]==key[o[a]]%65536'),('key[o[j]]>>8]','key[o[j]]>>8&255]'),(',pk=_mm512_setr_epi64(0x3830282018100800,0x7870686058504840,0,0,0,0,0,0)','')])
s=cut(s,'V px,idr=','for(int m=0;m<nm;m++)','')
s=cut(s,'MP[m].m[2*k]=AF(','}}}','n4m(MP[m].m+32*k,(F*)&G.mp[128*m+8*y],2);')
s=cut(s,'{__m256i x[25];u64*p=L','\n','{u64 x[25],*p=L+50*o->d;for(int l=0;l<25;l++)x[l]=p[2*l];kp(x,24);for(int l=0;l<25;l++)p[2*l+1]=x[l];}')
s=cut(s,'V x=_mm512_broadcast_i32x4(a),l=ZE,h=ZE;','}y|=a&k1;w[*q++]=a;}break;','u8 x[16];memcpy(x,&a,16);a=F0;for(u32 i=0;i<nx-1;i++){u32 t=x[m->by[i]];a^=m->m[32*i+t%16]^m->m[32*i+16+t/16];}')
s=cut(s,'for(;n--;q+=4){V l=ZE','return q;}','for(;n--;q+=8*np+4*nx+4)U_ for(int u=0;u<4;u++){F l=F0,h=l,m=l;const S*p=q+u;for(u32 i=np;i--;p+=8){F x=w[*p],y=w[p[4]];l^=C1(x,y,0);h^=C1(x,y,0x11);m^=C1(x,y,1)^C1(x,y,0x10);}l=rd1(l,h,m);for(u32 i=nx;i--;p+=4)l^=w[*p];z.q[0]|=l&k.q[0];w[*p]=l;}')
s=cut(s,'{V l=ZE,h=ZE,m=ZE;for(u32 i=np/4;i--;)MAC','for(u32 i=nx;i--;)a^=w[*q++];','{F a=F0,h=a,m=a;for(u32 i=np/4;i--;q+=8)U_ for(int u=0;u<4;u++){F x=w[q[u]],y=w[q[u+4]];a^=C1(x,y,0);h^=C1(x,y,0x11);m^=C1(x,y,1)^C1(x,y,0x10);}a=rd1(a,h,m);')
wr('check.cpp',s)
s=rd('prover.cpp')
s=ed(s,[('#define fsn fqn\n',''),('u64 GB_[32][16]','F GB_[8][16][32]')])
s=ed(s,[('int z=kn8(t,t[TL]+c+_mm512_setr_epi64(0,1,2,3,4,5,6,7),k,255,s);for(;z&&g>63;z&=z-1){','int z=0;for(int m=255,y;!z&&m&&(y=z=kn8(t,t[TL]+c+I8_,k,m,s));m&=-2<<31-__builtin_clz(y))for(;z&&g>63;z&=z-1){')]) # kn8 stops at the first group with a hit
s=cut(s,'AI void bit8(','AI void pl2e(','')
s=cut(s,'template<int n>AI E apl(','#define TBL(','\n')
s=cut(s,'V y[4];U_ for(int q=0;q<4;q++)y[q]=PB(AF(IDT','#define S32',r'''if(l0==l1)return;if(!d)d=TBL(t,l0,eo,ck)+193*i;U_ for(int q=0;q<32/Z;q++){YU y=(YU)TY(((Yu*)x)[q],BY(_mm_set_epi64x(0x08090a0b0c0d0e0f,0x0001020304050607)));U_ for(int u=0;u<2;u++){
#ifdef __AVX2__
((u32*)d)[q/2*4+q%2+2*u]=_mm256_movemask_epi8((Y)(y<<7-l0-4*u));
#else
((u16*)d)[q/4*8+q%4+4*u]=_mm_movemask_epi8((Y)(y<<7-l0-4*u));
#endif
}}}
''')
a=s.index(' V lf=w[JLF]'); b=s.index(' if(l==3)for(int j=0;j<75;j++){W[j*65]'); t=s[a:b]
t=ed(re.sub(r'\bV\b','Y',t),[('vx3(','y3('),('S64(','Y64('),('S32(','Y32('),('ZE','Y{}'),('em4(','em4(h,'),('&t);w[3*hr+u]=PB(t);','w_+3*hr+u);'),('em4(h,Kk','if(l==3)em4(h,Kk'),(',z=Y{};',';'),('auto ad=[&](int j,Y p,Y r){','auto ad=[&](int j,Y p,Y r)__attribute__((always_inline)){'),('for(int k=0;k<2;k++){const u8*s','U_ for(int k=0;k<2;k++){const u8*s')])
s=s[:a]+' V b[2],z_=ZE,*w_=w;for(int h=0;h<8/Z;h++){struct{Yu*p;Yu&operator[](int j){return p[8/Z*j];}}w={(Yu*)w_+h},bo={(Yu*)b+h};Yu&z=*(Yu*)&z_;\n'+t+' bo[0]=b[0];bo[1]=b[1];}if(l==3)for(int j=0;j<42;j++)w[j]=PB(w[j]);\n'+s[b:]
s=ed(s,[('return _mm512_test_epi64_mask(z,z);}','return p_ts(z_,z_);}'),('AI void em4(V*x,','#define Y64(a) ((Y){}+(ll)(a))\n#define Y32(a) (Y)((YD){}+(unsigned)(a))\nAI void em4(int h,Y*x,'),('q<32/Z;q++){YU y=(YU)TY(((Yu*)x)[q]','q<4;q++){YU y=(YU)TY(x[q]'),('[q/2*4+q%2+2*u]','[q*4+h+2*u]'),('[q/4*8+q%4+4*u]','[q*8+h+4*u]')])
s=cut(s,'static void gmx(','static void shift(',r'''static void gmx(V*M,F t){u32 c=lm_ap(&CWI,t)[0];for(int i=0;i<32/Z*2;i++){Y a={};U_ for(int j=0;j<8;j++)a^=((Yu*)GB_[j][c>>4*j&15])[i];((Yu*)M)[i]=a;}} // M[out parity, crossed, in parity, nibble][lane]
AI V gmv(const V&x,const V*M){V r;
#ifdef __AVX2__
Yu*t=(Yu*)M,*p=(Yu*)&x;Y a=YUL(p[0],p[1]),b=YUH(p[0],p[1]),n[4]={NLO(a),NHI(a),NLO(b),NHI(b)},o[4];U_ for(int i=0;i<4;i++)o[i]=TY(t[4*i],n[0])^TY(t[4*i+1],n[1])^TY(t[4*i+2],n[2])^TY(t[4*i+3],n[3]);a=o[0]^_mm256_permute2x128_si256(o[1],o[1],1);b=o[2]^_mm256_permute2x128_si256(o[3],o[3],1);*(Yu*)&r=YUL(a,b);((Yu*)&r)[1]=YUH(a,b);return r;
#else
V y=spl(x);F*t=(F*)M;r=ZE;Q4{F a=NLO(y.q[k]),b=NHI(y.q[k]);U_ for(int i=0;i<4;i++)r.q[i^k%2]^=TY(t[8*i+k/2*4+k%2],a)^TY(t[8*i+k/2*4+k%2+2],b);}return spl(r);
#endif
}
template<int bf>static void gax(u64*o,const u64*a,u64*b,long n,const V*M){long i=0;for(;i+8<=n;i+=8){V y=gmv(*(V*)(b+i),M);U_ for(int u=0;u<8/Z;u++){Y t=((Yu*)&y)[u]^((Yu*)(a+i))[u];((Yu*)(o+i))[u]=t;if(bf)((Yu*)(b+i))[u]^=t;}}if(i<n){V x=ZE;memcpy(&x,b+i,32);x=gmv(x,M);for(int u=0;u<4;u++,i++){o[i]=a[i]^x[u];if(bf)b[i]^=o[i];}}}
''')
s=cut(s,'static u64*MT_;static void commit(){',' for(int h=9-(a4>4),u;',r'''static u64*MT_;static V*FB_;static long fbs;static void commit(){int nv=(MW+7)/8,nc=KE+63&~63,lb=6;while(1<<lb<KE&&lb<12)lb++;static u32 cur[64];memset(cur,-1,256);
_Pragma("omp parallel for schedule(dynamic,npts>>20?16:4)")
for(int H=0;H<npts/4096;H++){int th=omp_get_thread_num(),b=H<<12&65535;V*bf=FB_+fbs*th,*Mt=bf+4096*nv,*d=BUF+16640L*th,(*cv)[4]=(V(*)[4])(d+600);u64*Ms=MT_+2L*MW*th*nc;if(cur[th]!=H>>4){if(cur[th]==~0u)memcpy(Ms,MP,8L*MW*nc),cur[th]=0;if(cur[th]!=H>>4)shift(Ms,(cur[th]^H>>4)<<16);cur[th]=H>>4;for(int i=0;i<std::max(KE,1<<lb)*nv;i++){V x=i<KE*nv?VL(Ms+i/nv*MW+i%nv*8):ZE;if(i%nv*8+4==MW)x.q[2]=x.q[3]=F0;Mt[i]=spl(x);}}
  long r=nv*std::max(0,KE-4096);mad<1,0>(bf,Mt,Mt+4096*nv,r,N8(NT[0],b>>12));for(int x=0;x<4096&&lb>9;x+=1<<lb)memcpy(bf+x*nv+r,Mt+r,64*((nv<<lb)-r));for(int k=lb;k-->9;)for(int x=0;x<4096;x+=2<<k)mad<1,1>(bf+x*nv,bf+x*nv,bf+(x+(1<<k))*nv,nv<<k,N8(NT[0],b+x>>k));
  for(int G=8*H;G<8*H+8;G++,b+=512,bf+=512*nv){V tg=S64(G<<9)+p_sl(I8_,6);if(lb>9)ft(bf,nv,8,b,0);else for(int x=0;x<512;x+=1<<lb)memcpy(bf+x*nv,Mt,64*nv<<lb),ft(bf+x*nv,nv,lb-1,b+x,0);
  for(int i=0;i<64;i++){for(int e=0;e<8;e+=Z){const V*p[Z];for(int j=0;j<Z;j++)p[j]=bf+(i+64*(e+j))*nv;for(int k=0;k<nv;k++){Y y[8];tz(y,p,k);U_ for(int j=0;j<8;j++)*(Yu*)&d[8*k+j%2*4+(j&2)+j/4][e]=y[j];}}for(int j=0,w=0;w<MW;j++,w+=16){auto q=[&](int k){return w+k<MW?d+w+k:Z4;};if(!j)w=4;kl8(j?cv[i]:d,q(0),q(4),q(8),q(12),tg|S64(TAG(2,j+tid,i)),cv[i]);}}
  if(cs_)for(int i=0;i<64;i+=2){V s[25];salt(s,tg+i);cos8(cv[i],s,tg+i);cos8(cv[i+1],s+2*cs_,tg+(i+1));}
  for(int h=0,u;u=lv_(h),(h+=u)<7;)for(int i=0;i<64>>h;i++)nd8(cv[i],cv[i<<u],p_sr(tg,h)+i|S64(TAG(3,h+tid)),u);for(int w=0;w<32;w++)TR[6][32L*G+w]=cv[0][w%4][w/4];}}
''')
s=ed(s,[(' for(int h=9-(a4>4),u;u=lv_(h),(h+=u)<=dd+1;)',' for(int h=6,u;u=lv_(h),(h+=u)<=dd+1;)\n_Pragma("omp parallel for if(h<10)")\n')])
s=cut(s,'V M[130][4][4];int n=(KE+63)/64;',' // rows reduced','V M[8];for(int s=0;s<4;s++,t+=64*MW){F c[130]={F1};memcpy(t,MP,512*MW);for(int h=1;64*h<KE;h++)gmx(M,c[h]=fm(c[h&h-1],om((x[s]&~63)>>6+__builtin_ctz(h)))),gax<0>(t,t,MP+64L*h*MW,std::min(64,KE-64*h)*MW,M);}}')
s=cut(s,'static F TG[8193][2];','static void g_init(',r'''static LM GL;static void f16(V*a,const u64*p,long s,long o,int w,int n,int m){int k=0;while(1<<k<n)k++;memset(a,0,64*w<<k);for(int i=0;i<n*w;i++){V x=VL(p+i/w*s+o+i%w*8);if(o+i%w*8+4==s)x.q[2]=x.q[3]=F0;a[i]=spl(x);}mad<0,2>(a,a,a,n*w,N8(NT[1],8192));for(int i=1<<m;i-=1<<k;)memcpy(a+i*w,a,64*w<<k),ft(a+i*w,w,k-1,i,1);ft(a,w,k-1,0,1);}
static void prods(F*o,const u64*a,int na,const u64*b,int nb,long s,int m){F*c=(F*)HB[0];int nt=omp_get_max_threads();memset(c,0,16L*nt<<m);
_Pragma("omp parallel for schedule(dynamic)")
for(long i=0;i<s;i+=32){int t=omp_get_thread_num(),w=std::min(4L,(s-i+7)/8);V*x=FB_+fbs*t,*y=x+(4<<m);f16(x,a,s,i,w,na,m);f16(y,b,s,i,w,nb,m);for(int j=0;j<1<<m;j++){F r=F0;for(int u=0;u<w;u++,x++,y++){F e[2][4];U_ for(int v=0;v<2;v++){F*q=(v?y:x)->q,f=_mm_unpacklo_epi8(q[0],q[2]),g=_mm_unpacklo_epi8(q[1],q[3]),h=_mm_unpackhi_epi8(q[0],q[2]),l=_mm_unpackhi_epi8(q[1],q[3]);e[v][0]=_mm_unpacklo_epi16(f,g);e[v][1]=_mm_unpackhi_epi16(f,g);e[v][2]=_mm_unpacklo_epi16(h,l);e[v][3]=_mm_unpackhi_epi16(h,l);}Q4{F f=_mm_unpacklo_epi16(e[0][k],F0),g=_mm_unpacklo_epi16(e[1][k],F0),h=_mm_unpackhi_epi16(e[0][k],F0),l=_mm_unpackhi_epi16(e[1][k],F0);r^=C1(f,g,0)^C1(f,g,0x11)^C1(h,l,0)^C1(h,l,0x11);}}c[(t<<m)+j]^=r;}}
 for(int j=0;j<1<<m;j++){for(int t=1;t<nt;t++)c[j]^=c[(t<<m)+j];o[j]=lm_ap(&GL,c[j]);}}
''')
s=cut(s,'for(int b=0;b<14;b++){u8 c[4][8];','for(int i=0;i<128;i++)q[i]=i<32?g[i]','mknt(NT[1],[&](int b,int k){return(u16)lm_ap(&l,b<13?fm(CB[b],g[k]):CB[k])[0];});')
s=cut(s,'static void e2f(','#include "public_rounds.h"','')
wr('prover.cpp',s)
s=rd('prover_rounds.h')
s=cut(s,'if(q.rep&&kb>1){for(int y=0;y<1<<kb;y+=4){__m256i','for(int y=0;y<(q.rep?1<<kb:1);y++){F a[3]','')
s=cut(s,'for(int o=0;o<nO;o++){for(int g=0;g<MW;g+=4){V a[16]','}cy_init(sw);','for(int o=0;o<nO;o++){V*x=BUF;E e[2][128];for(int g=0;g<MW;g++)x[g]=PB(p_ga(255,ix,MP+o*8*MW+g));ws<0,4>(e[0],x,MW/4,4,1,4,MC[0],0);ws<4,4>(e[1],x,MW/4,4,1,4,MC[0],0);for(int g=0;g<4*MW;g++)FV[(g/32<<mm)+8*o+g%8].q[g/8%4]=eg(e[g/8%2]+g/16,g%8);}')
s=ed(s,[('GP=(V*)big(1<<20)','GP=(V*)big(4<<20)'),('f[i]=_mm512_maskz_mov_epi64(15,f[i])','f[i].q[2]=f[i].q[3]=F0'),('_mm512_zextsi128_si512(fm(gm[j],yj[j]))','V{fm(gm[j],yj[j])}')])
s=ed(s,[('MC[2][64]','MC[2][256]'),('MC[u/4]+u%4*16','MC[u/4]+u%4*64'),('Mc[47*16]','Mc[47*64]'),('MA+16*k','MA+64*k'),('Mc+16*k,MA+16*ACH[k],1024','Mc+64*k,MA+64*ACH[k],4096'),('MW_+16*k','MW_+64*k'),('MA+448','MA+1792'),('MW_+704','MW_+2816'),('MF[128]','MF[512]'),('big(65536);MW_=(V*)big(1024*NWD);','big(1<<18);MW_=(V*)big(4096*NWD);FB_=(V*)big(64*(fbs=std::max(8<<mm,12288*(MW+7>>3))+3)*omp_get_max_threads());'),
('u64 M[16]__attribute__((aligned(64)));','F M[32];'),('m8r(M,P+i),bit8(a,VL(WI+i),M);','mkn(M,P+i,2),bitn(a,WI+i,1,M);'),('for(int y=0;y<8;y++)m8(ee+8*y,MA+2*y,MA+2*y+1);','mkm(MA,ee);'),('U_ for(int i=0;i<4;i++)S[i]=apl<8>((u64*)(t+i),MA);','ws(S,t,4,1,1,1,MA,0);'),
('for(int i=0;i<NP_;i+=8)m8r(M+2*i,Ap+i);','mkn((F*)M,Ap,NP_/4);'),('for(int i=0;i<NP_;i+=8)bit8(x,VL(WI+a*NP_+i),M+2*i);','bitn(x,WI+a*NP_,NP_/8,(F*)M);'),('for(int y=0;y<16;y++)m8(qo+8*y,MA+2*y,MA+2*y+1);','mkn((F*)MA,qo,32);'),('for(int i=0;8*i<RD;i++){E u=apl<16>((u64*)(t+i),MA);','ws(t,&t->l,(RD+7)/8,2,1,2,MA,0);for(int i=0;8*i<RD;i++){E u=t[i];')])
s,n=re.subn(r'fsn\((?!pad|qo)','fqn(',s); assert n,'fsn' # tables only on public values
s=cut(s,'for(int c=0;c<32;c++)for(int j=0;j<16;j++){u8 z[8];','for(int i=0;i<128;i++)q[i]=uf(km(TH[i%64]','for(int c=0;c<32;c++){F iv[128];for(int k=0;k<32;k++)q[k]=lm_ap(&CWI,uf(km(BS[c],BS[k])));mkn(iv,q,8);for(int i=0;i<32;i++)GB_[c/4][1<<c%4][i]=iv[32*(i%2*2+i/4%2)+i/2%2*16+(i%2^i/8%2)*2+i/16];}for(int i=0;i<4096;i++){int t=i/32%16;if(t&t-1)GB_[i/512][t][i%32]=GB_[i/512][t&t-1][i%32]^GB_[i/512][t&-t][i%32];}')
a=s.index('V y[2][16];'); b=s.index('E q[81];ws(q,GP'); t=s[a:b]
t=ed(t,[('V y[2][16];','for(int h=0;h<8/Z;h++){Y y[2][16];'),('vx3(*s,s[3088],s[6176]^s[9264]):t>5?*s^s[6176]:t%3>1?*s^s[3088]:*s','L(0)^L(3088)^L(6176)^L(9264):t>5?L(0)^L(6176):t%3>1?L(0)^L(3088):L(0)'),('V a[9]','Y a[9]'),('V*s=y[','Y*s=y['),('vx3(','y3('),('GP[ip[9*c+i]*47+k]=a[i]&b[i];}','((Yu*)(GP+ip[9*c+i]*47+k))[h]=a[i]&b[i];}}')])
s=s[:a]+'\n#define L(o) ((Yu*)(s+o))[h]\n'+t+'\n#undef L\n'+s[b:]
wr('prover_rounds.h',s)
wr('second_table.h',ed(rd('second_table.h'),[('fsn(','fqn(')]))
wr('build.sh',r'''# build.sh a|s [-DHOOKS] : a = AVX2 + BMI2 + PCLMUL, s = SSE4.2 + PCLMUL -> prover_$1$2, check_$1
cd $(dirname $0); [ $1 = a ] && A="-march=x86-64-v3 -mpclmul -DKL=4" || A="-march=x86-64-v2 -mpclmul -DKL=2"; F="-std=gnu++17 -fpermissive -O2 $A -fno-strict-aliasing -fno-tree-vectorize -w -DTH_HI=0xda7b3ea2b391b469ull -DTH_LO=0x8187d87b4f75eff8ull"
ID=0; [ "$2" = -DHOOKS ] || ID=$( (cat *.h *.cpp ; echo $F $2; g++ --version) | sha256sum | sed 's/\(.\{16\}\)\(.\{16\}\)\(.\{16\}\)\(.\{16\}\).*/0x\1,0x\2,0x\3,0x\4/')
g++ $F -O3 -c hashes.cpp -o hashes_$1.o; g++ $F -include vector_layer.h -fopenmp -DCODEID=$ID $2 -DCKLIB check.cpp codec.cpp prover.cpp hashes_$1.o -o prover_$1$2 & g++ $F -include vector_layer.h check.cpp codec.cpp hashes_$1.o -o check_$1; wait
''')
