# specialise.py (in the leaf's tree): V's record without the tables of tops (folded apart) and without idle work; the values are the same
import re,os
def ed(f,ps):
    s=open(f).read()
    for a,b in ps:
        assert s.count(a)==1,(f,a,s.count(a)); s=s.replace(a,b)
    open(f,'w').write(s)
ed('weights.h',[('for(int g=0;g<KS;g++)for(int f=PN_','for(int g=0;g<KS*!!PLM;g++)for(int f=PN_'),('for(int f=0;f<KS*!!FA;f++)nm=','for(int f=0;f<KS*!!FA*!VT;f++)nm='),('memset(MR,0,1024*nbt); n=0;','if(XV.empty()){for(auto&b:BU)XV.push_back(b.g); for(int g:OG_)XV.push_back(g); std::sort(XV.begin(),XV.end()); XV.resize(std::unique(XV.begin(),XV.end())-XV.begin());} if(PLM)memset(MR,0,1024*nbt); else for(int g:XV)MR[g]=K0; n=0;'),('static void mursv(','static std::vector<int> XV; static void mursv('),('if(r.ln.empty())return;','if(r.ln.empty()||kz(w))return;')])
ed('prover.cpp',[('if(VT)tops(c);','if(VT&&!VM_)tops(c);'),('K0); {int n=0; for(auto&G:XG)B1','K0); if(VT&&!PLM){int n=0; static K b[8192]; for(int g:XV)B1[n]=Lb[XG[g].i],b[n]=MR[g],B2[n++]=Lc[4*XG[g].h+XG[g].s]; kmul(B1,B2,B3,n); kmul(B3,b,B1,n); n=0; for(int g:XV)w[XG[g].pat]=kx(w[XG[g].pat],B1[n++]);}else{int n=0; for(auto&G:XG)B1'),
 ('rck(rw,1,KE);','if(!VM_)rck(rw,1,KE);'),
 ('for(auto&l:CI.L)if(l.fam!=DELF)w[l.pat]=kx(w[l.pat],sm(sm(c->de[l.cl][l.to],kpl(l.pl)),v[ROI[l.cl][l.i][l.s]]));','{int n=0; for(auto&l:CI.L)B1[n]=c->de[l.cl][l.to],B2[n++]=KP[l.pl]; kmul(B1,B2,B3,n); n=0; for(auto&l:CI.L)B1[n++]=v[ROI[l.cl][l.i][l.s]]; kmul(B1,B3,B2,n); n=0; for(auto&l:CI.L){if(l.fam!=DELF)w[l.pat]=kx(w[l.pat],B2[n]); n++;}}')])
ed('prover.cpp',[('int ok=derive(st,stub,&RE)&sane(st);','int ok=(VM_||derive(st,stub,&RE))&sane(st);'),('xall(r_[2],10,XA[2]); c5();','xall(r_[2],(NP3+63)/64,XA[2]); c5();')])
ed('field.h',[('AI void kms(const KV*a,K s,KV*o){KV t; kb(s,&t); km(a,&t,o);}','AI void kms(const KV*a,K s,KV*o){SE t; sex(s,&t); dots(a->p,0,&t,0,1,o->p);}')])
s=open('kernels.h').read(); i=s.index('static int theta('); j=s.index('NI void tha('); e=[l for l in open(os.path.dirname(os.path.abspath(__file__))+'/engine/gates.h').read().split('\n')]; k=[n for n,l in enumerate(e) if l.startswith('NI void lm_inv')][0]
b='\n'.join(e[k:k+5])
for x,y in (('NI void lm_inv(const K*col,K*inv){KV a[4]; aos2kv(col,a); aos2kv(col+64,a+2); a[1]=EP[0]; a[3]=EP[1];','static int theta(const KV*X){KV a[4]; K inv[128]; a[0]=X[0]; a[2]=X[1]; for(int p=0;p<32;p++)a[1+p/16*2].p[p%16]=p/16==p%16/8?_mm512_maskz_set1_epi64(1<<p%8,0x8040201008040201ULL):ZV;'),('p2(','_mm512_permutex2var_epi8('),('kv2aos(a,inv+64*h);}}','kv2aos(a,inv+64*h);} mats(inv,TM); return 1;} // theta is off GF(2^64)')): assert x in b,x; b=b.replace(x,y)
open('kernels.h','w').write(s[:i]+b+'\n'+s[j:])
s=open('products.h').read(); i=s.index('static void sex('); j=s.index('\n',i)
s=s[:i]+'''static V SX_[3][2],SB__[11]; static u64 SM_[3]; static void sx_init(){u8 t[64]; for(int s=0,w=1;s<3;s++,w*=3){u8 u[64]={}; memset(t,0,64); for(int h=0;h<2;h++)for(int i=0;i<(4>>s)*3*w;i++){int lo=i%w,d=i/w%3,hi=i/w/3,a=(2*hi+(d==1))*w+lo,b=a+w; t[32*h+i]=s?32*h+a:2*a+h; u[32*h+i]=s?32*h+b:2*b+h; if(d==2)SM_[s]|=1ULL<<(32*h+i);} SX_[s][0]=VL(t);SX_[s][1]=VL(u);} for(int i=0;i<11;i++){for(int b=0;b<64;b++){int j=8*i+b/8; t[b]=j/3+j%3*32;} SB__[i]=VL(t);}}
NI void sex(K s,SE*o){static_assert(sizeof(SE)==704,""); V x=_mm512_castsi128_si512(s),c=_mm512_set1_epi64(0x0102040810204080ULL); UN for(int i=0;i<3;i++)x=vx(_mm512_permutexvar_epi8(SX_[i][0],x),_mm512_maskz_permutexvar_epi8(SM_[i],SX_[i][1],x)); V m=vx(x,gm(_mm512_shuffle_i64x2(x,x,0x4e),VB0)); UN for(int i=0;i<11;i++)VS(o->m+8*i,GA(c,gm(_mm512_permutex2var_epi8(x,SB__[i],m),c)));}'''+s[j:]; open('products.h','w').write(s)
ed('field.h',[('static void f_init(){','static void f_init(){sx_init();')])
s,n=re.subn(r'struct[^;{]* SE\{u64 m\[81\]','struct alignas(64) SE{u64 m[88]',open('products.h').read()); assert n,'SE'; open('products.h','w').write(s)
ed('prover.cpp',[('for(size_t p=0;p<XQ.size();p++)padd(XQ[p],w[p],AL,0);','if(VM_){XWV=w.data(); for(int p:XM2)padd(XQ[p],w[p],AL,0);}else for(size_t p=0;p<XQ.size();p++)padd(XQ[p],w[p],AL,0);'),('static K RWX[8];','static K RWX[8],*XWV;')])
ed('prover.cpp',[('for(u32 f=s->e;f<KS;f++)ok&=','for(u32 f=s->e;f<KS*!VM_;f++)ok&=')])
