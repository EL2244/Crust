#!/usr/bin/env python3
# port.py SRC PORT: writes avx512bw/ and avx2/ from the GFNI sources in SRC and ..; PORT is the prover's portable/ folder with clmul_words.h and edits.py, as in systems/flat-ledger-theorems/payment-proof/portable. Covers the circuit of the SHAKE signer; proof bytes equal those of the GFNI build.
import os,re,sys,glob
S,L=sys.argv[1:3]; H=os.path.dirname(os.path.abspath(__file__))
ex=[1]
for i in range(14): x=ex[-1]*2; ex.append(x^19 if x>15 else x)
lg={v:i for i,v in enumerate(ex)}; m4=lambda a,b:ex[(lg[a]+lg[b])%15] if a and b else 0
def mt(a,b): p=m4(a&15,b&15); return p^m4(8,m4(a>>4,b>>4))|(p^m4(a&15^a>>4,b&15^b>>4))<<4
for g in range(2,256):
    P=[1]
    for i in range(8): P.append(mt(P[-1],g))
    if P[8]^P[4]^P[3]^P[1]^1==0: break
def ph(a):
    r=0
    for i in range(8):
        if a>>i&1: r^=P[i]
    return r
iv={ph(a):a for a in range(256)}; J=lambda l:','.join('(char)%d'%x for x in l)
T={'PSI':'0','GEN':'','CL':J(ph(i) for i in range(16)),'CH':J(ph(16*i) for i in range(16)),'E0':J([iv[17*e] for e in ex]+[0]),'E1':J([iv[m4(8,e)] for e in ex]+[0]),'E2':J([iv[16*e] for e in ex]+[0]),'IL':J(iv[i] for i in range(16)),'IH':J(iv[16*i] for i in range(16))}
for d in('avx512bw','avx2'):
    os.makedirs(d,exist_ok=True); F={os.path.basename(f):open(f).read() for f in glob.glob(H+'/../*.h')+glob.glob(H+'/../../flat-oracles/*.h')+glob.glob(S+'/*.h')+glob.glob(S+'/*.cpp') if not re.search('sha_|sha2',os.path.basename(f))}
    for f in glob.glob(H+'/*.h')+glob.glob(L+'/*.h'): F[os.path.basename(f)]=re.sub(r'@(\w+)@',lambda m:T[m.group(1)],open(f).read())
    def ed(f,*p):
        for a,b in p:
            F[f],n=re.subn(a,lambda m:m.expand(b) if '\\1' in b else b,F[f]); assert n,(f,a)
    ed('field.h',(r'AI V gm\(V a,V b\).*\nAI V af\(.*\n','#include "bytes.h"\n'),(r'gm\(a\[0\],_mm512_set1_epi8\(B0\)\)','gm(a[0],TB0{})'),(r'AI V t8\(V a\)\{.*','AI V t8(V a){return t8e(a);}'),(r'AI V l2p\(V a\)\{.*','AI V l2p(V a){return t8e(pt8(a));}'),(r'_mm512_permutexvar_epi8\(PT,','pt8('),(r'_mm512_permutexvar_epi8\(PA,','ppa('),(r'_mm512_permutexvar_epi8\(PB,','ppb('),
     (r'K t=_mm_set1_epi8\(WB\[\(base\+s\)>>k\]\);','u8 t=WB[(base+s)>>k];'),(r'_mm_gf2p8mul_epi8\(t,y\)','k8t(y,t)'),(r'static u64 mcols.*\n',''),(r'MM\[a\]=mcols\(c\);','ntab(NT_+32*a,c); MM[a]=32*a;'))
    ed('products.h',(r'#define GA.*','#define GA(x,m) af(x,_mm_cvtsi128_si64(_mm512_castsi512_si128(m)))'),(r'#define VB0.*','#define VB0 TB0{}'))
    ed('transforms.h',(r'AI K kb16\(.*','AI K kb16(K y,u16 t){u8 a=t,b=t>>8; K s=_mm_or_si128(_mm_slli_epi16(y,8),_mm_srli_epi16(y,8)); return b?kx(_mm_blendv_epi8(k8t(y,a),k8t(y,a^GM[B0][b]),_mm_set1_epi16(0xff00)),k8t(s,b)):k8t(y,a);}'))
    ed('kernels.h',(r'AI V rz\(.*','AI V rz(V a,int r){return rze(a,r&63);}'),(r'AI V bz\(.*','AI V bz(V a,int z){return bze(a,z);}'),(r'G2\[8\]=\{.*\}','G2[8]={32,64,128,256,512,1024,2048,4096}'),(r'AI K k8\(.*','AI K k8(K a,u8 t){return k8t(a,t);}'),
     (r'static void mats\(.*','static void mats(const K*b,u64(*M)[16]){if(M==TM)ntk=1,ntp=512; for(int i=0;i<2;i++){KV t; aos2kv(b+64*i,&t); for(int o=0;o<16;o++)for(int j=0;j<8;j++)M[o][8*i+j]=mcols((u8*)&t.p[o]+8*j);} ntk=0;}'))
    ed('commit.h',(r'AI void matv\(.*','AI void matv(V a,u64*m){for(int j=0;j<8;j++)m[j]=mcols((u8*)&a+8*j);}'),(r'_mm512_shldi_epi16\(w,w,8\)','bsw(w)'),(r'_mm512_permutex2var_epi64\(a,h\?QB:QA,b\)','qab(a,b,h)'))
    ed('wallet_oracle.h',(r'_mm512_permutex2var_epi32\(([^,]+),w&1\?hi:lo,([^;]+)\);',r'de4(\1,\2,w&1);'))
    ed('abi.h',(r'rounds_init\(\);','rounds_init(); ntk=0;'))
    for f in F:
        F[f]=re.sub(r'_mm512_permutex2var_epi8\(([^,]+),(IL|DE)([01]),([^()]+)\)',lambda m:'%s(%s,%s,%s)'%(m.group(2).lower(),m.group(1),m.group(4),m.group(3)),F[f])
    exec(open(H+'/kernels.py').read()); exec(open(L+'/edits.py').read())
    for f in F:
        if d=='avx2' and f!='avx2.h': F[f]=F[f].replace('<immintrin.h>','"avx2.h"').replace('_mm512_','z_')
        assert not re.search('gf2p8|var_epi8|shldi',F[f]),f
        if not os.path.exists(d+'/'+f) or open(d+'/'+f).read()!=F[f]: open(d+'/'+f,'w').write(F[f])
