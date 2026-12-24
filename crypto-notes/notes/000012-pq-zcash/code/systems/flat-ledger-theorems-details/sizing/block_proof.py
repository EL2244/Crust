#!/usr/bin/env python3
# Size model of the block proof under a budget of coding work. The unit costs (ms) are assumed inputs.
# usage: block_proof.py shapes | leaves | one KB calls nodes E n lam nodebytes rounds
# shapes applies the model to a different proof, that of the note masked-wallet-aggregation; leaves sizes the block proof of S2 over several wallet proofs.
# The sizes by list length that S2 and S4 quote are in block_sizes.out.
# Decoding bounds: U = unique decoding, P = the cube-root bound, O = the levels of masked-wallet-aggregation (values sent at out-of-domain points, then polynomial multipliers).
import math,sys
from functools import lru_cache
lg=math.log2; Q=128
def col(cb): return cb*0.245e-6+27e-6*(math.ceil(cb/88)+1)   # ms a column: coding + BLAKE2b calls
HG=30e-6     # ms a grinding try
LAY=2.7e-3   # ms a 12-round call, plain layers
def sib(t,N):
    lv=[];w=N
    while w>1: lv.append(w); w/=2
    lv.append(1); tc=[x*(1-(1-1/x)**t) if x>1 else 1 for x in lv]
    return sum(2*tc[i+1]-tc[i] for i in range(len(tc)-1)),tc[0]
def LC(a,b): return (math.lgamma(a+1)-math.lgamma(b+1)-math.lgamma(a-b+1))/math.log(2)
def lst(N,k,A): return 1 if 2*A>=N+k else N*(A-k+1)/(A*A-N*(k-1))
def opts(reg,k,N,R,lam,lvl0):
    # yields (A/N, fold ground bits, extra words)
    o=[]
    if reg=='U':   # after 2020/654: n bad coins for any number of rows, and two sumcheck roots
        a=(N+k)/2/N; o.append((a,max(0,math.ceil(lg(N+2)+lam-Q)),0))
    if reg=='P':   # cube-root radius: dimension 2, interleaved code; two sumcheck roots a listed table
        r=(k-1)/N
        for e in (1,2,3,4,5,6,7,8):
            eta=r/2**e; s=r+eta
            if s>=.9: continue
            a=s**(1/3); E=N*(1-s**.5)/eta+2/(eta*(a-s**.5))+2*lst(N,k,a*N)
            o.append((a,max(0,math.ceil(lg(E)+lam-Q)),0 if lvl0 else 1))
    if reg=='O':   # agreement just above the Johnson bound; the factors 1.011 and 1.15 are assumed inputs of this size model
        for gf in range(11,22):
            a=math.sqrt(k/N)*1.011+R*1.15/2**gf
            if a<.9: o.append((a,max(0,gf+lam-Q),((R+3)+(3 if lvl0 else 0))*(R+1)))
    return o
def lev(reg,k,N,R,cb,lam,nb,lvl0):
    out=[]
    for a,gf,w in opts(reg,k,N,R,lam,lvl0):
        if gf>24: continue
        for gq in range(10,26):
            t=math.ceil((lam-gq+.01)/-lg(a)); s,u=sib(t,N)
            out.append((N*col(cb)+HG*(2**gq+(R+(reg=='O'))*2**gf), u*cb+nb*(s+1)+16*(w+2*R)+R*(gf//8+1)+4,(R,round(N/k,1),t,gf,gq)))
    return par(out)
@lru_cache(None)
def sp(k,n,fb,gq,lam,nb):
    best=None
    for rh in range(2,120):
        lo=k+3*rh-2; f=lambda a: rh*(fb-128)+LC(n,k+2*rh-1)-LC(a-rh,k+rh-1)<=-lam+8
        hi=min(12*k,n-1)
        if lo>hi or not f(hi): continue
        while lo<hi:
            m=(lo+hi)//2
            if f(m): hi=m
            else: lo=m+1
        t=math.ceil((lam-gq)/-lg((lo-1)/n)+1e-4); s,u=sib(t,n); c=16*(2*k+rh-1)+u*(16<<fb)+nb*(s+1)+32*fb
        if not best or c<best[0]: best=(c,t,rh)
    return best
def par(l):
    l.sort(key=lambda x:(x[0],x[1])); o=[]
    for x in l:
        if not o or x[1]<o[-1][1]-60: o.append(x)
    return o
@lru_cache(None)
def up(reg,m,dep,lam,nb):
    o=[(0,16*m,(('clear',m),))] if m<=4096 else []
    if m<256 or dep==0: return o
    for fb in (3,4,5):
        k=-(-m>>fb)
        for r in (4,8,16,32,64,128,256,512,1024,2048):
            N=k*r
            if N>2**25: continue
            if reg=='O' and 24<=k<=700 and r>=64:
                for gq in (12,16,18,20):
                    b=sp(k,N,fb,gq,lam,nb)
                    if b: o.append((N*col(16<<fb)+HG*2**gq,b[0],(('seeded',fb,r,b[1],b[2],k),)))
            u=up(reg,k,dep-1,lam,nb)
            for x in lev(reg,k,N,fb,16<<fb,lam,nb,0):
                for y in u: o.append((x[0]+y[0],x[1]+y[1],(x[2],)+y[2]))
        o=par(o)
    return o
def rnd(k): e=max(0,k.bit_length()-5); return (-(-k>>e))<<e
def commit(reg,tb,lam,nb,mask=0):
    out=[]
    for R in (6,7,8,9):
        cb=4<<R; k=rnd(-(-tb//cb)+(4096 if mask else 0)); u=up(reg,k,4,lam,nb)
        for r in (1.5,2,3,4,5,6,8,10,12,16,20,24,32,48,64,96,128):
            N=int(k*r)
            if N>2**26: continue
            for x in lev(reg,k,N,R+mask,cb+16*mask,lam,nb,1):
                for y in u: out.append((x[0]+y[0],x[1]+y[1],(x[2],)+y[2]))
    return par(out)
def front(n,calls,E,rounds=12,stages=(),nonce=0):
    nb=math.ceil(lg(n)); cb=math.ceil(lg(calls)); pb=math.ceil(lg(calls*25))
    w=rounds*(2*(nb+cb)+21)+sum(2*nb+2*math.ceil(lg(e+1))+1 for e in (E,)+stages)+2*cb+1+2*(pb+6)+32
    return 16*w+nonce*w//2+32
def table(calls,nodes): return 200*(calls-nodes)+128*nodes
if __name__=='__main__':
    if sys.argv[1]=='shapes':
        # four formats of the proof in masked-wallet-aggregation (1,433 hash calls of 24 rounds, round error 2^-132): n, levels (R,N/1024,k,t), last r0
        F=[(16,[(8,1280,10752,33),(4,896,672,22),(4,160,42,10)],6),(128,[(8,1536,61440,48),(4,640,3840,31),(5,128,120,12)],13),(1024,[(8,6144,466944,59),(4,2048,29184,37),(4,896,1824,25),(4,224,114,11)],14),(4096,[(8,20480,1859584,63),(4,8192,116224,36),(4,3584,7264,25),(5,768,227,10)],29)]
        for n,L,r0 in F:
            b=front(n,1433,1625,24,(3405,6452,5932,2565),1)-32
            for i,(R,N,k,t) in enumerate(L):
                cb=528 if i==0 else 16<<R; x,u=sib(t,N*1024); b+=u*cb+32*(x+1)+32*R+3*R+4
                b+=16*(2*k+r0) if i==len(L)-1 else 16*(R+1)*(14 if i==0 else R+3)
            print('masked-wallet-aggregation, slots',n,'KB %.1f'%(b/1e3))
        r=commit('O',1024*229872,132,32,1); f=front(1024,1433,1625,24,(3405,6452,5932,2565),1)
        print('masked-wallet-aggregation, search on the same table, 132 bits, masked, KB by budget a slot:',[(b,round((f+[y for y in r if y[0]<=b*1024][-1][1])/1e3)) for b in (1,2,2.8,4)])
    else:
        # leaf: body KB, calls, node calls, entries E
        def row(kb,c,nd,E,n,lam,nb,rd=12,sh=0):
            tb=table(c,nd)*n; f=front(n,c,int(E),rd,(4000,4000)); s='lam %d node %d rounds %d body %d calls %d table %d KB n %d front %.1f layers %.1f ms |'%(lam,nb,rd,kb,c,tb/n/1e3,n,f/1e3,c*LAY*rd/12)
            for reg in 'OPU':
                r=commit(reg,tb,lam,nb); s+=' '+reg+':'
                for m in (.25,.5,1):   # coding budget = m x (12-round layer time) + 0.3 s a proof
                    x=[y for y in r if y[0]<=m*c*LAY*n+300]
                    s+=' %d'%round((f+x[-1][1])/1e3) if x else ' -'
                    if m==.5 and x and sh: s+=str(x[-1][2]).replace(' ','')
            print(s,flush=True)
        if sys.argv[1]=='one': row(*map(int,sys.argv[2:10]),sh=1)
        if sys.argv[1]=='leaves':
            # leaves of ML-DSA-44, -65 at K = 128, 512, of ML-DSA-87 at 128, 256, 512 and of SLH-DSA at 256, as signer_prices.py gives them; six rounds (128 paths of 9 nodes, 127 above), then seven (8 of 10, 28 of 11); 50 entries a call assumed
            for l in [(423,3940,1279),(624,5382,1279),(441,4079,1279),(642,5521,1279),(442,4089,1279),(509,4612,1279),(643,5531,1279),(706,6013,1279),(156,1389,388),(271,2246,388),(167,1471,388),(281,2327,388),(168,1481,388),(206,1778,388),(283,2337,388),(324,2615,388)]:
                for n in (128,1024): row(*l,50*l[1],n,116,32)
            row(706,6013,1279,300e3,8192,116,32)
