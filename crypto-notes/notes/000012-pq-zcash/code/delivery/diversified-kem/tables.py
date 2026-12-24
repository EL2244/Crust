# sampler tables, constants of the products (bin/tables.h) and the distances of the samplers from their ideal laws
import mpmath as mp, os, math
mp.mp.prec=700
def tab(V,n1,n2):
    rho=lambda i: mp.exp(-mp.mpf(i*i)/(2*V))
    M=40*int(V**.5)+50
    Z=1+2*mp.fsum(rho(i) for i in range(1,M))
    p=[(1 if i==0 else 2)*rho(i)/Z for i in range(M)]
    a=[int(mp.floor(p[i]*2**31)) if i<n1 else 0 for i in range(M)]
    C1=[sum(a[:i+1]) for i in range(n1)]; pe=1-mp.mpf(C1[-1])/2**31
    r=[(p[i]-mp.mpf(a[i])/2**31)/pe for i in range(M)]
    C2=[];s=mp.mpf(0)
    for i in range(n2): s+=r[i]; C2.append(int(mp.ceil(s*2**189)))
    got=[mp.mpf(x-y)/2**189 for x,y in zip(C2+[2**189],[0]+C2)]+[0]*(M-n2-1)
    sd=mp.fsum(abs(got[i]-r[i]) for i in range(M))/2
    return C1,C2,pe,sd,p,a
def products():
    # Each constant is a word of four residues. A multiplier w is stored as w 2^16, centered, beside w 2^16 / p mod 2^16.
    ps=(7681,10753,11777,12289); P=math.prod(ps); c16=lambda x:(x+2**15)%2**16-2**15; cen=lambda x,p:(x+p//2)%p-p//2
    psi=[next(r for r in (pow(g,(p-1)//512,p) for g in range(2,p)) if pow(r,256,p)==p-1) for p in ps]
    brv=lambda k:int(format(k,'08b')[::-1],2)
    F=[[cen(pow(r,brv(k),p)*2**16,p) for r,p in zip(psi,ps)] for k in range(256)]; F[0]=[cen(2**32,p) for p in ps]
    I=[[cen(pow(r,-brv(k),p)*2**16,p) for r,p in zip(psi,ps)] for k in range(256)]
    c=[2**16*pow(256*(P//p),-1,p) for p in ps] # the last level also divides by 256 and by P/p, and undoes the 2^-16 of the products
    I[0]=[cen(x*2**16,p) for x,p in zip(c,ps)]; I[1]=[cen(x*w,p) for x,w,p in zip(c,I[1],ps)]
    RV=[round(2**15/p) for p in ps]; CW=[round(2**27/p) for p in ps]; lo=[c16(P//p) for p in ps]; hi=[c16((P//p-l)>>16) for p,l in zip(ps,lo)]
    row=lambda r:'{%s}'%','.join(map(str,r)); o=''
    for nm,T in ('F',F),('G',I):
        o+='static const int16_t %sW[256][4] AL={%s};\n'%(nm,','.join(map(row,T)))
        o+='static const int16_t %sV[256][4] AL={%s};\n'%(nm,','.join(row([c16(w*pow(p,-1,2**16)) for w,p in zip(r,ps)]) for r in T))
    for nm,r in ('PR',ps),('PV',[c16(pow(p,-1,2**16)) for p in ps]),('RV',RV),('CW',CW),('CL',lo),('CH',hi): o+='static const int16_t %s[4] AL=%s;\n'%(nm,row(r))
    o+='#define P32 %du\n'%(P%2**32)
    assert P>2**53
    return o
if __name__=='__main__':
    lg=lambda x: float(mp.log(x,2)); o=''; tot={}
    for nm,V,n1,n2,ls in(('N',16,32,68,(1024,)),('W',2048,256,769,(4096,5120))):
        C1,C2,pe,sd,p,a=tab(V,n1,n2)
        o+='static const int32_t %s1[%d] AL={%s};\n'%(nm,n1,','.join(map(str,C1)))
        o+='static const int64_t %s2[%d][3] AL={%s};\n'%(nm,n2,','.join('{%d,%d,%d}'%((x-1)>>126,(x-1)>>63&(2**63-1),(x-1)&(2**63-1)) for x in C2))
        for l in ls:
            lam=l*pe; ov=lam**17/mp.factorial(17); tot[l]=ov+lam*sd
            print('V',V,'l',l,'last a>0',max(i for i in range(n1) if a[i]),'lg pe %.2f lg residual SD %.2f overflow %.1f table+cut %.2f total %.2f lg(p0+pe) %.4f'%(lg(pe),lg(sd),lg(ov),lg(lam*sd),lg(tot[l]),lg(p[0]+pe)))
    # chain: x + 16 y, x var V, y var U: relative ripple eps = 2 sum exp(-2 pi^2 w k^2), 1/w = 256/V + 1/U; SD <= eps/(1-eps)
    V=mp.mpf(2048);U=V;e=0
    for _ in range(3):
        w=1/(256/V+1/U); ep=2*mp.fsum(mp.exp(-2*mp.pi**2*w*k*k) for k in range(1,5)); e+=ep/(1-ep); U=V+256*U; print('w %.4f lg eps %.2f'%(w,lg(ep)))
    print('Ve',int(U),'lg sd %.4f'%(lg(U)/2),'chain SD a value %.2f'%lg(e))
    print('key %.2f address %.2f coins %.2f'%(lg(tot[1024]),lg(tot[4096]+1024*e),lg(tot[1024]+tot[5120]+1280*e)))
    o+=products()
    os.chdir(os.path.dirname(os.path.abspath(__file__)));os.makedirs('bin',exist_ok=True);open('bin/tables.h','w').write(o)
