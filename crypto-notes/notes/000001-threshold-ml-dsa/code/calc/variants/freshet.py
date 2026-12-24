# Freshet: rows, bytes and work. The count of the preparation is held against the rows of benchmarks/designs/freshet.md,
# which are typed in.
# Run: python3 code/calc/run.py variants/freshet.py
from math import comb, ceil, log, log2, sqrt, pi
from scipy.optimize import minimize_scalar
from scipy.special import log_ndtr
import importlib, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "margins"))
_margins, _model = (importlib.import_module(m) for m in ("_margins", "_model"))   # the shared modules of the folder margins
Q, SIG, EK, EL, TAU, ENTRY = 8380417, 3309, 1568, 26, 49, 774
pk = lambda n: (23*n+7)//8
def budget(L, bits=168):
    slack = log(128) + bits*log(2)
    return 1 + minimize_scalar(lambda u: (slack - L*log(1-TAU*u))/u, method="bounded", bounds=(1e-9, 1/TAU-1e-12), options={"xatol":1e-13}).fun
def row(N, L, b, s1=90.5, s2=40.5):
    f=(N-1)//3; D=f+1; B=budget(L)
    y2=ceil(sqrt(ceil(B)/(1/7.5**2-1/s2**2)+4)); y1min=sqrt(B/(1/26**2-1/s1**2)+4)
    hid=sqrt(D*(y2**2+TAU*s2**2+(Q/2**b)**2/12))
    y1=8000; assert y1>=max(y1min,6692) and y2>=1183
    ztot=sqrt(D*(y1**2+TAU*s1**2)); zfail=(log(2560)+log_ndtr(-(524092-2)/ztot))/log(2)
    smooth=1536*(23-log2(sqrt(2*pi)*y2))-1280*log2(sqrt(2*pi)*y1)   # log2 of the mean dual mass
    return dict(B=ceil(B),y1=round(y1),y2=round(y2),hidden=round(hid),zfail=round(zfail),smooth=round(smooth))
def prep(N, Ls, keys, b, k, locks, xi=48, xs=15, R=10, drop=None):
    """Bytes per view by section 6 of specs/freshet-bytes.md. drop: one term to leave out, as a control."""
    f=(N-1)//3; D=f+1; kept=ceil(Ls*D/N); nl=kept+xi; kl=keys*(1+xs)
    has=lambda term: 0 if drop==term else 1
    xv=256*ceil(5/k)
    per_nonce = xv+17; per_key = xv+34
    join=(N-1)*EK+64+SIG
    header=128+64*N+48*N*has("roots")+pk((R+6)*(f+1)+R*(f+k))
    front=header+2592+4627+64*kl
    vals=per_nonce*nl+per_key*kl+2*R+6+17+9*locks*Ls
    parcels=(N-1)*EK+(N-1-f)*pk(vals)
    deal=front+4416*kl+(192*b+48)*nl+parcels
    col=pk(9*locks*Ls)+32*has("stamps")
    rest=N+32*N+pk(N*(17*(xi+xs*keys*(1+has("openings")))+2))+32*N+pk(17*D*keys+17*N)+SIG
    sent=join+deal+f*col+rest     # a party of the base, which sends f columns
    recv=64*N+N+(N-1)*(64*N+EK+SIG)*has("request")+(N-1)*front+parcels+32+N+32*N+4416*keys+D+N+32*N+51*D*keys+ENTRY*Ls     # rounds 2 to 9, without columns
    lots=(N-1-f)*pk(per_nonce*nl)+(192*b+48)*nl
    store=pk(xv)+locks*EL*(N+1)+ENTRY
    return dict(sent=sent/Ls, mean=(recv+f/N*(N-1)*col)/Ls, outside=(recv+(N-1)*col)/Ls, lots=lots/Ls, locks=((N-1-f)*pk(9*locks*Ls)+f*col)/Ls, store=store), front
nu=lambda N: 3 if (N-1)//3==3 else min(5,(N-1)//3+1)
bits=lambda N: 13 if (N-1)//3<=8 else 14
MEASURED={4:(1024,4351,3892),10:(1024,6450,6720),25:(1024,9101,10727),37:(1024,12979,15617),64:(512,24310,30660),100:(256,45842,62585)}   # views; most bytes sent and received per view, rounded down
def missed(drop):   # the harness puts 4 bytes of length before each part of a message, and shows a party its own front too
    out=0
    for N,(L,s,r) in MEASURED.items():
        p,front=prep(N,L,1,bits(N),nu(N),4,drop=drop); out+=(int(p["sent"]+4*(2*N+3)/L)!=s)+(int(p["outside"]+(front+4*(3*N+1))/L)!=r)
    return out
assert missed(None)==0 and all(missed(x) for x in ("roots","openings","request","stamps"))
print("measured bytes per view that the count misses, of 12: %d | controls, with one term left out:"%missed(None),{x:missed(x) for x in ("roots","openings","request","stamps")})
STORED={4:3502,10:3390,25:4214,37:5462,64:8270,100:12014}   # the rows store-view; heads, keys and shares of keys add up to 11 bytes per view in the rows store
wrong=lambda locks: sum(prep(N,MEASURED[N][0],1,bits(N),nu(N),locks)[0]["store"]!=x for N,x in STORED.items())
assert wrong(4)==0 and wrong(3)==6
print("lengths of the record and the entry of a view in the code that the count misses, of 6: %d | control, with three polynomials of locks: %d"%(wrong(4),wrong(3)))
print("N f k L keys | B y1 y2 hidden zfail smooth | preparation sent by a party of the base, received in the mean and outside the base, of sent: lots, locks; stored record and entry of the table (kB per view) | sent (B)")
T={}
for N,L,keys in ((4,1024,1),(10,1024,1),(25,1024,1),(37,1024,1),(37,512,2),(64,512,2),(100,256,4),(100,512,2),(128,256,4)):
    f=(N-1)//3; k=nu(N); b=bits(N)
    r=row(N,L,b); p=prep(N,L*keys,keys,b,k,4)[0]
    print(N,f,k,L,keys,"|",*r.values(),"|"," ".join("%.1f"%(x/1e3) for x in p.values()),"| %.0f"%p["sent"]); T.setdefault(N,(k,p["sent"]))
print("N | notarize vote, finalize vote, notarization, finalization (B) | lists: vote, certificate | votes sent a view: ours with preparation, lists (kB) | all four messages to all: ours, lists (MB) | trials of the decoder")
for N,(k,p) in T.items():
    f=(N-1)//3; t=N-f; lock=16+EL*(f+1)+10*N
    nv=SIG+32+lock; fv=24+lock+pk(256*ceil(5/k)); lst=2+ceil(N/8)+SIG*t; nc=64+lst+EL*(f+1); fc=SIG+48   # 64 bytes for tab
    d=f+k-1; g=max(0,f-(t-d-1)); trials=comb(N,g)/comb(f,g)
    print(N,"|",nv,fv,nc,fc,"|",SIG,lst,"| %.0f %.0f"%(((nv+fv)*(N-1)+p)/1e3,2*SIG*(N-1)/1e3),"| %.2f %.2f"%(((nv+fv+nc+fc)*(N-1)+p)/1e6,2*(SIG+lst)*(N-1)/1e6),"| g=%d %.0f of %d"%(g,trials,comb(N,g)))
print("unpacked (k = 1):",[ (N, round(prep(N,1024,1 if N<100 else 4,bits(N),1,4)[0]["sent"]/1e3,1)) for N in (4,10,25,37,100)])
print("both locks with six polynomials:",[ (N, round(prep(N,1024,1 if N<100 else 4,bits(N),nu(N),12)[0]["sent"]/1e3,1)) for N in (4,10,25,37,100)])
F=9*log2(Q); print("field bits %.1f; multipliers %.1f; degree test at degree f, with a union over sets of f + 2, ten and 16 repeats, and 16 under adaptive corruption:"%(F,2*F),[(N,round(log2(comb(N-(N-1)//3,(N-1)//3+2))+10*log2(2/Q),1),round(log2(comb(N-(N-1)//3,(N-1)//3+2))+16*log2(2/Q),1),round(log2(comb(N-1,(N-1)//3+2))+16*log2(2/Q),1)) for N in (25,100,128)])
def passes(m,bad,s): return comb(m-bad,s)/comb(m,s)
for N in (4,10,25,37,100):
    f=(N-1)//3; kept=ceil(1024*(f+1)/N); m=kept+48
    once=max(k*passes(m,k,48) for k in range(1,kept+1)); ever=max(k*passes(m,k,48)/(1-passes(m,k,48)) for k in range(1,kept+1))
    print(N,"spoiled views in a session at most %.0f, in all %.0f"%(f*once,f*ever))

def sacrifice(N): p=prep(N,1024,1 if N<100 else 4,14,nu(N),4,xi=0)[0]; return p["sent"]+p["lots"]+pk(256*ceil(5/nu(N)))
print("sacrifice (two nonces dealt for each kept, bodies of 14 bits, no spare nonce lots, one opening of the sum):",[(N, round(sacrifice(N)/1e3,1)) for N in (4,10,25,37,100)])
mlwe,stmsis=(_margins.models()["core"].price(_model.STANDARD["ML-DSA-65"][part]) for part in ("mlwe","stmsis"))   # the column Core of the margins
for U,L in ((2**20,1024),(2**22,256)): print("keys 2^%d, L %d: MLWE term %.1f (%.1f with the factor L + 1), SelfTargetMSIS term %.1f bits (%.1f and %.1f for one key)"%(log2(U),L,mlwe-log2(U),mlwe-log2(U*(L+1)),stmsis-log2(U*(L+1)),mlwe,stmsis))

print("seeds chosen for one large coefficient of z (best of 2^24, about 5.3 deviations): share of spoiled views with no rotation; log2 with a rotation for each lot")
from math import erfc
for N in (25,37,100):
    f=(N-1)//3; D=f+1; tail=lambda x,s:0.5*erfc(x/s/sqrt(2))
    flat=sum(comb(f,j)*comb(N-f,D-j)/comb(N,D)*tail(524090-5.3*8000*j,8025*sqrt(D-j)) for j in range(f+1))
    # rotated: j of the f peaks meet at one place with one sign, by a union over places
    rot=sum(512*comb(f,j)*512.0**-j*tail(524090-5.3*8000*j,8025*sqrt(D)) for j in range(f+1))+2560*tail(524090,8025*sqrt(D))
    print(N,"%.3f"%flat,"%.0f"%log2(rot))
