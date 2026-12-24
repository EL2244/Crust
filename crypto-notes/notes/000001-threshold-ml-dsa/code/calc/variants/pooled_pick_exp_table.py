"""The table T of the exp kit (proofs/glaze-pooled-pick.md): 128 integers near 2^(40 - j/128) whose relative errors cancel under a normal window.

Run: python3 pooled_pick_exp_table.py   (a second)
Nearest plane on the smoothed errors, after a lattice reduction. Control: plain rounding must miss the bounds that the shaped table meets."""
from mpmath import mp, mpf, power, floor
import numpy as np
mp.prec=120
t=[power(2,40-mpf(j)/128) for j in range(128)]; base=[int(floor(x)) for x in t]; fr=np.array([float(x-b) for x,b in zip(t,base)]); sc=np.array([float(2**40/x) for x in t])
def win(s,off=0.):
    k=np.arange(-320,321); w=np.exp(-(k-off)**2/(2*s*s)); w/=w.sum(); W=np.zeros((128,128))
    for c in range(128): np.add.at(W[c],(c+k)%128,w)
    return W
B=np.vstack([win(7)*40,win(1.3)*1.0,np.eye(128)*0.05])*sc          # columns: one more unit at entry j
def lll(B,d=0.99):
    B=B.copy(); n=B.shape[1]; U=np.eye(n,dtype=np.int64); k=1
    Q,R=np.linalg.qr(B)
    while k<n:
        for j in range(k-1,-1,-1):
            m=int(round(R[j,k]/R[j,j]))
            if m: R[:,k]-=m*R[:,j]; U[:,k]-=m*U[:,j]
        if d*R[k-1,k-1]**2>R[k,k]**2+R[k-1,k]**2:
            R[:,[k-1,k]]=R[:,[k,k-1]]; U[:,[k-1,k]]=U[:,[k,k-1]]
            a,b=R[k-1,k-1],R[k,k-1]; r=np.hypot(a,b); G=np.array([[a,b],[-b,a]])/r; R[k-1:k+1,k-1:]=G@R[k-1:k+1,k-1:]; k=max(k-1,1)
        else: k+=1
    return U
U=lll(B); C=B@U; Q,R=np.linalg.qr(C); y=Q.T@(B@fr); z=np.zeros(128)
for i in range(127,-1,-1): z[i]=round((y[i]-R[i,i+1:]@z[i+1:])/R[i,i])
n=U@z.astype(np.int64)
for name,m in (("plain",np.round(fr)),("shaped",n)):
    e=(m-fr)*sc/2.**40
    print(name,"largest 2^%.1f;"%np.log2(abs(e).max()),"; ".join("window %.1f: 2^%.1f"%(s,np.log2(max(abs(win(s,o)@e).max() for o in (0,.25,.5,.75)))) for s in (1.3,1.8,7,9,13)))
e=(n-fr)*sc/2.**40
print("T - floor(2^(40 - j/128)):",*n)
plain=(np.round(fr)-fr)*sc/2.**40; worst=lambda x,s:max(abs(win(s,o)@x).max() for o in np.arange(0,1,.125))
ok=worst(e,1.3)<2**-42.3 and worst(e,7)<2**-49.2 and abs(e).max()<2**-38 and abs(n-fr).max()<3 and worst(plain,7)>2**-43
print("ok" if ok else "FAIL"); raise SystemExit(0 if ok else 1)
