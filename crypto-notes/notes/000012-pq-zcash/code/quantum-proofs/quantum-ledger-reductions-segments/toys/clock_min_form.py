# min form of the read on the clock: V*(A+t)^-1 V >= (V*AV+t)^-1 >= (sX0+t)^-1 for V*AV <= s X0
import numpy as np
r=np.random.default_rng(0); w=0
for _ in range(300):
    n,m=12,4; a=r.normal(size=(n,n))+1j*r.normal(size=(n,n)); A=a@a.conj().T/40; V=np.linalg.qr(r.normal(size=(n,m))+1j*r.normal(size=(n,m)))[0]
    b=r.normal(size=(m,m)); s=r.random()+.1; X0=(V.conj().T@A@V+b@b.T*r.random()/9)/s; t=10**r.uniform(-3,0); tb=t/s
    E=np.eye(m)-t*V.conj().T@np.linalg.inv(A+t*np.eye(n))@V; e,u=np.linalg.eigh(X0)
    w=max(w,np.linalg.eigvalsh(E-(u*(e/(e+tb)))@u.conj().T).max())
print('max excess',w)
