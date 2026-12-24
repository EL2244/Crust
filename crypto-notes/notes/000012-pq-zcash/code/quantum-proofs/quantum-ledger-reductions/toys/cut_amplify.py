# Cut and Amp, exact circuits on Jordan planes, centred powers; control: a one-sided flag
import numpy as np, math
from numpy.polynomial import chebyshev as Ch
def cheb(N,x):
  x=np.asarray(x,float); return np.where(abs(x)<=1,np.cos(N*np.arccos(np.clip(x,-1,1))),np.cosh(N*np.arccosh(np.maximum(abs(x),1))))
def window(N,D):
  M=N+1; g=np.arange(M); v=cheb(N,np.cos(np.pi*g/M)/math.cos(D)); j=np.arange(-N//2,N//2+1)
  return j,np.real(np.exp(-2j*np.pi*np.outer(j,g)/M)@v)/M
def circuit(th,j,w,Np,cut,sym=True):
  # plane basis (psi0,psi1), iota chi=(cos,sin); returns the vector kept
  w=w/np.linalg.norm(w); R=lambda a:np.array([[math.cos(a),-math.sin(a)],[math.sin(a),math.cos(a)]])
  v=np.array([math.cos(th),math.sin(th)]); st=np.zeros((Np,2),complex)
  for a,b in zip(j,w): st[a%Np]=b*R(2*a*th)@v
  ft=np.fft.fft(st,axis=0)/math.sqrt(Np); g=np.arange(Np); x=np.pi*g/Np; d=np.minimum(x,np.pi-x)
  fl=(d<=cut) if sym else (x<=cut)
  st=np.fft.ifft(ft*fl[:,None],axis=0)*math.sqrt(Np)
  out=sum(b*R(-2*a*th)@st[a%Np] for a,b in zip(j,w))
  f=v@out; return f,np.linalg.norm(out-f*v)
for t1,t2,N,Np in [(.26,.30,400,401),(.26,.30,600,1024),(0,.1,200,256),(.5,1.5,20,21),(1.3,math.pi/2,120,128),(.2655,.2747,3416,4096)]:
  D=(t2-t1)/2; j,w=window(N,D); de=4*(N+1)*math.exp(-N*(t2-t1)); k=41 if N<1000 else 7
  lo=[circuit(t,j,w,Np,t1+D) for t in np.linspace(0,t1,k)]; hi=[circuit(t,j,w,Np,t1+D) for t in np.r_[np.linspace(t2,min(t2+.05,math.pi/2),k),np.linspace(t2,math.pi/2,k)]]
  mid=[circuit(t,j,w,Np,t1+D) for t in np.linspace(t1,t2,9)]
  c=max(circuit(t,j,w,Np,t1+D,False)[1] for t in np.linspace(0.01,t1+D,9))
  print("Cut",t1,round(t2,4),N,Np,"delta %.2e  1-f low %.2e  f high %.2e  range [%.3f,%.3f]  off-line %.1e  imag %.1e; control one-sided flag off-line %.2f"%(de,max(1-x[0].real for x in lo),max(x[0].real for x in hi),min(x[0].real for x in lo+hi+mid),max(x[0].real for x in lo+hi+mid),max(x[1] for x in lo+hi+mid),max(abs(x[0].imag) for x in lo+hi+mid),c))
worst=1;up=0
for m in list(range(1,60))+[200,1000]:
  s=np.r_[np.linspace(1/(2*m*m),1,4001),np.geomspace(1/(2*m*m),1,2001)]; s=s[s<=1]; th=np.arcsin(np.sqrt(s)); p=sum(np.sin((2*j+1)*th)**2 for j in range(m))/m; worst=min(worst,p.min())
  s=np.geomspace(1e-12,1,2001); th=np.arcsin(np.sqrt(s)); up=max(up,(sum(np.sin((2*j+1)*th)**2 for j in range(m))/m/(4*m*m*s)).max())
print("Amp least chance %.4f (>=.25), largest chance/(4m^2 s) %.4f (<=1)"%(worst,up))
