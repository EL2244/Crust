
# curve.py: exact real data for the slope plane. S = state(s,t,e) gives a,b, points P,2P,3P,4P, slopes.
def state(s,t,e):
    w=e+t; L=(e+s+2*t)/2; x1=(L*L-2*s*t)/3; y1=s*t*t/2; A4=3*s*t*t*(s-L)-9*x1*x1; a=A4/3; b=y1*y1-x1**3-a*x1
    x0=x1+s*t; y0=s*t*(s+w)/2; x2=x1-s*e; F=s*e-w*w; y2=s*F/2; x3=x1-t*w; y3=e*t*(s+w)/2
    l0=L; l1=s-L
    assert abs(y0*y0-(x0**3+a*x0+b))<1e-6*(1+abs(y0)**2+abs(x0)**3) and abs(y2*y2-(x2**3+a*x2+b))<1e-6*(1+abs(y2)**2+abs(x2)**3)
    return dict(a=a,b=b,P=(x0,y0),P2=(x1,y1),P3=(x3,y3),P4=(x2,y2),l0=l0,l1=l1,l2=None if y2==0 else (3*x2*x2+a)/(2*y2),s=s,t=t,e=e,w=w,F=F,G=s*e,disc=4*a**3+27*b*b)
def branch(a,b,xmin,xmax,n=800):
    """upper-branch pieces [(x,y)...] where f>=0, ends refined to roots; mirror for the lower"""
    import numpy as np
    r=sorted(float(z.real) for z in np.roots([1,0,a,b]) if abs(z.imag)<1e-9); segs=[]
    f=lambda x:x**3+a*x+b
    edges=[xmin]+[z for z in r if xmin<z<xmax]+[xmax]
    for lo,hi in zip(edges,edges[1:]):
        if f((lo+hi)/2)<=0: continue
        th=np.linspace(0,np.pi,n); xs=lo+(hi-lo)*(1-np.cos(th))/2   # dense at the ends
        segs.append([(x,max(f(x),0)**.5) for x in xs])
    return segs
def step(s,t,e):  # projective doubling of the state, normalised to true scale (kappa=1)
    w=e+t;G=s*e;F=G-w*w;k=e*F;return (s*e**3/k,F*F/k,(t*t*F-F*F-s*e**3)/k)
if __name__=='__main__':
    print(state(3,.5,.5)); print(step(3,.5,.5)); print(state(*step(3,.5,.5))['P'])
