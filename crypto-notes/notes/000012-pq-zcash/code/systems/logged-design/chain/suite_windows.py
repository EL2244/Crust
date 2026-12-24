# the pruned node's windows, at their last height
def edge(w,hi): w.mine(n=hi-w.F.t); w.back(DL); return w
def two(w,raw): a,b=why(valid,w.F,raw),why(valid,w.P,raw); return 'agree: '+a if a==b else ''
def kF():
    e=era(S.t); w=edge(fork(W),(e+1)*E+LAG+LA-2+DL)
    with off('vname.0'): raw=forge(w.F,[zrel(Zh,zp([now],w=w),w.F,l=(e+1)*E+LAG-1)])
    return two(w,raw)
def kA(): w=edge(fork(W),S.t+LA+DL); return two(w,forge(w.F,[zrel(Zh,zp(NZ[:1],w=w),w.F,l=w.F.t-LA+1)]))
def kM(): w=fork(W); w.mine(mint=[dz.addr(4,rb(12))+(1,)]); edge(w,S.t+MD+DL); return two(w,forge(w.F,[]))
Pv('names kept','k.F',kF); Pv('anchors kept','k.A',kA); Pv('mint lists kept','k.M',kM); pos('windows bounded',lambda:(lambda w:w.mine(n=4*E) and w.P.peak[0]<=LA+DL and w.P.peak[2]<=MD+DL and w.P.peak[1]<=2+(LAG+LA+DL-2)//E)(fork(W)))
