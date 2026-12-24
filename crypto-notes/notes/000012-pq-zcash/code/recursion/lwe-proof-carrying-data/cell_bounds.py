# Checks the inequalities behind the cells at dimensions lam <= l2 <= l1 (integer arithmetic).
# l2 and l1 are lambda_a and lambda_b of Section 3, and de is delta.
def par(l):
    w=1
    while True:
        kap=(l+1)*w; ns=l*w; B=2*l; Bout=2*ns*kap*w*B
        if 2**w>4*Bout: return dict(w=w,q=2**w,kap=kap,ns=ns,B=B,J=3*kap)
        w+=1
bad=0;n=0
for lam in list(range(2,40))+[64,100,128,256,1000,1024,4096,2**16,2**20]:
  p=par(lam)
  for L in (lam,3*lam+2):
    for de in (1,2,3,8,20,64,200,lam):
      l2=L*de*p['kap']; l1=25*L*L*l2
      p2=par(l2); p1=par(l1); c=p1['kap']; w1=p1['w']
      ct=lambda l: l+l1*w1+(-(-l//(L*w1)))*w1
      if L<=5000:
        x=1
        for i in range(L):
            l=1+de*p['kap']+x; x=ct(l)
            assert x*L<=(L+1)*l+c*L
        lmax=l; CT1=x
        # lengths of the hidden counter
        if L==3*lam+2:
            ww=1
            while 2**ww<8*(((lam+1)*ww)*p['ns']+3)*((lam+1)*ww)*p['B']: ww+=1
            R=ct(lam); st=1+R
            for j in range(lam):
                N=ct(st); pl=1+R+N; st=(lam+1)*ww+ct(pl)
            lmax=max(lmax,pl)
        ok0= lmax<=5*L*c and CT1<=5*L*c
      else: ok0=True
      l=5*L*c
      cols=l*p2['kap']+3*(l1+l)*w1
      B0=(p1['q']//p2['q'])*p['ns']*p2['kap']*p2['B']+cols*p1['B']
      ok=ok0 and p1['q']>4*L*w1*B0 and cols<=p1['J']+p1['ns']*p1['kap']*w1 and p['ns']*p2['kap']<=p2['J']+p2['ns']*p2['kap']*p2['w'] and p2['w']<=w1<=4*p2['w']<=p2['w']**2 and L*w1*p['ns']<=l2*p2['w']**2 and L*cols<=p1['ns']*p1['kap']
      n+=1
      if not ok: bad+=1; print('FAIL',lam,L,de)
print(n,'cases',bad,'fail')
