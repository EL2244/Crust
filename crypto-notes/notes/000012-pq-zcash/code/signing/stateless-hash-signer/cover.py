# moments of the share of digests covered by a list of 2^lq digests: 2^h indices, k trees of 2^a leaves
from mpmath import mp, mpf, log, exp, factorial, binomial
mp.prec=600
def mom(lq,h,a,k,j=1,gmax=400):
    Q=mpf(2)**lq; M=mpf(2)**h; t=2**a; s=mpf(0)
    # exact binomial weights by recurrence
    w=(1-1/M)**Q
    # E[(S/t)^j | g draws], S = number of distinct values
    for g in range(0,gmax):
        if g>0: w=w*(Q-g+1)/g/(M-1)
        p1=1-(1-mpf(1)/t)**g
        if j==1: e=p1
        else:
            p2=1-2*(1-mpf(1)/t)**g+(1-mpf(2)/t)**g
            e=p1/t+(1-mpf(1)/t)*p2
        s+=w*e**k
    return s
if __name__=="__main__":
  print("a, k, digest bits, -lg mean at lq = 56 58 59 60 62 64 65 66 68, -lg second moment at 64")
  for a,k in [(8,23),(8,26),(8,30)]:
    print(a,k,64+a*k,[float(round(-log(mom(lq,64,a,k),2),2)) for lq in (56,58,59,60,62,64,65,66,68)], float(round(-log(mom(64,64,a,k,2),2),2)))
