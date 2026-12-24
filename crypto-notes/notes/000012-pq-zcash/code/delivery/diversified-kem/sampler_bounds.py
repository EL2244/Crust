# the three terms of Lemma 9(a) for each run of the sampler, and their totals, as base-2 logarithms
import mpmath as mp
from tables import tab
lg=lambda x: float(mp.log(x,2)); tot={}
for name,V,h1,h2,l in (('s, r',16,32,68,1024),('e',2048,256,769,4096),('e1, e2',2048,256,769,5120),
                       ('e0',676,256,442,1024),('rho',36,64,102,4096),('eta',800,256,481,4096)):
    _,_,pe,_,p,_=tab(V,h1,h2)
    terms=(mp.binomial(l,17)*pe**17, l*pe*h2/mp.mpf(2)**189, l*mp.fsum(p[h2+1:]))
    tot[name]=mp.fsum(terms)
    print('%-6s V %4d h1 %3d h2 %3d l %4d: pe %.4f overflow %.3f rounding %.3f cutoff %.3f'%(name,V,h1,h2,l,lg(pe),*map(lg,terms)))
wide=mp.mpf(2)**-212  # from summing four draws in Wide
print('s %.2f; e %.2f; (r, e1, e2) %.2f'%(lg(tot['s, r']),lg(tot['e']+wide),lg(tot['s, r']+tot['e1, e2']+wide)))
print('key-shaped errors: (s, e0) %.2f; (e, rho, eta) %.2f'%(lg(tot['s, r']+tot['e0']),lg(tot['e']+tot['rho']+tot['eta']+wide)))
