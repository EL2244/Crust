#!/usr/bin/env python3
"""Runs derive.sh on the hits of the stored searches, applies step 6 (l is the least sub-product >= 2^lambda of the primes found) and compares with ../primes.json.
For cat3 it also factors C - 1 with cofactor.c and compares with cofactor_primes."""
import json,itertools,math,subprocess
for c,f in (('cat1','cat1_k4.out'),('cat3','cat3_k5.out')):
    r=json.load(open('../primes.json'))[c]; hit=open(f).read().splitlines()[-1]; i=hit.split()[1]
    ex,found=(x.split() for x in hit.split(' f ')[1].split(';'))
    assert (r['index'],r['signed_exponents'])==(int(i),[int(e) for e in ex]), c
    j=json.loads(subprocess.check_output(['bash','derive.sh',str(r['lambda']),str(r['b0']),str(r['signed_exponents']),'['+','.join(found)+']']))
    p=int(j['p']); fs=[int(x) for x in j['l_factors']]
    sub=min((s for n in range(1,len(fs)+1) for s in itertools.combinations(fs,n) if math.prod(s)>=2**j['lambda']),key=math.prod); l=math.prod(sub)
    assert (r['p'],r['l'],r['g'],r['l_factors'])==(str(p),str(l),str((p-1)//l),[str(x) for x in sub]), c
    assert (r['p_bits'],r['p_bytes'])==(p.bit_length(),-(-p.bit_length()//8)), c
    assert all(v==j['rings'][d][k] for d,x in r['rings'].items() for k,v in x.items()), c
    if 'cofactor_primes' in r:
        n=int(j['g_large_prime'])-1
        for q in range(2,2**20):
            while n%q==0: n//=q
        assert sorted(subprocess.check_output(['./cofactor',str(n)],text=True).split(),key=int)==r['cofactor_primes'], c
    print(c,'equal',round(math.log2(l),3),round(math.log2((p-1)//l),3))
