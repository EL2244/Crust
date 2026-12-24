# Sizes of the wallet proof by signer (S6). The inputs are each signer's row blocks and encrypted bytes; ML-DSA-44 is sized in one row block and in two.
# A line gives the signer, K and the row blocks, and then, for each mu tried:
#   U, unique decoding: (mu, columns opened, row length, kB, hash calls, estimated seconds, estimated MB); S6 quotes mu = 8
#   C, the cube-root bound: (kB, hash calls, mu, columns opened); S6 quotes mu = 4
# and last L, seven rounds with polynomial multipliers, at the better of mu = 4 and 8: kB, hash calls, mu, columns opened.
# For SLH-DSA, S6 quotes the parameters of S1 (payment_proof.py and seven_round_proof.py).
import leaf_shapes as P, seven_round_proof as Rw
for nm,base,port in(('slh',13,17088+416),('mldsa44',1,2464+416),('mldsa44',2,2464+416),('mldsa65',2,3440+416),('mldsa87',2,4800+416)):
    for K in(128,256,512):
        b=base+2*K//64
        c=[x for mu in(2,3,4,5,6,8) for x in [P.shape(2048*b,'U',mu,113.8,port,1648)] if x]
        c2=[x for mu in(2,4,8) for x in [P.shape(2048*b,'C',mu,113.8,port,1648)] if x]
        r=Rw.shape(128*b,2,114,(4,8),port)
        print(nm,K,b,'U',[(x['mu'],x['t'],x['k0'],x['KB'],x['calls']+5,x['s'],x['MB']) for x in c],'C',[(x['KB'],x['calls'],x['mu'],x['t']) for x in c2],'L',round(r[0]/1e3,1),r[1],r[2]['mu'],r[2]['t'])
for b in(6,10,18): x=P.shape(2048*b,'U',4,113.8,5216,1636); print('mldsa87 mu4',b,x)
print('mldsa87 class 4, K = 512, 34 blocks',[(mu,P.shape(2048*34,'U',mu,113.8,4800+64*9+32*5,1648)['KB']) for mu in(8,16)])
