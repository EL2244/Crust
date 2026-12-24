# recursive_sets.py: exact tries, mean bytes and verifier calls of the wide and narrow sets of the recursive design
ce=lambda a,b:-(-a//b)
def win(v,d,W=15):
    b=[min(max(v*(2*j+1)//(2*d)-7,0),v-W) for j in range(d)]; f={0:(1,0)}
    for i in range(v):
        g={}
        for s,(c,z) in f.items():
            for a in range(4):
                if s+a<=d and (a==0 or b[s+a-1]<=i<b[s+a-1]+W):
                    o=g.get(s+a,(0,0)); g[s+a]=(o[0]+c,o[1]+z+c*(a==0))
        f=g
    return f[d]
v,d,k,a,L=65,70,28,8,12;c,z=win(v,d);pad=60+k*(24+a*16)+L*(4+v*24)+64*16;print('narrow: tries %.0f, zero digits %.2f, mean B %.0f, padded %d'%(4**(v-1)/c,z/c,pad-8*L*z/c,pad))
print('calls: narrow',2+28*8+ce(16+13*32,64)+ce(16+15*32,64)+12*(1+70+ce(16+59*16,64)+ce(32+6*16,64))+52+1,'wide',2+26*8+20+12*(1+84+30)+53)
print('wide: tries %.0f'%(4**76/win(77,84)[0]))
