# The joint flat set: k_0 = 1,624 (mu 4), 1,620 (mu 8), degree cap 256, whole signer blocks.
import payment_proof as opt
opt.K0={4:1624,8:1620};opt.WM=256
from pooled import *
def whole(K,pr,sig,cell=0,n=2): per=32//pr;return [per*pr]*ceil(n*K/per/64)+[32]*sig   # grid with sig whole signer blocks
# Proof types, by -lg of the error of the last round (before its 20 grinding bits) and of the first (before its 18). T is the joint set; TI has a weaker last round.
T=types(111.5,E1=119.5);TI=types(108.7,E1=119.5)
opt.Wf=lambda n:245.5   # lg work factor of a keyed epoch tree, 2^246/sqrt(2): Assumption KT of notes/systems/flat-parameter-set.md
W3=lambda n:solve(lambda u:P(3*u-2*n)/6+P(2*u-512))
six=lambda x,S,sg:pool(x,S)+P(x-sg)+sum(P(10+x-W3(d)) for d in S['d'])+2*P(2*x-256)   # all six events, signer at sg bits
