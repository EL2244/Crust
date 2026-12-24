"""Shows that the constraints which make the witness binary cannot be dropped. It needs PARI/GP.

For FAEST-EM-128 and a random public key, it finds field elements that satisfy every other
constraint. They are not bits, so they are not a key and FAEST rejects them.
"""

import json
import os
import random
import subprocess
import tempfile

import rijndael as RJ
from common import bits, ok, to_bytes
from transcription import CHI, GF, ZK, Param, Verifier

random.seed(7)
p = Param(128, True)
F = GF(128)
Z = ZK(Verifier(F, 1), p)
x = bytes(random.getrandbits(8) for _ in range(16))
y = bytes(random.getrandbits(8) for _ in range(16))
k = bytes(random.getrandbits(8) for _ in range(16))
tr = {}
c = RJ.enc(x, k, tr)
W, R = RJ.expand(x, 4)
rk = [bytes(b for w in W[4 * i : 4 * i + 4] for b in w) for i in range(11)]
mid = b"".join(tr[j] for j in (2, 4, 6, 8))
ISB = [0] * 256
for a in range(256):
    ISB[RJ.SB[a]] = a

# For each byte i, PARI/GP finds eight field elements w_i with
#   SBoxEval(w_i + rk0_i) = S(k_i + rk0_i) and
#   InverseSBoxEval(w_i + y_i + rk10_i) = S^-1(c_i + rk10_i).
g = [
    (
        "a;z;g=ffgen(Mod(1,2)*(x^128+x^7+x^2+x+1),'z);\n"
        "EE(n)=sum(b=0,127,bittest(n,b)*g^b)+0*g;\nNN(e)=subst(lift(e.pol),'z,2);\n"
        "setrand(3);"
    )
]
z = [F.bytecomb(cc) for cc in CHI]


def affmap(f):
    """The constant and the columns of an affine map on eight field elements."""
    base = f([(1, 0)] * 8)
    cols = []
    for i in range(8):
        e = [(1, 0)] * 8
        e[i] = (1, 1)
        cols.append([a ^ b for a, b in zip(f(e), base)])
    return base, cols


g.append("ze=apply(EE,%s);" % z)
for i in range(16):
    kb = bits([rk[0][i]])
    ob = bits([y[i] ^ rk[10][i]])
    fw = lambda e: [t[1] for t in Z.Conjugates([(1, a[1] ^ b) for a, b in zip(e, kb)])[0]]
    bw = lambda e: [
        t[1] for t in Z.Conjugates(Z.InverseAffine([(1, a[1] ^ b) for a, b in zip(e, ob)], 1))[0]
    ]
    fb, fc = affmap(fw)
    bb, bc = affmap(bw)
    U = F.bytecomb(RJ.SB[k[i] ^ rk[0][i]])
    T = F.bytecomb(ISB[c[i] ^ rk[10][i]])
    g.append(
        (
            "fb=apply(EE,%s)~;fc=matrix(8,8,r,s,EE(%s[s][r]));bb=apply(EE,%s)~;"
            "bc=matrix(8,8,r,s,EE(%s[s][r]));U=EE(%d);T=EE(%d);Mi=bc^-1;"
        )
        % (fb, fc, bb, bc, U, T)
    )
    # The conjugates 1 to 7 are a, T / (a * pr) and five random values with product pr, so the
    # second equation holds. Conjugate 0 is random, or makes w_0 = 0. Solve the first for a.
    g.append(
        (
            "until(#rt,cr=vector(5,j,random(g));pr=vecprod(cr);cv=concat([0,'a,T/(pr*'a)],cr)~;"
            "w1=Mi*(cv-bb);d0=Mi[,1];c0=if(%d==0,w1[1]/d0[1],random(g));w=w1+c0*d0;e=fc*w+fb;"
            "o=ze[9]+sum(t=1,8,ze[t]*prod(j=1,8,if(j==t,1,e[j])))-U;"
            "rt=select(r->r!=0,polrootsmod(numerator(o))));"
            "print(Vec(apply(v->NN(subst(v,'a,rt[1])+0*g),w~)));rt=[];"
        )
        % i
    )
g.insert(1, "rt=[];")
with tempfile.TemporaryDirectory() as directory:
    script = os.path.join(directory, "solve.gp")
    with open(script, "w") as file:
        file.write("\n".join(g))
    command = ["gp", "-q", "-s", "1G", "--default", "breakloop=0", script]
    output = subprocess.check_output(command, stdin=subprocess.DEVNULL, text=True)
w = [v for line in output.splitlines() if line.startswith("[") for v in json.loads(line)] + bits(
    mid
)
assert len(w) == p.l
kexp = lambda xb: bits(bytes(b for wd in RJ.expand(to_bytes(xb), 4)[0] for b in wd))
zz = Z.All([(1, v) for v in w], bits(x), bits(y), kexp)
viol = [i for i, t in enumerate(zz) if t[1]]
ok(f"all {p.C - p.l} other constraints hold, and {len(viol)} bit constraints fail", max(viol) < p.l)
