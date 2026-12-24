# Weak Fiat-Shamir (ePrint 2023/691) on a toy of our own: matrices chosen after the challenges, under a constant key or a key that hashes them.
# Relation: linear rows M W = 0 with public W[0] = 1. Test: <eq(y), M W> = 0, y from the oracle.
# A M has the same solutions as M for invertible A, so every matrix used states the same relation.
import random
P=(1<<61)-1; L=3; R=1<<L; N=6
class O:
    def __init__(s): s.t={}
    def __call__(s,*x):
        k=repr(x)
        if k not in s.t: s.t[k]=[random.randrange(P) for _ in range(L)]
        return s.t[k]
def eq(y):
    v=[1]
    for t in y: v=[a*(1-t)%P for a in v]+[a*t%P for a in v]
    return v
def mv(M,w): return [sum(a*b for a,b in zip(r,w))%P for r in M]
def rank(M):
    M=[r[:] for r in M]; k=0
    for c in range(len(M[0])):
        p=next((i for i in range(k,len(M)) if M[i][c]),None)
        if p is None: continue
        M[k],M[p]=M[p],M[k]; iv=pow(M[k][c],-1,P)
        for i in range(len(M)):
            if i!=k and M[i][c]:
                f=M[i][c]*iv%P; M[i]=[(a-f*b)%P for a,b in zip(M[i],M[k])]
        k+=1
    return k
def key(o,M,bound): return tuple(o('key',M)) if bound else 'constant'
def check(o,M,W,bound,child=None):      # child: the key that a child names, if the parent does not pass its own down
    y=o('step',child or key(o,M,bound),tuple(o('root',W)))
    return W[0]==1 and sum(a*b for a,b in zip(eq(y),mv(M,W)))%P==0
def run(bound,late,free=0):
    o=O(); M=[[random.randrange(P) for _ in range(N)] for _ in range(R)]
    assert rank(M)==N                      # only W = 0 solves, so the statement is false
    W=[1]+[random.randrange(P) for _ in range(N-1)]; K=key(o,M,bound)
    if late:                               # row 0 += c * row 1, c chosen after y
        e=mv(M,W); w=eq(o('step',K,tuple(o('root',W))))
        c=-sum(a*b for a,b in zip(w,e))*pow(w[0]*e[1],-1,P)%P
        M2=[r[:] for r in M]; M2[0]=[(a+c*b)%P for a,b in zip(M[0],M[1])]
        assert rank(M2)==N==rank(M+M2); M=M2
    return check(o,M,W,bound,free and K)
random.seed(1)
for bound in (0,1):
    for late in (0,1):
        print('key hashes matrices' if bound else 'key constant', '| matrices', 'after calls' if late else 'fixed first (the twin)', '| false accepted', sum(run(bound,late) for _ in range(500)),'of 500')
for late in (0,1):      # the child is proved under the key of the first matrices, and its parent folds it under the last ones
    print('key hashes matrices, not passed to the child | matrices', 'after calls' if late else 'fixed first (the twin)', '| false accepted', sum(run(1,late,1) for _ in range(500)),'of 500')
