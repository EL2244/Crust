#!/usr/bin/env python3
# seeds.py N COLUMNS > file : start plan for columns.cpp. One column: a plain tree of N leaves. Two columns: R = tree of N leaves of weight 2,
# then (R + U) + (R + V) with U, V trees over the halves of N more leaves. A line holds the two operands of a sum (negative: a leaf).
import sys
n,c=int(sys.argv[1]),int(sys.argv[2]); N=[]
def tree(l):
    while len(l)>1:
        m=[]
        for i in range(0,len(l)-1,2): N.append((l[i],l[i+1])); m.append(len(N)-1)
        l=m+l[len(l)//2*2:]
    return l[0]
R=tree([-1-i for i in range(n)])
if c==2:
    U=tree([-1-n-i for i in range(n//2)]); V=tree([-1-n-i for i in range(n//2,n)])
    N.append((R,U)); N.append((R,V)); N.append((len(N)-2,len(N)-1))
print(n*c,len(N)); print(*([2]*n*(c-1)+[1]*n))
for a,b in N: print(a,b)
