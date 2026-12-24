"""Figures for proofs/lower-bounds/rounds-quantum.md (the lower bound).

Run: python3 rounds-quantum-lower.py
The exact bounds against the constants that the text states. Controls leave the stated ranges.
"""
import numpy as np
from math import sqrt, log, log2, comb
b = {44: log2(comb(256,39))+39, 65: log2(comb(256,49))+49, 87: log2(comb(256,60))+60}
def nbar(q1, K, G): 
    a = (q1+1)*np.log1p(sqrt(2*np.expm1(min(4*K/G, 50)))); return min(K*(q1+1), (2*a + log(50*G))/log(4.92))
def q7(q1, q2, K, G, B, extra=0.0, post=0.0):
    A = q2*sqrt(2*nbar(q1, K, G)/B) + (q1+1)*sqrt(2*K*q2/(G*B)) + extra
    A2 = q2*sqrt(2*(K-1)/B)*A + (q1+1)*K*q2/(G*B-1)
    return min(1, (sqrt((min(1, A*A) + A2*A2)/K) + (q2+1)*sqrt(2/B) + post)**2)
def scan(f, hi): return min(q/f(q) for q in 2.0**np.arange(0, hi, 0.01))
for s, g, K, L in [(65,134,1,1), (65,100,4,16), (44,32,1,1), (87,197,1,1), (65,40,2,2**40)]:
    B, G = 2.0**b[s], 2.0**g; F = (L*B)**(1/3)*G**(1/6)*K**(5/6)
    c = scan(lambda q: q7(q/L+1 if q >= L else 0, q+L if q >= L else q, K, G, B), 135)/F
    print('c', s, g, K, L, round(c, 4), 'ok' if c >= .51 else 'fails')
for s, K, L in [(65,1,1), (65,16,2**30), (44,8,8)]:
    B = 2.0**b[s]; c = scan(lambda q: q7(q/L+1 if q >= L else 0, q+L if q >= L else q, K, 1.0, B), 135)/(K*(L/K*B)**(1/3)); print('c, G=1', s, K, L, round(c, 4), 'ok' if c >= .49 else 'fails')
for s, g in [(65,136), (65,32), (87,197), (65,4)]:
    B, G = 2.0**b[s], 2.0**g
    c = scan(lambda q: q7(2*q, q, 1, G, B, (2*q+1)**1.5*sqrt(2/(G*B)), (2*q+1)*sqrt(2/(G*B))), 135)/(B*sqrt(G))**(1/3)
    print('d', s, g, round(c, 4), 'ok' if c >= .40 else 'fails', '(control, G too small)' if g < 32 else '')
def q9(G, B, D):
    best = 1e300
    for q in 2.0**np.arange(0, 260, 0.02):
        for s in (0.02, 0.2, 0.35, 0.45, 0.5, 0.55, 0.65, 0.8):
            q1, q2 = s*q, (1-s)*q; T = min(D, q); n = min(nbar(q1, 1, G), 2.1*T*q1/G + 10.5*log(G))
            A = sqrt(2*T*q2*n/B) + sqrt(2*(T*q1+1)*q2/(G*B)) + sqrt(2*q2/(G*B))
            best = min(best, q/min(1, (A + sqrt(2*T*q2/B) + sqrt(2/B))**2))
    return best
for s, g, d in [(65,159,12), (65,159,40), (65,185,12), (65,185,79), (65,32,12), (65,32,60), (65,100,50), (44,60,20), (87,217,40), (65,159,0), (65,220,40)]:
    B, G, D = 2.0**b[s], 2.0**g, 2.0**d; v = q9(G, B, D); c1 = sqrt(G*B)/D/v; c2 = sqrt(B*sqrt(G)/D)/v
    print('set', s, g, d, round(c1, 3), round(c2, 3), 'ok' if c1 <= 1.1 and c2 <= 1.4 else 'fails', '(control)' if d < 12 or g > b[s]-40 else '')
