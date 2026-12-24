#!/usr/bin/env python3
"""Graupel's lock: (1) the step from secrets made of signs to 'error distribution * anything', (2) why the instance is not
ML-KEM's or ML-DSA-65's, (3) min-entropy of one-time keys from the generator's two step maps.
Run: python3 code/calc/security/generator-lock-instances.py   (numpy; one second). Expected: tables, controls, and PASS in the last line."""
import math, sys
import numpy as np
lg = math.log2; ok = True
def dg(s, cut=60):
    x = np.arange(-cut, cut+1); w = np.exp(-x*x/(2*s*s)); return w/w.sum()
def signs(ws):                       # law of half a sum of weights under uniform signs
    d = np.array([1.0])
    for w in ws:
        k = np.zeros(w+1); k[0] = k[w] = .5; d = np.convolve(d, k)
    return d                         # centred; sum(ws) even
def rd(P, Q, a):                     # P, Q centred arrays of odd length; nats
    h = (len(Q)-len(P))//2; q = Q[h:h+len(P)]; m = P > 0
    t = a*np.log(P[m]) + (1-a)*np.log(q[m]); mx = t.max(); return (mx + math.log(np.exp(t-mx).sum()))/(a-1)
def factor(P, chi, half):            # ln of the largest ratio P / (chi * nu) for the symmetric law nu with weights half[|y|]
    nu = np.array(half[:0:-1] + half); Q = np.convolve(chi, nu/nu.sum()); h, k = len(P)//2, len(Q)//2
    return math.log(max(P[x+h]/Q[k+x] for x in range(-h, h+1) if P[x+h] > 0))
chi = dg(1.5)
NU = [["11", [1.0]], ["1111111111111111", [0.3273987696, 0.1856653548, 0.1321734013, 0.01846185911]], ["11111111111111111111", [0.2426685044, 0.187395321, 0.1294791101, 0.04559779743, 0.01610115193, 9.236736645e-05]], ["111111111111111111111111", [0.1991225661, 0.179527182, 0.1216095491, 0.0662115732, 0.02495112571, 0.007171648772, 0.000967638197]], ["111122222466", [0.005842072931, 0.1386361662, 0.0, 0.1286253651, 0.02057204151, 0.05557868227, 0.05565405795, 0.008684306664, 0.04381634514, 0.01606511045, 0.01520138987, 0.009779002926, 0.004466495518]], ["11112222224666", [0.000150538029, 0.1228335163, 0.01123201786, 0.09335555487, 0.02060792315, 0.07551732693, 0.02137164502, 0.04693211013, 0.03286287589, 0.008222304937, 0.03521154167, 0.0, 0.01718336709, 0.006950423081, 0.003124418475, 0.004012801441, 0.000392632052, 0.0001142721076]], ["1111112222222444", [0.08456583342, 0.09174228193, 0.07814146969, 0.0744163055, 0.06150765465, 0.04730651198, 0.04051889823, 0.02302948838, 0.02131318336, 0.008158474366, 0.0081634382, 0.001596167029, 0.001760915986, 6.229398534e-05]]]   # found by a linear program; only the ratio that they give is claimed
print("## (1) secrets from signs against D(1.5) * nu: factor in bits over 4,800 and 9,600 values (a plain factor, no power)")
for w, half in NU:
    ws = list(map(int, w)); v = factor(signs(ws), chi, half)/math.log(2)
    print(f"| {len(ws)} signs, weights {w} | sd {math.sqrt(sum(x*x for x in ws)/4):.2f} | {4800*v:.2f} | {9600*v:.2f} |")
P = np.convolve(chi[45:-45]/chi[45:-45].sum(), [.25,.5,.25]); c = factor(P, chi, [.5,.25]); print("control: a true convolution gives under 1e-9: %s" % (c < 1e-9)); ok &= c < 1e-9
c = factor(P, dg(2.2), [.5,.25]); print("plant: against D(2.2) it gives %.1e (must be over 1e-3)" % c); ok &= c > 1e-3
g = dg(math.sqrt(8)); c = math.exp(rd(signs([1]*32), g, 9)); print("control: the NewHope paper gives 1.00063 for psi_16 against the rounded normal at order 9; against the discrete normal we get %.5f" % c); ok &= 1.0002 < c < 1.0012

print("\n## (2) noise that a lock on a standard instance would need, in units of 1/769, against the room")
def room(m, bits, coords):           # largest deviation a party may add for 0.6% lost attempts
    lo, hi = 0.0, 12.0
    for _ in range(60):
        mid = (lo+hi)/2
        lo, hi = (mid, hi) if math.erfc(mid/math.sqrt(2))*coords > 0.006 else (lo, mid)
    return (769//2**bits)/2 / (lo*math.sqrt(m))
for m in (3, 17, 67, 128): print(f"room at m = {m}: " + ", ".join(f"{b} bit {room(m, b, m*math.ceil(256/b)):.1f}" for b in (1, 2, 3)))
eta = 1.5   # about the smoothing parameter of Z as a deviation, at 2^-63
inst = {"ML-KEM-768": (3329, 3, 3, 1.0), "ML-KEM-1024": (3329, 4, 4, 1.0), "ML-DSA-65": (8380417, 5, 6, math.sqrt(20/3))}
for k, (q, l, rows, sd) in inst.items():
    n = 256*l; M = 256*(l+rows)
    ms_plain, ms_proof = math.sqrt(n)*sd*math.sqrt(1/12), math.sqrt(n)*sd*eta
    width = q**(l/(l+rows))*eta/ math.sqrt(1)            # A^T r + e' is near uniform from this width on (entropy count times smoothing)
    stat = width*sd*math.sqrt(M)*769/q
    comp = eta*sd*math.sqrt(M)*769/q
    print(f"| {k} | samples {rows*256} | switch to 769: {ms_plain:.1f} (plain rounding), {ms_proof:.1f} (provable) | new samples, statistical: width {width:.0f}, noise {stat:.0f} | by fresh MLWE: noise {comp:.2f}, plus the switch |")
c = room(128, 2, 16384)*2048/769; print("control: room at 128, 2 bits, in wire units %.2f (built 4.25 loses 0.17%%, so room must lie in 4.25..4.7)" % c); ok &= 4.25 < c < 4.7

print("\n## (3) masks from the maps: least min-entropy of a + w a' (+ w' a'') mod 769")
TA = list(zip([36,28,26,27,38,17,35,26,26,21,19,17,19,17,16],[14,7,4,7,10,16,22,24,26,31,27,32,32,40,137]))
TB = list(zip([40,36,32,32,28,28,24,24,20,20,20,16,16,16,16],[27,21,25,41,49,68,77,63,75,99,112,134,137,202,140]))
def law(T):
    d = np.zeros(769); d[0] = 33
    for L, v in T: d[v] += L; d[-v] += L
    return d/769
A, B = law(TA), law(TB); ok &= abs(A.sum()-1) < 1e-12 and abs(B.sum()-1) < 1e-12
var = sum(2*L*v*v for L, v in TA+TB)*2; print("control: 769 Var of two look-ups in each map =", var, "(specification: 12,531,020)"); ok &= var == 12531020
FA, FB = np.fft.fft(A), np.fft.fft(B); idx = np.arange(769)
def H(F): return -lg(np.fft.ifft(F).real.max())
print("one value: TA %.2f, TB %.2f bits" % (H(FA), H(FB)))
b2 = max((H(FA[idx*1 % 769]*FB[idx*w % 769]), w) for w in range(1, 385)); print("a pair TA + w TB: %.2f bits at w = %d" % b2)
pair = lambda u: FA[idx*u % 769]*FB[idx*u*b2[1] % 769]
b4 = max((H(pair(1)*pair(u)), u) for u in range(1, 385)); print("two pairs: %.2f bits at u = %d (uniform: %.2f)" % (b4[0], b4[1], lg(769)))
unit = lambda u: FA[idx*u % 769]*FB[idx*u % 769]
print("a unit TA + TB: %.2f bits" % H(unit(1)))
u2 = max((H(unit(1)*unit(u)), u) for u in range(1, 385)); print("two units a + w a': %.2f bits at w = %d" % u2)
u3 = max((H(unit(1)*unit(u2[1])*unit(u)), u) for u in range(1, 385)); print("three units: %.3f bits, third weight %d" % u3)
c = H(unit(1)*unit(1)); print("plant: two units at weight 1 give %.2f bits, must lie under %.2f" % (c, u2[0] - 1)); ok &= c < u2[0] - 1
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
