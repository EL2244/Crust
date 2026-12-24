"""Noise rates of the standards' instances, the rate that a product of two ciphertexts needs, and a product of a ciphertext
with a plaintext in base-3 digits on one ML-DSA-87 instance, before any mask.
Run: python3 ladder-machinery-products.py
"""
import math
import numpy as np
q, n = 8380417, 256
for name, var, mod in (("ML-DSA-65", 20/3, q), ("ML-DSA-87", 2, q), ("ML-KEM-1024", 1, 3329)):
    print(f"{name}: noise rate 2^{math.log2(math.sqrt(var)/mod):.1f}")
for name, p in (("p = 7681", 7681), ("44-bit prime", 240*q*2**13 + 1)):
    print(f"ciphertext times ciphertext, T = 2, {name}: rate at most 2^{-math.log2(192*2*p*p*math.sqrt(2)):.1f}")
print("largest p at the rate of ML-DSA-87:", int(math.sqrt(q/math.sqrt(2)/(192*2*math.sqrt(2)))))
for name, v, l in (("ML-DSA-65", 20/3, 5), ("ML-DSA-87", 2, 7)):
    sd = math.sqrt(2*l*n*v*v + v)
    print(f"{name}: noise of a column under one trapdoor {sd:.0f}; signers in a binary digest by mean noise {int(q/(512*sd*math.sqrt(2/math.pi)))}")
rng = np.random.default_rng(5)
def mul(a, b): c = np.convolve(a, b); r = c[:n].copy(); r[:n-1] -= c[n:]; return r
def trial(p, L, eta):
    bad, sq = 0, 0.0
    for _ in range(300):
        e = rng.integers(-eta, eta + 1, (L, n)); a = rng.integers(0, p, n); b = rng.integers(0, p, n)
        x = (b + p//2) % p - p//2; d = []
        for i in range(L):
            d.append(x.copy() if i == L - 1 else (x + 1) % 3 - 1); x = (x - d[-1])//3
        ph = sum(mul((q*((a*3**i) % p) + p//2)//p + e[i], d[i]) for i in range(L)) % q   # the phase after decryption
        want = mul(a, b) % p
        err = (ph - (q*want + p//2)//p + q//2) % q - q//2
        bad += int(((ph*p + q//2)//q % p != want).sum()); sq += float((err.astype(float)**2).sum())
    return bad, q/2/p/math.sqrt(sq/(300*n))
print("ciphertext times plaintext, p = 7681, 8 samples: wrong %d of 76800, room %.1f deviations" % trial(7681, 8, 2))
print("control, errors 16 times wider: wrong %d of 76800, room %.1f deviations" % trial(7681, 8, 32))
