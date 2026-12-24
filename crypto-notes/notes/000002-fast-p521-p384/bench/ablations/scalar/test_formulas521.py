#!/usr/bin/env python3
"""Runs every text of kernels521.py on points of P-521, as residues: a round has to give +-2^d P +- Q."""
import itertools, random
import kernels, kernels521
from f521 import F521, P as p
b = 0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
rng = random.Random(3); F = F521(); inv = lambda v: pow(v, -1, p)
def point():
    while True:
        x = rng.randrange(p); t = (x**3 - 3 * x + b) % p; y = pow(t, (p + 1) // 4, p)
        if y * y % p == t: return x, y
def add(P, Q):
    l = (3 * P[0]**2 - 3) * inv(2 * P[1]) if P == Q else (P[1] - Q[1]) * inv(P[0] - Q[0]); x = (l * l - P[0] - Q[0]) % p
    return x, (l * (P[0] - x) - P[1]) % p
def enter(form, x, y):
    z = rng.randrange(p); X, Y = x * z**2, y * z**3; L = 3 * X * X - 3 * z**4; e = dict(X=X, Y=Y, U=2 * Y, Z=z, L=L, g=4 * Y * Y, w=-3 * z**4, V=z * z, a=-3, b=b, D=0, E=0, m=0, k=0)
    if form == "ahead": e["Z"] = 2 * Y * z
    if form == "cut": e.update(A=L * L, B=4 * X * Y * Y, Z=2 * Y * z)
    if form == "hom": e.update(X=x * z, Y=y * z)
    if form in "abc": n = -L * inv(2); q = Y * (1 if form == "a" else inv(2)); e.update(n=n, m=n * n, q=q, k=q * q, u=(2 * n * n - 6 * X * Y * Y) * (inv(2) if form == "c" else 1))
    if form in ("xyzz", "nine", "open"): l = rng.randrange(p); e.update(A=z * z, B=z**3, l=l, H=Y + l * z**3, r=1, q=-(Y + l * z**3))
    return {k: v % p for k, v in e.items()}
def leave(form, e):
    if form == "hom": return e["X"] * inv(e["Z"]) % p, e["Y"] * inv(e["Z"]) % p
    if form in ("xyzz", "nine", "open"): return e["X"] * inv(e["A"]) % p, {"xyzz": lambda: e["Y"], "nine": lambda: e["H"] - e["l"] * e["B"], "open": lambda: -e["r"] * e["q"] - e["l"] * e["B"]}[form]() * inv(e["B"]) % p
    if form in "abc": Y = e["q"] * (1 if form == "a" else 2); X = (2 * e["m"] - e["u"] * (2 if form == "c" else 1)) * inv(6 * Y * Y); z = inv(e["Z"])
    elif form == "cut": Y = e["U"] * inv(2); X = e["B"] * inv(e["g"]); z = e["U"] * inv(e["Z"])
    else: X, Y = e["X"], e["Y"] if form == "y" else e["U"] * inv(2); z = inv(e["Z"]) * (e["U"] if form == "ahead" else 1)
    return X * z**2 % p, Y * z**3 % p
neg = lambda P: (P[0], -P[1] % p); count = 0
for name, (form, d) in kernels521.FORM.items():
    K = kernels.KERNELS[name]
    for texts in itertools.product(*[t if isinstance(t, list) else [t] for t in K["parts"].values()]):
        K["chosen"] = dict(zip(K["parts"], texts)); P = point(); env = enter(form, *P)
        for round in range(2):                          # the second round shows that the state handed on is right
            Q = point(); z = rng.randrange(p) if "z" in K["rows"] else 1
            row = {n: v % p for n, v in dict(x=Q[0] * z, y=Q[1] * z, z=z, u=2 * Q[1], x3=3 * Q[0], y9=9 * Q[1]).items() if n in K["rows"]}
            kernels.model_run(K, F, env, [row], 1)
            for _ in range(d): P = add(P, P)
            want = [add(P, Q), add(P, neg(Q))] if row else [P]; P = leave(form, env)
            assert P in want + [neg(w) for w in want], name
        count += 1
print(count, "texts are right")
