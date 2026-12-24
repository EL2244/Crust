#!/usr/bin/env python3
"""test_formulas.py: each kernel's lines double or add points of P-384, up to the sign that they are allowed to flip."""
import itertools, random
import kernels
from f384 import F384, P as p
b = 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
rng = random.Random(3); inv = lambda v: pow(v, -1, p); F = F384()
def point():
    while True:
        x = rng.randrange(p); f = (x**3 - 3 * x + b) % p; y = pow(f, (p + 1) // 4, p)
        if y * y % p == f: return x, y
def add(P, Q):
    l = (3 * P[0]**2 - 3) * inv(2 * P[1]) if P == Q else (Q[1] - P[1]) * inv(Q[0] - P[0]); x = (l * l - P[0] - Q[0]) % p; return x, (l * (P[0] - x) - P[1]) % p
def times(k, P):
    R = P
    while k > 1: R = add(R, R); k //= 2
    return R
neg = lambda P: (P[0], -P[1] % p)
def enter(name, P):
    z = rng.randrange(1, p); X, Y = P[0] * z**2 % p, P[1] * z**3 % p; L = (3 * X * X - 3 * z**4) % p
    if "complete" in name: return dict(X=P[0] * z % p, Y=P[1] * z % p, Z=z, b=b)
    if "slope" in name or "pair" in name: n = -L * inv(2) % p; return dict(n=n, m=n * n % p, U=(L * L - 12 * X * Y * Y) * inv(2) % p, k=Y * Y % p, Y=Y, Z=z)
    l = rng.randrange(p); e = dict(X=X, Y=Y, U=2 * Y % p, Z=z, L=L, g=-4 * Y * Y % p, S=0, w=-3 * z**4 % p, a=-3 % p, k=0, V=z * z % p, A=z * z % p, B=z**3 % p, l=l, H=(Y + l * z**3) % p, E=0, m=0)
    e["r"] = rng.randrange(1, p); e["q"] = -e["H"] * inv(e["r"]) % p; return e
def leave(name, e, before):
    if "complete" in name: return e["X"] * inv(e["Z"]) % p, e["Y"] * inv(e["Z"]) % p
    if "slope" in name or "pair" in name: return (2 * e["m"] - e["U"]) * inv(6 * e["k"]) * inv(e["Z"]**2) % p, e["Y"] * inv(e["Z"]**3) % p
    if "nine" in name: H = e["H"] if "open" not in name else -e["r"] * e["q"]; return e["X"] * inv(e["A"]) % p, (H - e["l"] * e["B"]) * inv(e["B"]) % p
    if "xyzz" in name: return e["X"] * inv(e["A"]) % p, e["Y"] * inv(e["B"]) % p
    return e["X"] * inv(e["Z"]**2) % p, e["U"] * inv(2 * e["Z"]**3) % p
for name, K in kernels.KERNELS.items():
    if name.split("-")[0].rstrip("456") not in ("dbl", "window", "run"): continue
    for texts in itertools.product(*[t if isinstance(t, list) else [t] for t in K["parts"].values()]):
        K["chosen"] = dict(zip(K["parts"], texts)); P = point(); e = enter(name, P)
        for turn in range(3):
            T = point(); z = rng.randrange(1, p) if "z" in K["rows"] else 1
            kernels.model_run(K, F, e, [dict(x=T[0] * z % p, y=T[1] * z % p, u=2 * T[1] % p, z=z)], 1); R = leave(name, e, P)
            Q = times(1 << K["repeat"], P) if "add" in K["parts"] else times(4 if "pair" in name or "twice" in name else 2, P) if name[0] == "d" else P
            want = [Q] if name[0] == "d" else [add(Q, T), add(Q, neg(T))]
            assert R in want + [neg(w) for w in want], name
            P = R
    print(name, "ok")
