"""The integer functions that specs/rime-capped-levers.md changes or adds, by the letter of that file."""
from _rime_capped_mirror import *

centred = lambda o: dict(o, l=o["l0"], ba=o["bw"], ha=o["hw"], ca=o["cw"])      # the grid of row 0 is a coarse grid with these integers
def slopes(o): return [ceil_div(o["chi"]*f*f*b*x, 2**39) for f, b, x in ((o["f1"], o["b1"], o["x1"]), (o["f2"], o["ba"], o["x2"]), (o["f2"], o["bb"] - o["ba"], o["x2"]), (o["f2"], o["bw"], o["x2"]))]
def admit_product(o, places, S, margin=36):
    """The pair (v, x) that Admit compares, with the scale taken out of x, or None at a refusal."""
    m, (be1, beA, beD, beW) = o["m"], slopes(o); y1 = [2**48 + o["a1"]*2**33 - be1*s for s in S]; y0, yW = ([2**48 + o["a2"]*2**33 - b*s for s in S] for b in (beA, beW))
    if min(y1 + y0 + yW) <= 0: return None
    g = [ceil_div(2**24*beD*s, y) for s, y in zip(S, y0)]
    if sum(g) >= 2**31: return None
    kr, dg = [32*sum(g[t]*COS[j*(2*t + 1) % 512] for t in range(128)) for j in range(256)], []
    for row in places:
        d = Factor([[(a == b)*(2**60 - m*2**margin) - kr[abs(a - b)] for b in row] for a in row], m)
        if d is None: return None
        dg += d
    (v1, x1), (v0, x0), (vW, xW) = product(y1), product(y0), product(yW); v, x = product([v1]*5 + [v0]*5 + [vW] + dg)
    return v, x + 5*x1 + 5*x0 + xW - 48*1408 - 150*m
def admit(o, places, S):
    r = admit_product(o, places, S)
    return r is not None and (r[0] << max(r[1] + o["fe"], 0)) >= (o["fm"] << max(-r[1] - o["fe"], 0))
len_a = lambda o: 768 + enc_len(o["l0"], 256) + enc_len(o["l"], 1280)
len_b = lambda o: enc_len(o["fine"], 5*o["m"])
reach = lambda o, b: isqrt(6*o["t"]*2**40//b)      # the half width of the triangle for places of weight b
def tri(w, d):
    """2^17 times the predicted chance of a hint at the distance d from the edge."""
    t = min(max(w - d, 0), 2*w)*(2**40//w) >> 32
    return t*t if t <= 256 else 2**17 - (512 - t)**2
