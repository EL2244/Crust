"""The rounded rest on small groups (proofs/rime-earned.md, section 5, the paragraph "A rounded rest"): denominators, sizes of the exponent e' and the shift nu_delta, on the seven classes of Table 5.

Run: python3 rime_earned_rounded_rest.py   (seconds)
The test is that of specs/rime-earned.md, section 4, on X = 2^10 den times the rest. Rounded at D'' = 2^10 D' it has den = D', and in the units 2^-29 / (D' kappa-bar) of item 3 it has den = 2^19 D' kappa-bar.
A signed word of 128 bits holds e' under 2^127, and the test must meet its error on each rest in range and each nonce, so words are sized for all inputs. The bound on e' is that of rime_earned_integers.py.
Rows are those of the specification, on the narrower key. At 7 of 10 these are the rows for tests 205 and 206, which keep the narrower nonces of row 14. Two classes have no row. They take the nonces of the row for
their T of N, with R1 and R2 at their own m_0, and show bounds only. The bound on the wider key keeps the same nonces.
The value reached is for an admitted pair, a rest at the edge of the range test with signs that follow the peak of the spectrum, and a nonce with the signs of the shift at nine deviations in each place, less one
step of the grid in the second part. The last two figures of that group are the deviations of the nonce along the shift at which e' passes 2^127, on this rest and on one at the level nu_Z, which the terms of the key
let no tested shift pass on the covered rows, but with chance under 2^-124. nu_delta is the printed formula, also on each row of the model in ML-DSA-87's format for this T of N (_rime_earned_rows.json). Part 5 of rime_earned_integers.py tests it on vectors of errors.
"""
import json
import sys
from pathlib import Path

import _rime_earned_bound as B
from _glaze_groups import key_of
from _rime_earned_bound import *

HERE, ok = Path(__file__).resolve().parent, []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
DATA, MODEL = (json.loads((HERE/f).read_text()) for f in ("_rime_earned_integers.json", "_rime_earned_rows.json"))
ROW, GAUSS = {o["number"]: o for o in DATA["rows"]}, {v: (d, r) for v, d, r in DATA["gauss"]}
text = (HERE/"rime_earned_integers.py").read_text(); SIZES = text[text.index("far = lambda"):text.index("grids = lambda")]
def bound(o, d):
    """The bound on e' of rime_earned_integers.py at the denominator d."""
    space = dict(vars(B), comb=comb, den=lambda _: d, gauss=lambda v: GAUSS["%d/%d" % v]); exec(SIZES, space); return space["sizes_of"](o)[2]
def row(t, n, h, wide=None):
    """The row of the class, with R1 and R2 at its m_0 rounded up to thousandths, as in Table 5; kappa-bar; the number of the row, if the specification has one."""
    k = key_of(t, n, h); w = k.weights(t); own = [o for o in ROW.values() if groups(o) and (o["t"], o["n"], o["h"]) == (t, n, h)]
    m = ceil(1000*max(sum(c*w[p]**2*Fr(k.steps(p[0], r), 1024)/Fr(str(r))**2 for p, c, _ in k.terms(t)[1]) for r in ((.7, .45) if t == 7 else (1.0, .663, .7, .45))))
    o = own[0] if own else ROW[13 if t == 13 else 14]; p1, p2 = wide or (o["p1"], o["p2"])
    return dict(o, t=t, n=n, h=h, x1=ceil(Fr(m*p1**2*2**20, 10**9)), x2=ceil(Fr(m*p2**2*2**20, 10**9))), lcm(*k.kappa.values()), o["number"] if own else 203 + h if t == 7 else None
rng = np.random.default_rng(1)
def challenge(o):
    while True:
        c = [0]*256
        for p in 1 + rng.choice(255, terms_of(o), replace=False): c[p] = int(rng.choice([-1, 1]))
        if passes(o, c): return c
def reached(o, d, c):
    """e' on the inputs named above, with the first m places of each scored row refined, and the deviations along the shift at which e' passes 2^127."""
    S = list(spec(c)); s = np.sign(np.cos(np.pi*(2*S.index(max(S)) + 1)*(np.arange(256) + .3)/256)).astype(np.int64)
    u = [int(x) for x in np.stack([np.concatenate([-np.array(c[256 - i:], np.int64), np.array(c[:256 - i], np.int64)]) for i in range(256)], 1) @ s]      # c' times the signs
    (x1, x2), m, nine, step = (d*rb(o[r]) for r in ("x1", "x2")), o["m"], lambda b: 9*isqrt(2**40//o[b]), dict(b1=0, bw=G//o["l0"], ba=G//o["l"], bb=G//o["l"]//o["ratio"])
    assert all(nine(b) <= o[h]*step[b] for b, h in (("bw", "hw"), ("ba", "ha"), ("bb", "hb"))) and 9 < GAUSS["%d/%d" % (2**40, o["b1"])][1] and admit(o, [list(range(m))]*scored(o), S)
    parts = (("b1", l1(o), x1, u), ("bw", 1, x2, u), ("bb", scored(o), x2, u[:m]), ("ba", scored(o), x2, u[m:]))
    E = sum(o[b]*rows*sum((x*v)**2 for v in w) for b, rows, x, w in parts); far = lambda nu: (2.0**66/d**2 - nu*nu/2 - o["lm"]/2**16)/nu      # e' = 2^61 den^2 (nu z + nu^2 / 2 + ln M)
    e = sum(2**11*d*o[b]*rows*(nine(b) - step[b])*x*sum(map(abs, w)) for b, rows, x, w in parts) + E + 2**45*o["lm"]*d*d
    return e, far(sqrt(E/(2**60*d*d))), far(float(mp.sqrt(levels(o, holders(o)*QA*4*o["ng"])[0][-1])))      # J p_ok is at most 4
shift = lambda P, v1, vb, d: sqrt(P*(1792/v1 + 2048/vb))/(2*d)

print("T of N; h | row | D', kappa-bar, D'' | rounded: den; log2 of the bound on e', and on the wider key | not rounded: log2 of den; of the bound on e', and on the wider key | log2 of a value reached; deviations at which e' passes 2^127,"
      " at the edge and at nu_Z | nu_delta: on these nonces; the largest on the rows of the model, and their number")
out, c = [], challenge(ROW[14])
for t, n, h in ((7, 10, 2), (7, 10, 3), (13, 19, 2), (13, 19, 3), (17, 25, 3), (17, 25, 4), (17, 25, 5)):
    o, kb, number = row(t, n, h); d = den(o); fine = 2**19*d*kb; some = [r for r in MODEL.values() if isinstance(r, dict) and (r.get("fm"), r.get("T"), r.get("N")) == (87, t, n)]
    at = lambda dd: (shift(o["peak"]/256, 2**40/o["b1"], 2**40/o["bb"], dd), max(shift(r["filt"][1]*terms_of(o), r["s1"]**2/t, r["sb"]**2/t, dd) for r in some))
    both_ = lambda dd: [bound(x, dd) for x in [o] + [row(t, n, h, (1000, 663))[0]]*(t > 7)]; two_ = lambda v: ", ".join("%.1f" % log2(x) for x in v) + ", -"*(len(v) == 1)
    x = dict(t=t, o=o, own=number in ROW, d=d, fine=fine, low=both_(d), high=both_(fine), got=number and reached(o, fine, c), nu=at(2**10*d), coarse=at(d)); out.append(x)
    print("%d of %d; %d | %s | %d, %d, %d | %d; %s | %.1f; %s | %s | %.1e; %.1e, %d" % (t, n, h, number or "none", d, kb, 2**10*d, d, two_(x["low"]), log2(fine), two_(x["high"]),
          "%.1f; %.3g, %.3g" % (log2(x["got"][0]), *x["got"][1:]) if number else "-", *x["nu"], len(some)))
dens, rows_ = sorted(den(o) for o in ROW.values() if pieces(o)), [x for x in out if x["got"]]
check("control: the classes with a covered row return its R1, R2 and nu_delta, and all rows the printed bound 2^%d on e'" % max(bound(o, den(o)).bit_length() for o in ROW.values()),
      all((x["o"]["x1"], x["o"]["x2"]) == (ROW[x["o"]["number"]]["x1"], ROW[x["o"]["number"]]["x2"]) and abs(x["nu"][0]/nu_delta(x["o"]) - 1) < 1e-9 for x in out if x["own"]) and max(bound(o, den(o)).bit_length() for o in ROW.values()) == 112)
check("rounded, den is at most %d, under the %d and %d of the rows on replicated pieces; control seen to fail: with no rounding it passes both" % (max(x["d"] for x in out), *dens), all(x["d"] < dens[0] and x["fine"] > dens[1] for x in out))
check("rounded, e' stays under 2^%d on all classes and both keys" % max(max(x["low"]).bit_length() for x in out), all(max(x["low"]) < 2**126 for x in out))
check("not rounded, the bounds pass 2^127 at 13 of 19 and 17 of 25, values in range do so on rows 13, 14 and 17, and each value reached lies under its bound",
      all(min(x["high"]) > 2**127 for x in out if x["t"] > 7) and all(x["got"][0] > 2**127 for x in rows_ if x["t"] > 7) and all(x["got"][0] < x["high"][0] for x in rows_))
check("not rounded, e' stays under 2^%d at 7 of 10, so a signed word of 128 bits holds it there" % max(x["high"][0].bit_length() for x in out if x["t"] == 7), all(x["high"][0] < 2**126 for x in out if x["t"] == 7))
check("not rounded, a rest at nu_Z needs a nonce %d deviations or more along the shift to pass 2^127, so honest runs fit" % min(x["got"][2] for x in rows_), min(x["got"][2] for x in rows_) > 20)
check("nu_delta is at most %.1e, under 10^-5; control seen to fail: rounding at D'' = D' gives %.1e or more" % (max(max(x["nu"]) for x in out), min(min(x["coarse"]) for x in out)), max(max(x["nu"]) for x in out) < 1e-5 < min(min(x["coarse"]) for x in out))
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
