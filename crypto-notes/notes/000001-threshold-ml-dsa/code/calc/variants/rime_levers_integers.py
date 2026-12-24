"""Checks the rows in integers of specs/rime-capped-levers.md against the conditions of Theorem 1 in proofs/rime-capped-levers.md and of the two theorems that it changes.

Run: python3 rime_levers_integers.py   (about three minutes)
It makes nothing. It reads the rows from _rime_levers_integers.json, compares them with the specification, and tests each condition with roundings
to the safe side. Three kinds of stored values enter: the divergences and ranges of Rime's sampler (rime/sampler.py on the listed variances; one divergence is computed again),
the chance to pass the key check (rime_levers_pass.py sets it beside an estimate by splitting), and the rates of honest runs (rime_levers_row_rates.py). The last two move bits lost and prices, and not the theorem. Each group of checks has a control that fails.
Rounds count from the message on, with spare sessions ready for the repeats, and bytes received leave out the context and the message.
"""
import importlib
import json
import re
import sys
from fractions import Fraction as Fr
from itertools import combinations
from math import exp
from pathlib import Path

from scipy.special import ndtr, rel_entr
from scipy.stats import binom

from _rime_levers_bound import *
from _rime_levers_mirror import *

HERE, ok = Path(__file__).resolve().parent, []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
DATA = json.loads((HERE/"_rime_levers_integers.json").read_text()); ROWS, MODELS, GAUSS = DATA["rows"], DATA["models"], {v: (d, r) for v, d, r in DATA["gauss"]}
ORDER = "number t b1 ba bb l ratio fine m ha hb ca cb x1 x2 nb1 nb2 f1 f2 lm d0 cap s0 k ns qa q big1 big2 chi a1 a2 nr fm fe nc lv dl n p1 p2 gam bw l0 hw cw ng nk".split()
ONE_SET, ANY, KEPT, PICK = ([o for o in ROWS if f(o)] for f in (fixed, lambda o: not fixed(o), ledger, lambda o: o["nk"] < o["ng"]))
every = lambda f, rows=ROWS: all(f(o) for o in rows)
spoil = lambda f, rows=ROWS, **k: not any(f(dict(o, **{n: g(o) for n, g in k.items()})) for o in rows)      # each row fails once it is changed
pieces = lambda o: [(o["x1"], 1), (o["x2"], 1)] if fixed(o) else draws(o)
gauss = lambda v: GAUSS["%d/%d" % v]

print("1. the same integers in the data and the specification")
ints = lambda s: [int(x.replace("_", "")) for x in re.findall(r"-?\d[\d_]*", s)]
def printed(text):
    out = {o["number"]: dict(number=o["number"]) for o in ROWS}
    for head, body in re.findall(r"~~~text\nrow +([^\n]*)\n(.*?)~~~".replace("~", chr(96)), text, re.S):
        name = dict(T="t", N="n", B1="big1", B2="big2", **{"L'": "ratio", "L''": "fine"}, **(dict(X1="p1", X2="p2", R1="x1", R2="x2") if "R1" in head else {}))
        names = [name.get(n, n.lower()) for n in head.split()]; last = names[-1] in ("counts", "sizes"); k = len(names) - last
        for line in body.splitlines():
            v = line.split(None, k + 1); d = out[int(v[0])]; d.update(zip(names, map(int, v[1:k + 1])))
            if last: d[names[-1]] = ints(v[k + 1]) if names[-1] == "counts" else [[x[0], x[1], x[2:]] for x in map(ints, v[k + 1].split(";"))]
    return [d if "n" in d else dict(d, n=d["t"], p1=0, p2=0, gam=0, sizes=[]) for d in out.values()]
md = (HERE.parents[2]/"specs/rime-capped-levers.md").read_text()
check("the tables of the specification equal the data", printed(md) == ROWS)
check("control seen to fail: one changed digit", printed(md.replace(str(ROWS[2]["lm"]), str(ROWS[2]["lm"] - 1))) != ROWS)

print("2. sharings: T of N | the sum of precisions | m_0 | den | rests of a party, l_c")
def direct(o):
    """m_0 from the definition: the weight of each piece and of each noise in the rest of party 1 among the signers 1 to T."""
    T, N = o["t"], o["n"]; S, sq = set(range(1, T + 1)), 0; groups = [(set(g), v, Fr(ws[len(S & set(g)) - 1], 2**12)) for k, v, ws in o["sizes"] for g in combinations(range(1, N + 1), k) if 1 in g]
    for U in map(set, combinations(range(2, N + 1), T - 1)): sq += (Fr(1, len(S - U)) - sum(a for g, _, a in groups if not g & U))**2
    return sq*Fr(o["gam"], 256) + sum(Fr(v, 256)*a*a for _, v, a in groups)
for o in {(o["t"], o["n"]): o for o in ANY}.values(): print("  %d of %d | %.5f | %.4f | %d 2^12 | %d, %d" % (o["t"], o["n"], precision(o), m0(o), den(o) >> 12, sets(o), ell(o)))
shared = lambda o: precision(o) <= 1 and all(1 <= k <= o["n"] - o["t"] and len(w) == min(k, o["t"]) for k, _, w in o["sizes"]) and all(den(o) % h == 0 for h in range(1, most(o) + 1)) and all(p >= 2**20 + 32*a for p, a in ((o["p1"], o["a1"]), (o["p2"], o["a2"])))
check("precisions sum to at most 1, groups have at most N - T parties, and sigma_b^2 is at least 1 + 2 theta_b m_0 sigma_b^2", every(shared, ANY)); check("control seen to fail: gamma lower by 2^-7, or sigma_2 at 1", spoil(shared, ANY, gam=lambda o: o["gam"] - 2) and spoil(shared, ANY, p2=lambda o: 2**20))
exact = lambda o: direct(o) == m0(o) and rest(o) == [o["x1"], o["x2"]]
check("m_0 by classes equals m_0 by the definition, and R_b is 2^20 m_0 sigma_b^2 rounded up", every(exact, ANY)); check("control seen to fail: one weight higher by 2^-12", spoil(exact, ANY, sizes=lambda o: [[k, v, [w[0] + 1] + w[1:]] for k, v, w in o["sizes"]]))

print("3. grids, normalisers, the pick and ranges")
shape = lambda o: G % (o["l"]*o["ratio"]) == G % o["l0"] == G//o["l"] % 2 == 0 and o["bw"] <= o["ba"] < o["bb"] and 1 <= o["ns"] <= min(4, o["k"]) and o["k"] < 2**16 and o["fine"] <= 256 and o["lm"] > 0 and o["counts"][-1] == 0 and 0 not in o["counts"][:-1] \
    and len(o["counts"]) <= 30 and 2**15 <= o["fm"] < 2**16 and 16*o["l"] > 4*o["ha"] and 16*o["l0"] > 4*o["hw"] and o["cap"] < 2**12 and (0 < o["f1"] < 1024 and 0 < o["f2"] < 1024 if ledger(o) else not fixed(o) and o["big1"] == o["big2"] == 0)
check("L L' and L0 divide 2 gamma_2, V_W >= V_A > V_B, and slots, levels and shares lie in range", every(shape)); check("control seen to fail: L = 35, L0 = 35, or bW over bA", spoil(shape, l=lambda o: 35) and spoil(shape, l0=lambda o: 35) and spoil(shape, bw=lambda o: o["ba"] + 1))
listed = lambda o: (50*o["q"] < 2**31 or not ledger(o)) and 16*o["nc"] < 2**32 and o["m"] <= 40 and o["nb2"] <= 15 and all((G//o[l])**2*o[b] < 2**42*mp.ln2 for l, b in (("l", "ba"), ("l0", "bw"))) and o["ha"]*o["ratio"] + o["hb"] + 3 <= 2*o["fine"] and o["bb"] - o["ba"] > 2**13 and 1 <= o["nk"] <= o["ng"] <= 16
past = dict(nc=lambda o: 2**28, m=lambda o: 41, nb2=lambda o: 16, bw=lambda o: int(2**42*mp.ln2/(G//o["l0"])**2) + 1, fine=lambda o: (o["ha"]*o["ratio"] + o["hb"])//2 + 1, bb=lambda o: o["ba"] + 2**13, ng=lambda o: 17)      # the first value past each bound
check("the widths that the specifications list: 50 Q < 2^31 with a ledger, 16 nc < 2^32, m <= 40, nb2 <= 15, d^2 < 4 ln 2 V on both coarse grids, hA L' + hB + 3 <= 2 L'', bB - bA > 2^13 and nk <= ng <= 16", every(listed))
check("control seen to fail: seven of them at the first value past the bound, where the value before holds", all(spoil(listed, **{n: g}) and every(lambda o: listed(dict(o, **{n: g(o) + (1 if n in ("fine", "bb") else -1)}))) for n, g in past.items()))
def upper(o): n = normalisers(o); return min(n[:2]) > 1 and n[0]**1280*n[1]**256 >= 1 + two(-20) and min(n[2])**(5*o["m"]) >= 1 + two(-20)
lower = lambda o: min(normalisers(o)[3]) >= mpf(6)/100
check("the product N_A^1280 N_W^256 and N_B^5m pass the bounds on the normalisers by 1 + 2^-20, and both chances to keep are 0.06 or more", every(upper) and every(lower))
check("control seen to fail: cA, cW or cB higher by 2^-25, or cW lower by 2^-6", all(spoil(upper, **{c: lambda o: o[c] + (o[c] >> 25)}) for c in ("ca", "cw", "cb")) and spoil(lower, cw=lambda o: o["cw"] - (o["cw"] >> 6)))
allowed = lambda o: o["ng"] <= o["nk"]*mp.exp(o["lm"]*two(-16)) and (o["nk"] == o["ng"] or o["nk"]*(mp.exp(o["lm"]*two(-16)) - 1) > 1)
check("ng / nk is at most M, and nk (M - 1) > 1 where nk < ng", every(allowed)); check("control seen to fail: the best of ng, or M just under ng / nk", spoil(allowed, PICK, nk=lambda o: 1) and spoil(allowed, PICK, lm=lambda o: int(2**16*log(o["ng"]/o["nk"]))))
far = lambda v: ceil(gauss(v)[1]*sqrt(v[0]/v[1])) + 1
def sizes_of(o):
    """Bounds on a scaled rest before and after the check, on the exponent, on the sides of the test of norms, on an answering share and on the coarse noise."""
    d, dA = (1 if fixed(o) else den(o)), G//o["l"]; n = (o["ha"] + 1)*dA; most_ = max(o["bb"]*(n + (o["hb"] + 1)*dA//o["ratio"]), o["bw"]*(o["hw"] + 1)*(G//o["l0"])); x = [d*(2**o[b] + 1) for b in ("nb1", "nb2")]; W = [48*v for v in x]; y = far((2**40, o["b1"])); raw = share = 0
    if not fixed(o): p, gr = classes(o); piece = far(draws(o)[0]); raw = sum(c*abs(w) for c, w in p)*piece + sum(c*abs(w)*far((v*o["p1"], 256)) for _, v, c, w in gr); share = sets(o)*(piece//1024 + 1)
    e = 2**21*d*(o["f1"]*o["b1"]*1280*y*W[0] + o["f2"]*most_*1536*W[1]) + o["f1"]**2*o["b1"]*1280*W[0]**2 + o["f2"]**2*o["bb"]*1536*W[1]**2 + 2**65*o["lm"]*d*d
    return raw, max(W), e, max(o["a1"]*o["x2"]*1280*x[0]**2 + o["a2"]*o["x1"]*1536*x[1]**2, o["nr"]*o["x1"]*o["x2"]*d*d), share, n
grids = lambda o: ((o, 0), (centred(o), 0), (o, 1))
def ranges(o):
    raw, W, e, norm, share, n = sizes_of(o); be = slopes(o)
    return all(g.KAP < 2**128 and g.D < 2**29 and g.N*g.D + g.e == g.e*q < 2**41 and (g.D + 2*g.e)**2 < 2**62 and g.e*(2*(g.h + 1)*g.D + 3*g.e) < 2**62 and b["y"] < mp.ln2 and b["tau"] <= two(-8) and b["kd"] < 2 for g, b in ((Grid(*x), round_bound(*x)) for x in grids(o))) \
        and o["ba"]*n < o["bb"]*q and raw < 2**29 and W < (2**31 if fixed(o) else 2**62) and e < 2**126 and norm < 2**126 and 48*share < 2**30 and max(1280*(48 << o["nb1"])**2, 1536*(48 << o["nb2"])**2) < 2**63 and max(be) < 2**40 and max(be)*490*256 < 2**62 \
        and o["chi"]*2**20 < 2**64 and max(o["b1"]*o["x1"], o["bb"]*o["x2"]) < 2**64 and max(o["big1"], o["big2"], o["qa"], o["q"]) < 2**60 and (48*o["ba"] + o["m"]*o["bb"])*o["q"]*ledger(o) < 2**60
check("the arguments of Exp on three grids and all integers lie in the stated widths (the exponent under 2^%d, the test of norms under 2^%d)" % tuple(max(int(sizes_of(o)[i]).bit_length() for o in ROWS) for i in (2, 3)), every(ranges))
check("control seen to fail: bounds on coefficients nine bits wider", spoil(ranges, nb1=lambda o: o["nb1"] + 9))
ws = lambda o: [reach(o, o[b]) for b in ("bw", "ba", "bb")] + [isqrt(6*(o["t"]*2**40//o["bw"] + 2**28))]
ramp = lambda w, top=2**17: w < G//2 and 2*w*(2**40//w) >> 32 <= 512 and tri(w, w) == 0 and tri(w, -w) <= top and all(a <= b for a, b in zip(*[[tri(w, d - s) for d in range(-w - 9, w + 9, 97)] for s in (0, 97)]))
gap = max(abs(tri(w, d)/2**17 - ndtr(-d*sqrt(6)/w)) for w in ws(ROWS[1]) for d in range(-2*w, 2*w, 501))
check("Tri falls with the distance, stays in 0 to 2^17 and within %.3f of the normal tail, and a score stays under 2^28; control seen to fail: a top of 2^16" % gap, every(lambda o: all(map(ramp, ws(o)))) and gap < .03 and 1536*2**17 < 2**28 and not ramp(ws(ROWS[1])[0], 2**16))
sys.path.insert(0, str(HERE.parent/"rime")); S = importlib.import_module("sampler")
def fits(o): v = pieces(o); return 2**40 <= 496*4**12*o["b1"] and all(a[0] <= 496*4**12*a[1] and b[0] <= 496*4**10*b[1] and 20*sum(S.ladder(*a)) + 24*sum(S.ladder(*b)) <= 3151 for a, b in zip(v[::2], v[1::2]))
check("pieces, noises and first parts lie in the range of the sampler", every(fits)); check("control seen to fail: second parts 200 times wider in variance", spoil(fits, p2=lambda o: 200*o["p2"], x2=lambda o: 200*o["x2"]))
short = lambda M, n, N: -N*(rel_entr(n/N, top(M)/256) + rel_entr(1 - n/N, 1 - top(M)/256))/log(2) if n/N < top(M)/256 else 0.0      # Chernoff's bound, log2
worst = lambda r: max(short(M, n, r(M, n)) for o in ROWS for M, n in ((o["l0"], 256*o["k"]), (o["l0"], 256), (o["l"], 1280*o["k"]), (o["fine"], 5*o["m"]*o["k"])))
check("Digits runs out with chance at most 2^%d" % ceil(worst(room)), worst(room) < -120); check("control seen to fail: with a quarter of the margin", worst(lambda M, n: 256*n//top(M) + 2*isqrt(n) + 16) > -120)

print("4. samplers: log2 of delta, the mass outside the window, the least failing mass and the bound on the divergence; the largest value at 24 centres")
rng, total, near, seen = np.random.default_rng(1), [], [], {}
def grid(o, fine):
    key = (fine, o["ba"], o["l"], o["ha"], o["ca"]) + (o["bb"], o["hb"], o["cb"], o["ratio"])*fine
    if key not in seen:
        b, g = round_bound(o, fine), Grid(o, fine); end = g.N*g.D + g.e
        at = [0, 1, g.D//2, g.D - 1, g.D, 3*g.D + 7, (g.h - 1)*g.D, g.h*g.D - 1, end - 1, end - g.e, end - g.e - 1, end - g.D, end - g.D - g.e, end - 2*g.D - 3, end - g.h*g.D, end - (g.h + 1)*g.D] + [int(v) for v in rng.integers(0, end, 8)]
        v = [round_direct(g, A) for A in at]; near.append(max(x[0] for x in v) <= b["div"] and max(x[1] for x in v) <= b["delta"]); seen[key] = b["div"], "%.1f, %.1f, %.1f, %.1f; %.1f" % (*(lg(b[k]) for k in ("delta", "mu", "phi", "div")), lg(max(x[0] for x in v)))
    return seen[key]
for o in ROWS:
    c, w, f = (grid(*x) for x in grids(o)); gy, tie = two(gauss((2**40, o["b1"]))[0]), 2*64*comb(20, 4)*two(-144 + 22)
    total.append((max(c[0], w[0], f[0], gy), 2**10*(1280*gy + tie + 1280*c[0] + 256*w[0]) + 5*o["m"]*f[0], max(gauss(v)[0] for v in pieces(o)), max(c[0], w[0]), f[0], gy))
    print("  row %d: coarse %s | row 0 %s | fine %s | first part %.1f, pieces and noises %.1f | an attempt %.1f" % (o["number"], c[1], w[1], f[1], lg(gy), total[-1][2], lg(total[-1][1])))
check("each value lies under 2^-80, an attempt under 2^-59 - 2^-75, and each direct value under its bound", all(a <= two(-80) and b <= two(-59) - two(-75) and c <= -80 for a, b, c, *_ in total) and all(near))
most_ = [lg(max(x[i] for x in total)) for i in (3, 4)] + [max(max(lg(x[5]), x[2]) for x in total), lg(max(x[1] for x in total))]
check("the largest are 2^%.1f on coarse grids, 2^%.1f on fine ones, 2^%.1f for first parts, pieces and noises and 2^%.1f for an attempt" % tuple(ceil(10*x)/10 for x in most_), most_[3] < -64)
check("control seen to fail: with two points less on each side of the grid of row 0 an attempt passes 2^-59", all(2**10*256*round_bound(dict(centred(o), ha=o["hw"] - 2), 0)["div"] > two(-59) for o in ROWS))
v = "%d/%d" % pieces(ROWS[1])[1]; a, b = S.line(v)[0], S.line(v, 2**70)[0]; mp.prec = 300
check("a stored divergence of Rime's sampler returns (2^%.2f); control seen to fail: 2^%.0f after 2^-34 of mass moves" % (a, b), abs(a - GAUSS[v][0]) < .011 and b > -80)

print("5. admission at the exact variance, and the shift of the levels")
ROOTS = np.exp(1j*np.pi*np.outer(2*np.arange(128) + 1, np.arange(256))/256)
def terms48(n): c = np.zeros((n, 256)); np.put_along_axis(c, 1 + np.argsort(rng.random((n, 255)), axis=1)[:, :48], rng.choice([-1., 1.], (n, 48)), axis=1); return c
def true_ln(o, places, c, row0):
    X = [o["x1"], o["x2"]] if fixed(o) else [float(m0(o)*s) for s in sigma2(o)]; p = abs(ROOTS @ c)**2; k = lambda f, b, x: o["chi"]*f*f*b*x/2**79
    C = np.stack([np.concatenate([-c[256 - i:], c[:256 - i]]) for i in range(256)], 1); s = 5*np.log(1 + o["a1"]/2**15 - k(o["f1"], o["b1"], X[0])*p).sum() + np.log(1 + o["a2"]/2**15 - k(o["f2"], row0, X[1])*p).sum()
    for row in places:
        d = np.full(256, float(o["ba"])); d[row] = o["bb"]; s += np.log(np.linalg.eigvalsh((1 + o["a2"]/2**15)*np.eye(256) - k(o["f2"], 1, X[1])*C.T @ (d[:, None]*C))).sum()/2
    return s, C, p
gaps, bare, other, moved, taken = [], [], [], [], 0
for o in ROWS:
    for c in terms48(4):
        I_ = [sorted(map(int, rng.choice(256, o["m"], replace=False))) for _ in range(5)]; c_ = list(map(int, c)); r = passes(c_) and admit_product(o, I_, spec(c_))
        if r:
            t, C, p = true_ln(o, I_, c, o["bw"]); ln = lambda r: log(r[0]) + r[1]*log(2); gaps.append(t - ln(r)); taken += admit(o, I_, spec(c_)); bare.append(t - ln(admit_product(o, I_, [s - 4 for s in spec(c_)]))); other.append(true_ln(o, I_, c, o["ba"])[0] - ln(r))
            u = C @ np.sign(np.cos(np.pi*(2*p.argmax() + 1)*(np.arange(256) + .3)/256))/2**11      # an error aligned with the peak of the spectrum
            if not fixed(o): moved.append(sqrt((o["f1"]**2*o["b1"]*5*u @ u + o["f2"]**2*(o["bw"]*u @ u + sum(o["ba"]*u @ u + (o["bb"] - o["ba"])*u[i] @ u[i] for i in I_)))/2**60)/nu_delta(o))
check("on %d pairs the product lies under the full determinant by %.3f to %.3f nats, and %d are admitted" % (len(gaps), min(gaps), max(gaps), taken), min(gaps) > 0 and max(gaps) < .2 and taken >= 45)
check("control seen to fail: it lies above with a spectrum that is low by 2^-6, and above the determinant of a nonce that is not wide on row 0", max(bare) < 0 and max(other) < 0)
check("errors of 2^-11 that follow the peak of the spectrum shift by %.2f to %.2f of nu_delta; control seen to fail: a quarter of nu_delta is passed" % (min(moved), max(moved)), .25 < min(moved) and max(moved) < 1)

print("6. fit challenges")
c = terms48(200000); p = np.concatenate([abs(x @ ROOTS.T)**2 for x in np.split(c, 20)]); sq, peak = ((p - 48)**2).mean(1)/2, p.max(1); both = (sq < 2048.5) & (peak <= 489.99)
same = all(passes(list(map(int, c[i]))) == both[i] for i in list(range(60)) + list(np.where(~both & (abs(peak - 490) > .02))[0][:60])); n, miss = len(c), int((~both).sum()); kl = lambda a, b: n*(rel_entr(a, b) + rel_entr(1 - a, 1 - b))/log(2)
few = lambda miss: miss/n < .0035 and kl(miss/n, .0035) > 20
check("%d of %d challenges of 48 terms miss a filter, as in integers on 120 of them; a share of 0.0035 or more would miss so few with chance under 2^-%d; control seen to fail: 700, 900 or 20,000 misses" % (miss, n, kl(miss/n, .0035)), same and few(miss) and not any(map(few, (700, 900, 20000))))
check("so p_fit is over 0.095 on this sample, and a value under 2^-11 would pass so many with chance under 2^-10^6; control seen to fail: a bound of 500 on the squares passes %d" % (sq <= 500).sum(), few(miss) and 49/512*(1 - .0035) > .095 and kl(1 - miss/n, 512/49/2**11) > 10**6 and (sq <= 500).sum() < n*512/49/2**11)
def out_of_bytes(need, room):
    """log2 of the chance that draws which take a byte with chances a / 256 need more than room bytes."""
    f = np.zeros(len(need) + 1); f[0] = 1; a = np.array(need)/256
    for _ in range(room): f = np.append(f[:-1]*(1 - a), f[-1]) + np.append(0, f[:-1]*a)
    return log2(f[:-1].sum())
some = lambda tries, room: max(log2(o["nc"]*o["n"]) + np.logaddexp2(tries*log2(.0035 + 2**out_of_bytes(range(208, 256), 130)), out_of_bytes(list(range(257 - o["m"], 257))*5, room)) for o in ROWS)
check("some sample of a key check runs out of tries or bytes with chance at most 2^%d (this moves the chance to pass alone)" % ceil(some(16, 272)), some(16, 272) < -35); check("control seen to fail: with 6 tries, or with 260 bytes for the sets", some(6, 272) > -35 and some(16, 260) > -35)
few = lambda G_: max(binom.cdf(o["ng"] - 1, G_, .095) for o in ROWS)
check("256 candidates hold fewer than ng fit ones with chance at most %.4f; control seen to fail: 128 candidates give %.2f" % (few(256), few(128)), few(256) < .001 < few(128))

print("7. the theorem's terms")
print("  row: T of N, cap | J p_ok | log2 eps_1, eps_n | Omega_0, nu at the mean, nu_delta, nu_Z | log2 of the check's terms | a, R, log2 Gamma_0/a | clipped mass | pass | bits lost, target | flip | log2 Lambda_s | sigma | upsilon | hat sigma | M | log2 Q, Q_a")
T, PK = {}, {}
RATED = {1.0: (5.19, 1.721), 1.5: (5.28, 1.748)}      # the pairs that the published estimator rates in margins/_data/further.json, by the bits that a row may lose
level = lambda h, L: round(float(h[0]), 2) >= RATED[L][0] and round(float(h[1]), 3) >= RATED[L][1]
for o, md in zip(ROWS, MODELS):
    key = (o["l"], o["d0"], o["cap"], o["s0"]); pk = PK[key] = PK.get(key) or p_ok(o); eps = smoothing(o); lv, L, ek, lost, ls = t = terms(o, md["passing"], pk, eps); T[o["number"]] = t + (pk, eps)
    print("  %d: %d of %d, 2^%d | %.3f | %d, %d | %.1f, %.4f, %.5f, %.4f | %.2f | %d, %d, %.1f | %.1g | %.2f | %.3f, %.1f | %.1f | %.1f | %.2f, %.3f | %.3f, %.3f | %.4f, %.4f | %.3f | %.2f, %.2f" % (o["number"], o["t"], o["n"], md["cap"], 65536*pk, ceil(eps[0]), ceil(eps[1]),
          omega0(o), sqrt(mean_shift(o)), nu_delta(o), mp.sqrt(lv[0][-1]), lg(ek), L[1], L[2], lg(L[3]/L[1]), L[4], md["passing"], lost, md["lost"], flip(o), lg(ls), *(sqrt(o[x] or o[y])/1024 for x, y in (("p1", "x1"), ("p2", "x2"))), 1 - o["f1"]/1024, 1 - o["f2"]/1024, *hats(o)[0], exp(o["lm"]/2**16), log2(o["q"]), log2(o["qa"])), flush=True)
t = lambda o: T[o["number"]]; pairs = list(zip(ROWS, MODELS))
stated = lambda pk, eps, key, ls, clip: [65536*pk <= 4, eps[0] < -1800, eps[1] < -40, key < two(-124), ls < two(-20), clip <= .5]
check("J p_ok is at most 4 on 1,280 places, eps_1 under 2^-1800, eps_n under 2^-40, the check's terms under 2^-124 with 40 levels and the factor ng, Lambda_s under 2^-20, the clipped mass under 1/2", every(lambda o: all(stated(*t(o)[5:], t(o)[2], t(o)[4], t(o)[1][4]))))
o = ROWS[-1]; narrow = smoothing(dict(ROWS[2], **{b: ROWS[2][b]*2 for b in ("b1", "ba", "bb")}))
check("control seen to fail: a bound on the score higher by 1%, nonces of half the variance, a term at nu_Z four times larger, 2^8 times the attempts, and a shift twenty times nu_Z",
      not any(stated(p_ok(dict(o, s0=o["s0"]*101//100)), narrow, t(o)[2] + 3*two(-126), lambda_s(dict(o, qa=o["qa"] << 8)), costs(400*t(o)[0][0][-1], o["lm"]*two(-16), t(o)[1][1], 1, 0, two(-57))[0])))
check("the bits lost stay within the target, and the widths that the budgets leave reach a rated pair at its digits", all(t(o)[3] <= md["lost"] and level(hats(o)[0], md["lost"]) for o, md in pairs))
check("control seen to fail: M lower by 1% in its logarithm, twice the attempts and responses, or a pick among one candidate less", all(terms(dict(o, **k), md["passing"], *t(o)[5:])[3] > md["lost"] for o, md in pairs for k in [dict(lm=o["lm"]*99//100), dict(q=2*o["q"], qa=2*o["qa"])] + [dict(nk=o["nk"] - 1)]*(o["nk"] > 1)))
check("control seen to fail: budgets higher by a tenth, or pieces narrower by 3% in variance, leave widths under the pair", not any(level(hats(dict(o, **k))[0], md["lost"]) for o, md in pairs for k in [{x: o[x]*97//100 for x in ("p1", "p2", "x1", "x2")}]*(o["f1"] > 512) + [dict(big1=o["big1"]*11//10, big2=o["big2"]*11//10)]*(o["f1"] < 990)))
x = max(md["lost"] + flip(o) for o, md in pairs); check("bits lost and flip sum to at most %.1f, under the 5.3 bits of room in core-SVP and the 7.7 in gates; control seen to fail: M within 0.1%% of ng / nk" % (ceil(10*x)/10), x < 5.3 and all(md["lost"] + flip(dict(o, lm=int(2**16*log(o["ng"]/o["nk"]*1.001)))) > 7.7 for o, md in pairs if o["ng"] == o["nk"] + 1))
def bounds(o, scale):
    x, p, _ = t(o)[0]; c = o["counts"] + [0]*(40 - len(o["counts"]))
    return [binom.logcdf(c[z], o["nc"], float(p[z])*scale) + min(0, float(mp.ln2 + omega0(o) - o["chi"]*x[z] - mp.log(p[z]*scale))) <= -(130 + ell(o))*log(2) + 1e-6 for z in range(40)]
check("each p_z meets its condition at 130 + l_c on the exact binomial tail; control seen to fail: each p_z lower by 3%", every(lambda o: all(bounds(o, 1))) and every(lambda o: not any(bounds(o, .97))))
old = lambda o, free: log2(256*holders(o)*o["qa"]) + 128.01 - 4*free; x = max(old(o, 1536 - 5*o["m"]) for o in ROWS)
check("eps_2 is under 2^%d beside Q_a 2^-500, at Q_h = 2^128 and 256 candidates; control seen to fail: with top bits closed on 40 places alone" % ceil(x), x < -500 and min(old(o, 40) for o in ROWS) > -128)
holds = lambda o: o["big1"] >= 256*(48.01*(o["q"] + 5*sqrt(o["q"])) + 16*o["ns"]*1960) and o["big2"] >= 48*heavy(o)*(o["q"] + 6*sqrt(o["q"])) + 16*o["ns"]*1960*o["bb"]
check("on uniform fit challenges the budgets hold the mean charge of Q responses on a scored row, their spread and the slots of 16 sessions", every(holds, KEPT)); check("control seen to fail: at Q higher by 1%", spoil(holds, KEPT, q=lambda o: o["q"]*101//100))
o, Q = ROWS[1], 3000; U, M = 0, np.zeros((256, 256))
for c in terms48(Q): C = np.concatenate([-c, c])[256 + np.arange(256)[:, None] - np.arange(256)[None]]; I_ = C[rng.choice(256, o["m"], replace=False)]; U = U + abs(ROOTS @ c)**2; M += o["ba"]*C.T @ C + (o["bb"] - o["ba"])*I_.T @ I_
x = (U.max()/48 - Q)/sqrt(Q), (np.linalg.eigvalsh(M)[-1]/48/heavy(o) - Q)/sqrt(Q); check("%d random pairs spread by %.1f and %.1f sqrt Q, under 5 and 6; control seen to fail: a room of 1" % (Q, *x), 1 < x[0] < 5 and 1 < x[1] < 6)
hidden = lambda o, g: 4*g + 6*comb(g, 2) + 2 + sum(comb(g, k) for k, _, _ in o["sizes"])
added = lambda runs: (max(runs*t(o)[2]/md["passing"] for o, md in pairs if fixed(o)), max(runs*t(o)[2] + hidden(o, holders(o))*two(-104) for o in ANY)); x = added(2**24)
check("at Q_g = 2^24 the check adds 2^%.1f for a fixed set, and with the guesses of 32-byte secrets 2^%.1f for any set; control seen to fail: 2^30 runs pass 2^-99 and 2^-95" % (lg(x[0]), lg(x[1])), x[0] < two(-99) < added(2**30)[0] and x[1] < two(-95) < added(2**30)[1])

print("8. sizes and prices on the stored rates\n  row: lenA, lenB | draws per nonce, chance to keep at the lower variances | admitted, named, kept and decoded, combined | attempts | kB sent, received | rounds | signatures from Q and from Q_a over the cap")
use = {}
for o, md in pairs:
    t_, lA, lB, n = o["t"], len_a(o), len_b(o), normalisers(o); dB = G//o["l"]//o["ratio"]; bits_, tags, own = 2*ceil(o["k"]/8), 32*(t_ - 1)*(not fixed(o)), float(n[4])
    keep = own**t_*(1 - 2*ndtr(-o["fine"]/2*dB/sqrt(t_*(2**40/o["ba"] - 2**40/o["bb"]))))**(5*o["m"])
    s = RC.session(keep*md["admitted"]*md["named"]*exp(-t_*o["lm"]/2**16), md["combined"], o["k"], o["ns"], lA + lB*md["named"]*own, 3057 if fixed(o) else 3216, 304 + tags + bits_ - o["k"]/4, 1); use[o["number"]] = s[3]*2**md["cap"], s[2]*2**md["cap"]
    down = s[6]*(73 + 137 + 73 + 74 + 73 + 8*(not fixed(o)) + 224*t_ + tags + (lA + (lB*own**t_ + 2)*md["named"])*o["k"] + bits_) + 75*s[3]      # a vector for each kept attempt, a sum for each live one
    print("  %d: %d, %d | %.2f, %.2f | %.3f, %.3f, %.3f, %.3f | %.2f | %.1f, %.1f | %.1f | %.3f, %.3f" % (o["number"], lA, lB, 1/n[3][0], n[3][1], md["admitted"], md["named"], keep, md["combined"], s[2], s[0]/1e3, down/1e3, s[1], o["q"]/use[o["number"]][0], o["qa"]/use[o["number"]][1]))
serves = lambda o: o["q"] >= use[o["number"]][0] and o["qa"] >= use[o["number"]][1]
check("on these rates both counts serve the cap", every(serves)); check("control seen to fail: Q lower by 4%, or Q_a lower by 4%", spoil(serves, q=lambda o: o["q"]*96//100) and spoil(serves, qa=lambda o: o["qa"]*96//100))
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
