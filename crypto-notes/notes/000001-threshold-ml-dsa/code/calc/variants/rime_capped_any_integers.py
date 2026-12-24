"""Checks the rows in integers of specs/rime-capped-any.md against the conditions of Theorem 1 in proofs/rime-capped-any.md.

Run: python3 rime_capped_any_integers.py   (about one minute)
It makes nothing. It reads the rows from _rime_capped_any_integers.json, compares them with the specification, and tests each condition with roundings
to the safe side. Three kinds of stored values enter: the divergences and ranges of Rime's sampler (rime/sampler.py on the listed variances; one divergence is computed again), the chance
that all rests pass the check (rime_capped_any_pass.py sets it beside an estimate by splitting), and the rates of honest runs (rime_capped_any_rates.py). The last two move bits lost and prices, and not the theorem. Each group of checks has a control that fails.
Rounds count from the message on, with spare sessions ready for the repeats, and bytes received leave out the context and the message.
"""
import importlib
import json
import re
import sys
from itertools import combinations
from math import exp, hypot, isqrt, log
from pathlib import Path

from scipy.special import ndtr, rel_entr
from scipy.stats import binom

from _rime_capped_any_bound import *
from _rime_capped_mirror import *

HERE, ok = Path(__file__).resolve().parent, []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
DATA = json.loads((HERE/"_rime_capped_any_integers.json").read_text()); ROWS, MODELS, GAUSS = DATA["rows"], DATA["models"], {v: (d, r) for v, d, r in DATA["gauss"]}
GRID, KEPT = [o for o in ROWS if not stock(o)], [o for o in ROWS if ledger(o)]
every = lambda f, rows=ROWS: all(f(o) for o in rows)
spoil = lambda f, rows=ROWS, **k: not any(f(dict(o, **{n: g(o) for n, g in k.items()})) for o in rows)      # each row fails once it is changed

print("1. the same integers in the data and the specification")
ints = lambda s: [int(x.replace("_", "")) for x in re.findall(r"-?\d[\d_]*", s)]
def printed(text):
    out = [dict(number=o["number"]) for o in ROWS]; name = dict(T="t", N="n", X1="p1", X2="p2", R1="x1", R2="x2", B1="big1", B2="big2", **{"L'": "ratio", "L''": "fine"})
    for head, body in re.findall(r"```text\nrow +([^\n]*)\n(.*?)```", text, re.S):
        names = [name.get(n, n.lower()) for n in head.split()]; last = names[-1] in ("counts", "sizes"); k = len(names) - last
        for line in body.splitlines():
            v = line.split(None, k + 1); d = out[int(v[0]) - 1]; d.update(zip(names, map(int, v[1:k + 1]))); tail = (v + [""])[k + 1]
            if last: d[names[-1]] = ints(tail) if names[-1] == "counts" else [[x[0], x[1], x[2:]] for x in map(ints, tail.split(";")) if x]
    return out
md = (HERE.parents[2]/"specs/rime-capped-any.md").read_text()
check("the specification's tables equal the data", printed(md) == ROWS)
check("control seen to fail: one changed digit", printed(md.replace(str(ROWS[2]["lm"]), str(ROWS[2]["lm"] - 1))) != ROWS)

print("2. sharings: T of N | the sum of precisions | m_0 | den | rests of a party, l_c")
def direct(o):
    """m_0 from the definition: the weight of each piece and of each noise in the rest of party 1 among the signers 1 to T."""
    T, N = o["t"], o["n"]; S, sq = set(range(1, T + 1)), 0; groups = [(set(g), v, Fr(ws[len(S & set(g)) - 1], 2**12)) for k, v, ws in o["sizes"] for g in combinations(range(1, N + 1), k) if 1 in g]
    for U in map(set, combinations(range(2, N + 1), T - 1)): sq += (Fr(1, len(S - U)) - sum(a for g, _, a in groups if not g & U))**2
    return sq*(Fr(o["gam"], 256) or 1) + sum(Fr(v, 256)*a*a for _, v, a in groups)
for o in {(o["t"], o["n"], o["gam"]): o for o in ROWS}.values(): print("  %d of %d%s | %.5f | %.4f | %d 2^12 | %d, %d" % (o["t"], o["n"], ", stock"*stock(o), precision(o), m0(o), den(o) >> 12, sets(o), ell(o)))
shared = lambda o: o["n"] > o["t"] and precision(o) <= 1 and all(1 <= k <= o["n"] - o["t"] and len(w) == min(k, o["t"]) for k, _, w in o["sizes"]) and [k for k, _, _ in o["sizes"]] == sorted({k for k, _, _ in o["sizes"]}) \
    and all(den(o) % h == 0 for h in range(1, most(o) + 1)) and (not stock(o) or (o["sizes"], o["p1"], o["p2"], o["a1"], o["a2"], o["nr"]) == ([], 0, 0, 0, 0, 0) and not ledger(o))
check("precisions sum to at most 1, groups have at most N - T parties, and stock rows have no groups, no test of norms and no ledger", every(shared)); check("control seen to fail: gamma lower by 2^-7", spoil(shared, GRID, gam=lambda o: o["gam"] - 2))
exact = lambda o: direct(o) == m0(o) and rest(o) == [o["x1"], o["x2"]]
check("m_0 by classes equals m_0 by the definition, and R_b is 2^20 m_0 sigma_b^2 rounded up", every(exact)); check("control seen to fail: one weight higher by 2^-12", spoil(exact, GRID, sizes=lambda o: [[k, v, [w[0] + 1] + w[1:]] for k, v, w in o["sizes"]]))
steps = lambda o: all(p >= 2**20 + 32*a for p, a in ((o["p1"], o["a1"]), (o["p2"], o["a2"])))
check("sigma_b^2 is at least 1 + 2 theta_b m_0 sigma_b^2 on grid pieces", every(steps, GRID)); check("control seen to fail: sigma_2 at 1", spoil(steps, GRID, p2=lambda o: 2**20))

print("3. grids, normalisers and ranges")
shape = lambda o: G % (o["l"]*o["ratio"]) == 0 and G//o["l"] % 2 == 0 and o["ba"] < o["bb"] and 1 <= o["ns"] <= min(4, o["k"]) and o["k"] < 2**16 and o["m"] <= 40 and o["fine"] <= 256 and o["lm"] > 0 and o["counts"][-1] == 0 \
    and 0 not in o["counts"][:-1] and len(o["counts"]) <= 30 and 2**15 <= o["fm"] < 2**16 and 16*o["l"] > 4*o["ha"] and o["ha"]*o["ratio"] + o["hb"] + 3 <= 2*o["fine"] and o["cap"] < 2**12 \
    and (0 < o["f1"] < 1024 and 0 < o["f2"] < 1024 if ledger(o) else o["big1"] == o["big2"] == 0)
check("L L' divides 2 gamma_2, V_A > V_B, slots, levels and shares lie in range", every(shape)); check("control seen to fail: L = 35", spoil(shape, l=lambda o: 35))
def upper(o): n = normalisers(o); return n[0]**1536 >= 1 + two(-20) and min(n[1])**(6*o["m"]) >= 1 + two(-20)
lower = lambda o: min(normalisers(o)[2]) >= mpf(6)/100
check("N_A^1536 and N_B^6m pass the bounds on the normalisers by 1 + 2^-20, and both chances to keep are 0.06 or more", every(upper) and every(lower))
check("control seen to fail: cA or cB higher by 2^-26, or cA lower by 2^-8", spoil(upper, ca=lambda o: o["ca"] + (o["ca"] >> 26)) and spoil(upper, cb=lambda o: o["cb"] + (o["cb"] >> 26)) and spoil(lower, ca=lambda o: o["ca"] - (o["ca"] >> 8)))
reach = lambda v: ceil(GAUSS["%d/%d" % v][1]*sqrt(v[0]/v[1])) + 1
def sizes_of(o):
    """Bounds on a scaled rest before and after the check, on the exponent e', on the sides of the test of norms, and on an answering share."""
    d, dA = den(o), G//o["l"]; n = (o["ha"] + 1)*dA; far = n + (o["hb"] + 1)*dA//o["ratio"]; x = [d*(2**o[b] + 1) for b in ("nb1", "nb2")]; W = [49*v for v in x]; y = reach((2**40, o["b1"])); p, gr = classes(o)
    piece = 4096 if stock(o) else reach(draws(o)[0]); noise = {v: reach((v*o["p1"], 256)) for _, v, _ in o["sizes"]}; raw = d*(sum(c*abs(w) for c, w in p)*piece + sum(c*abs(w)*noise[v] for _, v, c, w in gr))
    e = 2**21*d*(o["f1"]*o["b1"]*1280*y*W[0] + o["f2"]*o["bb"]*1536*far*W[1]) + o["f1"]**2*o["b1"]*1280*W[0]**2 + o["f2"]**2*o["bb"]*1536*W[1]**2 + 2**65*o["lm"]*d*d
    return raw, max(W), e, max(o["a1"]*o["x2"]*1280*x[0]**2 + o["a2"]*o["x1"]*1536*x[1]**2, o["nr"]*o["x1"]*o["x2"]*d*d), sets(o)*(piece//1024 + 1), n
def ranges(o):
    raw, W, e, norm, share, n = sizes_of(o); be = slopes(o)
    return all(g.KAP < 2**128 and g.D < 2**29 and g.N*g.D + g.e == g.e*q < 2**41 and (g.D + 2*g.e)**2 < 2**62 and g.e*(2*(g.h + 1)*g.D + 3*g.e) < 2**62 and b["y"] < mp.ln2 and b["tau"] <= two(-8) and b["kd"] < 2
               for g, b in ((Grid(o, 0), round_bound(o, 0)), (Grid(o, 1), round_bound(o, 1)))) and 2**13 < o["bb"] - o["ba"] and o["ba"]*n < o["bb"]*q and o["nb2"] <= 15 and raw < 2**29*den(o) and W < 2**62 and e < 2**126 and norm < 2**126 \
        and 49*share < 2**30 and max(1280*(49 << o["nb1"])**2, 1536*(49 << o["nb2"])**2) < 2**63 and max(be) < 2**40 and max(be)*490*256 < 2**62 and o["chi"]*2**20 < 2**64 and max(o["b1"]*o["x1"], o["bb"]*o["x2"]) < 2**64 and (den(o) >> 12)**2 < 2**14 \
        and max(o["big1"], o["big2"], o["qa"], o["q"]) < 2**60 and 3*o["nc"] < 2**30 and (not ledger(o) or 50*o["q"] < 2**31 and (49*o["ba"] + o["m"]*o["bb"])*o["q"] < 2**60)
check("the arguments of Exp and all integers lie in the stated widths (e' under 2^%d, the test of norms under 2^%d)" % tuple(max(int(sizes_of(o)[i]).bit_length() for o in ROWS) for i in (2, 3)), every(ranges))
check("control seen to fail: bounds on coefficients eight bits wider", spoil(ranges, nb1=lambda o: o["nb1"] + 8))
sys.path.insert(0, str(HERE.parent/"rime")); S = importlib.import_module("sampler")
def fits(o): v = draws(o); return 2**40 <= 496*4**12*o["b1"] and all(a[0] <= 496*4**12*256 and b[0] <= 496*4**10*256 and 20*sum(S.ladder(*a)) + 24*sum(S.ladder(*b)) <= 3151 for a, b in zip(v[::2], v[1::2]))
check("pieces, noises and first parts lie in the range of the sampler", every(fits)); check("control seen to fail: second parts 200 times wider in variance", spoil(fits, GRID, p2=lambda o: 200*o["p2"]))
short = lambda M, n, N: -N*(rel_entr(n/N, top(M)/256) + rel_entr(1 - n/N, 1 - top(M)/256))/log(2) if n/N < top(M)/256 else 0.0      # Chernoff's bound, log2
worst = lambda r: max(short(M, n, r(M, n)) for o in ROWS for M, n in ((o["l"], 1536*o["k"]), (o["fine"], 6*o["m"]*o["k"]), (9, 2816)))
check("Digits runs out with chance at most 2^%d" % ceil(worst(room)), worst(room) < -120); check("control seen to fail: with a quarter of the margin", worst(lambda M, n: 256*n//top(M) + 2*isqrt(n) + 16) > -120)
def out_of_bytes(m, room=400):
    need = [i + 1 for i in range(207, 256)] + [i + 1 for i in range(256 - m, 256)]*6
    return min(sum(log(a/256*exp(t)/(1 - (1 - a/256)*exp(t))) for a in need) - t*(room + 1) for t in np.arange(.05, -log(1 - min(need)/256), .05))/log(2)
some = lambda room: max(out_of_bytes(o["m"], room) + log2(o["nc"]*o["n"]) for o in ROWS); x = some(400)
check("some sample of a key check runs out of bytes with chance at most 2^%d, under 2^-60 (this moves the chance to pass alone)" % ceil(x), x < -60); check("control seen to fail: with 396 bytes in place of 400", some(396) > -60)

print("4. samplers: log2 of delta, the mass outside the window, the least failing mass and the bound on the divergence; the largest value at 24 centres")
rng, total, near, seen = np.random.default_rng(1), [], [], {}
for o in ROWS:
    for fine in (0, 1):
        key = (fine, o["ba"], o["l"], o["ha"], o["ca"]) + (o["bb"], o["hb"], o["cb"])*fine
        if key in seen: continue
        b, g = round_bound(o, fine), Grid(o, fine); end = g.N*g.D + g.e
        at = [0, 1, g.D//2, g.D - 1, g.D, 3*g.D + 7, (g.h - 1)*g.D, g.h*g.D - 1, end - 1, end - g.e, end - g.e - 1, end - g.D, end - g.D - g.e, end - 2*g.D - 3, end - g.h*g.D, end - (g.h + 1)*g.D] + [int(v) for v in rng.integers(0, end, 8)]
        v = [round_direct(g, A) for A in at]; near.append(max(x[0] for x in v) <= b["div"] and max(x[1] for x in v) <= b["delta"]); seen[key] = b["div"], "%.1f, %.1f, %.1f, %.1f; %.1f" % (*(lg(b[k]) for k in ("delta", "mu", "phi", "div")), lg(max(x[0] for x in v)))
    c, f = seen[0, o["ba"], o["l"], o["ha"], o["ca"]], seen[1, o["ba"], o["l"], o["ha"], o["ca"], o["bb"], o["hb"], o["cb"]]; gy, tie = two(GAUSS["%d/%d" % (2**40, o["b1"])][0]), 2*64*comb(20, 4)*two(-144 + 22)
    total.append((max(c[0], f[0], gy), 2**10*(1280*gy + tie + 1536*c[0]) + 6*o["m"]*f[0], max([GAUSS["%d/%d" % v][0] for v in draws(o)], default=-999)))
    print("  row %d: coarse %s | fine %s | first part %.1f, pieces and noises %s | an attempt %.1f" % (o["number"], c[1], f[1], lg(gy), "exact" if stock(o) else "%.1f" % total[-1][2], lg(total[-1][1])))
check("each value lies under 2^-80, an attempt under 2^-59 - 2^-75, and each direct value under its bound", all(a <= two(-80) and b <= two(-59) - two(-75) and c <= -80 for a, b, c in total) and all(near))
most_ = [max(v[0] for k, v in seen.items() if k[0] == fine) for fine in (0, 1)] + [two(max(GAUSS["%d/%d" % v][0] for o in ROWS for v in [(2**40, o["b1"]), *draws(o)])), max(b for _, b, _ in total)]
under = lambda *e: [v < two(x) for v, x in zip(most_, e)]
check("the stated 2^-86.2 on coarse grids, 2^-87.1 on fine ones, 2^-92.7 for first parts, pieces and noises and 2^-65 for an attempt hold; control seen to fail: each one bit lower", all(under(-86.2, -87.1, -92.7, -65)) and not any(under(-87.2, -88.1, -93.7, -66)))
check("control seen to fail: with two points less on each side of the coarse grid an attempt passes 2^-59", all(2**10*1536*round_bound(dict(o, ha=o["ha"] - 2), 0)["div"] > two(-59) for o in ROWS))
v = "%d/%d" % draws(ROWS[4])[1]; a, b = S.line(v)[0], S.line(v, 2**70)[0]; mp.prec = 300
check("a stored divergence of Rime's sampler returns (2^%.2f); control seen to fail: 2^%.0f after 2^-34 of mass moves" % (a, b), abs(a - GAUSS[v][0]) < .011 and b > -80)
gap = [mp.exp(-mpf(e)/(d*d)*two(-81)) - accept_bound(ceil_div(e, d*d))*two(-96) for d in sorted({den(o) for o in ROWS}) for e in [1, 2, d*d - 1, d*d, d*d + 1, 2**87*d*d - 1, 2**87*d*d] + [int(2**x)*d*d + 12345 for x in rng.uniform(60, 87, 60)]]
check("Accept on e' over den^2, rounded up, lies under exp(theta) by 0 to 2^%.1f, under 2^-71 and inside d_0 = 2^-57" % lg(max(gap)), min(gap) >= 0 and max(gap) <= two(-71))
check("control seen to fail: rounded down, it accepts surely at theta < 0; with an exponent higher by 2^-70 the gap passes 2^-71", accept_bound(1//2**24) == 2**96 and mp.exp(-two(-81)) - accept_bound(1 + 2**11)*two(-96) > two(-71))

print("5. admission at the exact variance of a rest, and the shift of the levels")
def true_ln(o, places, c):
    X = [float(m0(o)*s) for s in sigma2(o)]; w = np.exp(1j*np.pi*np.outer(2*np.arange(128) + 1, np.arange(256))/256); p = abs(w @ c)**2; k = lambda f, b, x: o["chi"]*f*f*b*x/2**79
    y1 = 1 + o["a1"]/2**15 - k(o["f1"], o["b1"], X[0])*p; C = np.stack([np.concatenate([-c[256 - i:], c[:256 - i]]) for i in range(256)], 1); s = 5*np.log(y1).sum()
    for row in places:
        d = np.full(256, float(o["ba"])); d[row] = o["bb"]; s += np.log(np.linalg.eigvalsh((1 + o["a2"]/2**15)*np.eye(256) - k(o["f2"], 1, X[1])*C.T @ (d[:, None]*C))).sum()/2
    return s, C, p
gaps, bare, moved, seen = [], [], [], 0
for o in ROWS:
    for _ in range(3):
        c = np.zeros(256, int); c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49); I_ = [sorted(map(int, rng.choice(256, o["m"], replace=False))) for _ in range(6)]; c_ = list(map(int, c))
        r = passes(c_) and admit_product(o, I_, spec(c_))
        if r:
            t, C, p = true_ln(o, I_, c.astype(float)); gaps.append(t - log(r[0]) - r[1]*log(2)); seen += admit(o, I_, spec(c_)); r = admit_product(o, I_, [s - 4 for s in spec(c_)]); bare.append(t - log(r[0]) - r[1]*log(2))
            u = C @ np.sign(np.cos(np.pi*(2*p.argmax() + 1)*(np.arange(256) + .3)/256))/2**11      # an error aligned with the peak of the spectrum
            moved.append(sqrt((o["f1"]**2*o["b1"]*5*u @ u + o["f2"]**2*sum(o["ba"]*u @ u + (o["bb"] - o["ba"])*u[i] @ u[i] for i in I_))/2**60)/nu_delta(o))
check("on %d pairs the product lies under the full determinant by %.3f to %.3f nats, and %d are admitted" % (len(gaps), min(gaps), max(gaps), seen), min(gaps) > 0 and max(gaps) < .2 and seen >= 45)
check("control seen to fail: with a spectrum that is low by 2^-6 it lies above", max(bare) < 0)
check("errors of 2^-11 that follow the peak of the spectrum shift by %.2f to %.2f of nu_delta; control seen to fail: a quarter of nu_delta is passed" % (min(moved), max(moved)), .25 < min(moved) and max(moved) < 1)

print("6. the theorem's terms")
print("  row: T of N, cap | J p_ok | log2 eps_1, eps_n | Omega_0, nu at the mean, nu_delta, nu_Z | log2 eps_good + eps_Z | a, R, log2 Gamma_0/a | clipped mass | all pass | bits lost, target | flip | log2 Lambda_s | sigma | upsilon | hat sigma | M | log2 Q, Q_a")
T, PK = {}, {}
level = lambda h, L: h[0] >= RC.a1_of(float(h[1])/RC.widen(L))*RC.widen(L)*(1 - 1e-9)
for o, md in zip(ROWS, MODELS):
    key = (o["l"], o["d0"], o["cap"], o["s0"]); pk = PK[key] = PK.get(key) or p_ok(o); eps = smoothing(o); lv, L, ek, lost, ls = t = terms(o, md["passing"], pk, eps); T[o["number"]] = t + (pk, eps); M = exp(o["lm"]/2**16)
    print("  %d: %d of %d%s, 2^%s | %.3f | %d, %d | %.1f, %.4f, %.5f, %.4f | %.2f | %d, %d, %.1f | %.1g | %.2f | %.3f, %.1f | %.1f | %.1f | %.2f, %.3f | %.3f, %.3f | %.4f, %.4f | %.3f | %.2f, %.2f" % (o["number"], o["t"], o["n"], ", stock"*stock(o), md["cap"] or "44 attempts", 65536*pk,
          ceil(eps[0]), ceil(eps[1]), omega0(o), sqrt(mean_shift(o)), nu_delta(o), mp.sqrt(lv[0][-1]), lg(ek), L[1], L[2], lg(L[3]/L[1]), L[4], md["passing"], lost, md["lost"], log2(1 + 1/(M - 1)), lg(ls), *(sqrt(s)/1024 for s in sigma2(o)), 1 - o["f1"]/1024, 1 - o["f2"]/1024, *hats(o)[0], M, log2(o["q"]), log2(o["qa"])), flush=True)
t = lambda o: T[o["number"]]; both = list(zip(ROWS, MODELS))
stated = lambda pk, eps, key, ls, clip: [65536*pk <= 4, eps[0] < -3400, eps[1] < -80, key < two(-124), ls < two(-12), clip <= .5]
check("J p_ok is at most 4, eps_1 under 2^-3400, eps_n under 2^-80, eps_good + eps_Z under 2^-124 with 40 levels, Lambda_s under 2^-12, the clipped mass under 1/2", every(lambda o: all(stated(*t(o)[5:], t(o)[2], t(o)[4], t(o)[1][4]))))
o7, o18 = ROWS[6], ROWS[17]; narrow = smoothing(dict(o7, **{b: o7[b]*17//16 for b in ("b1", "ba", "bb")})); long_ = terms(dict(o18, qa=o18["qa"] << 13), 1, *t(o18)[5:])
check("control seen to fail: nonces narrower by 1/17 in variance at row 7 for eps_1 and eps_n; at row 18, 2^13 times the attempts for eps_good + eps_Z, twice for Lambda_s and a shift twenty times nu_Z for the clipped mass",
      not any(stated(1, narrow, long_[2], lambda_s(dict(o18, qa=2*o18["qa"])), costs(400*t(o18)[0][0][-1], o18["lm"]*two(-16), t(o18)[1][1], 1, 0, two(-57))[0])))
check("the bits lost stay within the target, and on grid pieces the widths that g budgets leave lie on or over the line of the rows", all(t(o)[3] <= md["lost"] and (stock(o) or level(hats(o)[0], md["lost"])) for o, md in both))
check("control seen to fail: M lower by 1% in its logarithm, or twice the attempts and responses", all(terms(dict(o, **k), md["passing"], *t(o)[5:])[3] > md["lost"] for o, md in both for k in (dict(lm=o["lm"]*99//100), dict(q=2*o["q"], qa=2*o["qa"]))))
check("control seen to fail: budgets higher by a tenth, or pieces narrower by 1% in variance, leave widths under the line; a bound on the score higher by 1% passes J p_ok = 4",
      not any(level(hats(dict(o, **k))[0], md["lost"]) for o, md in both if not stock(o) for k in [dict(p1=o["p1"]*99//100, p2=o["p2"]*99//100)] + [dict(big1=o["big1"]*11//10, big2=o["big2"]*11//10)]*ledger(o)) and 65536*p_ok(dict(ROWS[0], s0=ROWS[0]["s0"]*101//100)) > 4)
def bounds(o, scale):
    x, p, _ = t(o)[0]; c = o["counts"] + [0]*(40 - len(o["counts"]))
    return [binom.logcdf(c[z], o["nc"], float(p[z])*scale) + min(0, float(mp.ln2 + omega0(o) - o["chi"]*x[z] - mp.log(p[z]*scale))) <= -(130 + ell(o))*log(2) + 1e-6 for z in range(40)]
check("each p_z meets its condition at 130 + l_c on the exact binomial tail; control seen to fail: each p_z lower by 3%", every(lambda o: all(bounds(o, 1))) and every(lambda o: not any(bounds(o, .97))))
holds = lambda o: o["big1"] >= 256*(49.01*(o["q"] + 5*sqrt(o["q"])) + 16*o["ns"]*1960) and o["big2"] >= 49*((256 - o["m"])*o["ba"] + o["m"]*o["bb"])/256*(o["q"] + 18*sqrt(o["q"])) + 16*o["ns"]*1960*o["bb"]
check("the budgets hold the mean charge of Q responses, their spread and the slots of 16 sessions", every(holds, KEPT)); check("control seen to fail: at Q higher by 1%", spoil(holds, KEPT, q=lambda o: o["q"]*101//100))
hidden = lambda o, g: 4*g + 6*comb(g, 2) + 2 + sum(comb(g, k) for k, _, _ in o["sizes"])
added = lambda runs: max(runs*t(o)[2] + hidden(o, holders(o))*two(-104) for o in ROWS); x = added(2**24)
check("with all advantages at zero the check and the guesses of 32-byte secrets add to 2^%.1f at Q_h = 2^128 and Q_run = Q_g = 2^24; control seen to fail: 2^30 runs pass 2^-95" % lg(x), x < two(-95) < added(2**30))

print("7. sizes and prices on the stored rates\n  row: lenA, lenB | draws per nonce | admitted, named, kept and decoded, combined | attempts | kB sent, received | rounds | signatures from Q and from Q_a, log2")
life, short_ = [], []
for o, md in both:
    t_, lA, lB, n = o["t"], 768 + enc_len(o["l"], 1536), enc_len(o["fine"], 6*o["m"]), normalisers(o); dB = G//o["l"]//o["ratio"]; bits_, own = 2*ceil(o["k"]/8), float(n[3])
    keep = own**t_*(1 - 2*ndtr(-o["fine"]/2*dB/sqrt(t_*(2**40/o["ba"] - 2**40/o["bb"]))))**(6*o["m"]); wide = 49*comb(o["n"], t_ - 1)*float(sigma2(o)[0])/2**20*(o["gam"]/256 or 1); c = md["fits"]*RC.pz(sqrt(t_*2**40/o["b1"] + wide))**1280
    s = RC.session(keep*md["admitted"]*md["named"]*exp(-t_*o["lm"]/2**16), c, o["k"], o["ns"], lA + lB*md["named"]*own, 16 + 3200, 5*16 + 224 + 32*(t_ - 1) + bits_ - o["k"]/4, 1); last = lambda Q: min(Q/s[3], o["qa"]/s[2])/2**md["cap"] if md["cap"] else Q/s[3]*s[2]/o["qa"]; life.append(last(o["q"])); short_.append(last(.95*o["q"]))
    down = s[6]*(5*73 + 8 + 1 + 224*t_ + 32*(t_ - 1) + (lA + (lB*own**t_ + 2)*md["named"])*o["k"] + bits_) + 75*s[3]      # a vector for each kept attempt, a sum for each live one
    print("  %d: %d, %d | %.2f | %.3f, %.3f, %.3f, %.3f | %.2f | %.1f, %.1f | %.1f | %.2f, %.2f" % (o["number"], lA, lB, 1/n[2][0], md["admitted"], md["named"], keep, c, s[2], s[0]/1e3, down/1e3, s[1], log2(o["q"]/s[3]), log2(o["qa"]/s[2])))
check("on these rates both counts serve the cap, and at 2^44 attempts the responses last as long as the attempts", min(life) >= 1); check("control seen to fail: with Q lower by 5%", max(short_) < 1)
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
