"""Checks the rows in integers of specs/rime-earned.md against the conditions of Theorems 1 and 4, Lemma 2 and Proposition 3 in proofs/rime-earned.md and of the theorems that they change.

Run: python3 rime_earned_integers.py   (about three minutes)
It makes nothing. It reads the rows from _rime_earned_integers.json, compares them with the specification and the crate, and tests each condition with roundings to the safe side.
Three kinds of stored values enter: the divergences and ranges of Rime's sampler (rime/sampler.py on the listed variances; one divergence is computed again), the chance to pass the key check,
and the rates of honest runs (rime_earned_maker.py forms or traces the rows, this chance and these rates). The last two move bits lost and prices, and not the theorem. The prices of the lattice instances are those that the proof prints. Each group of checks has a control that fails.
Rounds count from the message on, with spare sessions ready for the repeats, and bytes received leave out the context, the message and Expire.
"""
import importlib
import json
import re
import sys
from itertools import combinations
from math import exp
from pathlib import Path

from scipy.special import ndtr, rel_entr
from scipy.stats import binom

from _glaze_groups import key_of
from _rime_capped_bound import exp_error
from _rime_capped_mirror import accept_bound
from _rime_earned_bound import *

HERE, ok = Path(__file__).resolve().parent, []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
DATA = json.loads((HERE/"_rime_earned_integers.json").read_text()); ROWS, MODELS, GAUSS = DATA["rows"], DATA["models"], {v: (d, r) for v, d, r in DATA["gauss"]}
ONE_SET, PIECES, GROUPS, CHECKED, BARE, PICK = ([o for o in ROWS if f(o)] for f in (fixed, pieces, groups, lambda o: o["nc"], lambda o: not o["nc"], lambda o: o["nk"] < o["ng"]))
every = lambda f, rows=ROWS: all(f(o) for o in rows)
spoil = lambda f, rows=ROWS, **k: not any(f(dict(o, **{n: g(o) for n, g in k.items()})) for o in rows)      # each row fails once it is changed
drawn = lambda o: [(o["x1"], 1), (o["x2"], 1)] if fixed(o) else AB.draws(o) if pieces(o) else []      # copies on small groups are priced with that key
gauss = lambda v: GAUSS["%d/%d" % v]

print("1. the same integers in the data, the crate and the specification")
ints = lambda s: [int(x.replace("_", "")) for x in re.findall(r"-?\d[\d_]*", s)]
def crate(text):
    a, b, c = (ints(text[text.index(n):].split("= [", 1)[1].split("];")[0]) for n in ("const ROWS", "const COUNTS", "const SIZES")); R = len(a)//49; w = len(b)//R; sz = [c[i:i + 9] for i in range(0, len(c), 9)]
    return [dict(zip(ORDER, a[49*i:49*i + 49]), sizes=[[k, v, ws[:min(k, a[49*i + 3])]] for r, k, v, *ws in sz if r == a[49*i]], counts=b[w*i:w*i + b[w*i:].index(0) + 1]) for i in range(R)]
NAMES = dict(zip("kind format T N h b1 bW bA bB L0 L L' L'' m hW hA hB cW cA cB d0 cap S0 ng nk nl pk sq K D C lm R1 R2 X1 X2 gam nb1 nb2 chi a1 a2 nr fm fe nc lv dl".split(), ORDER[1:]))
def printed(text):
    out = {o["number"]: dict(dict.fromkeys(ORDER, 0), number=o["number"], sizes=[], counts=[0]) for o in ROWS}
    for head, body in re.findall(r"~~~text\nrow +([^\n]*)\n(.*?)~~~".replace("~", chr(96)), text[text.index("## 3. Rows"):text.index("**Rows for tests**")], re.S):
        names = [NAMES.get(n, n) for n in head.split()]; last = names[-1] in ("counts", "sizes"); k = len(names) - last
        for line in body.splitlines():
            v = line.split(None, k + 1); d = out[int(v[0])]; d.update(zip(names, map(int, v[1:k + 1])))
            if last and len(v) > k + 1: d[names[-1]] = ints(v[k + 1]) if names[-1] == "counts" else [[x[0], x[1], x[2:]] for x in map(ints, v[k + 1].split(";"))]
    return list(out.values())
rs, md = ((HERE.parents[k]/f).read_text() for k, f in ((1, "rime-earned/src/rows.rs"), (2, "specs/rime-earned.md")))
check("the tables of the crate and of the specification equal the data", crate(rs) == ROWS and printed(md) == ROWS)
check("control seen to fail: one changed digit in each", crate(rs.replace(str(ROWS[1]["bb"]), str(ROWS[1]["bb"] + 1))) != ROWS and printed(md.replace(str(ROWS[2]["lm"]), str(ROWS[2]["lm"] - 1))) != ROWS)

print("2. keys: row | T of N | m_0 | den | rests of a party, l_c")
def on_groups(o):
    """m_0 in each part, from the integer variances and the weights of the class."""
    k = key_of(o["t"], o["n"], o["h"]); w = k.weights(o["t"]); return [sum(c*w[p]**2*Fr(k.steps(p[0], r/1000), 1024)/Fr(r, 1000)**2 for p, c, _ in k.terms(o["t"])[1]) for r in (o["p1"], o["p2"])]
m0 = lambda o: 1 if fixed(o) else AB.m0(o) if pieces(o) else max(on_groups(o))
for o in ROWS: print("  %d | %d of %d | %.4f | %d | %d, %d" % (o["number"], o["t"], o["n"], m0(o), den(o), sets(o), ell(o)))
shared = lambda o: AB.precision(o) <= 1 and all(1 <= k <= o["n"] - o["t"] and len(w) == min(k, o["t"]) for k, _, w in o["sizes"]) and all(den(o) % h == 0 for h in range(1, most(o) + 1)) and (not o["nc"] or all(p >= 2**20 + 32*a for p, a in ((o["p1"], o["a1"]), (o["p2"], o["a2"]))))
check("on replicated pieces the precisions sum to at most 1, groups have at most N - T parties, and with a check sigma_b^2 is at least 1 + 2 theta_b m_0 sigma_b^2", every(shared, PIECES)); check("control seen to fail: gamma lower by 2^-7", spoil(shared, PIECES, gam=lambda o: o["gam"] - 2))
def direct(o):
    """m_0 from the definition at 7 of 10: the weight of each piece and of each noise in the rest of party 1 among the signers 1 to T."""
    T, N = o["t"], o["n"]; S, sq = set(range(1, T + 1)), 0; gr = [(set(g), v, Fr(ws[len(S & set(g)) - 1], 2**12)) for k, v, ws in o["sizes"] for g in combinations(range(1, N + 1), k) if 1 in g]
    for U in map(set, combinations(range(2, N + 1), T - 1)): sq += (Fr(1, len(S - U)) - sum(a for g, _, a in gr if not g & U))**2
    return sq*Fr(o["gam"], 256) + sum(Fr(v, 256)*a*a for _, v, a in gr)
exact = lambda o: AB.rest(o) == [o["x1"], o["x2"]] if pieces(o) else all(x == ceil(Fr(ceil(1000*m0(o))*p*p*2**20, 10**9)) for x, p in ((o["x1"], o["p1"]), (o["x2"], o["p2"])))
check("R_b is 2^20 m_0 sigma_b^2 rounded up, on small groups at m_0 rounded up to thousandths or above it, and m_0 by classes equals m_0 by the definition at 7 of 10",
      every(exact, PIECES) and every(lambda o: all(x*10**6 >= m*p*p*2**20 for x, p, m in zip((o["x1"], o["x2"]), (o["p1"], o["p2"]), on_groups(o))), GROUPS) and direct(PIECES[0]) == AB.m0(PIECES[0]))
check("control seen to fail: one weight higher by 2^-12, or R_2 lower by 0.1% on small groups", spoil(exact, PIECES, sizes=lambda o: [[k, v, [w[0] + 1] + w[1:]] for k, v, w in o["sizes"]]) and spoil(lambda o: o["x2"]*10**6 >= on_groups(o)[1]*o["p2"]**2*2**20, GROUPS, x2=lambda o: o["x2"]*999//1000))
hat = lambda o: [sqrt(x/2**20 - 2**-18) for x in ((o["x1"], o["x2"]) if fixed(o) else (o["p1"], o["p2"]))] if not groups(o) else [o["p1"]/1000, o["p2"]/1000]
wide = lambda o: all(round(h, 3) >= w and (o["format"] == 65 or h >= w) for h, w in zip(hat(o), (5.19, 1.721) if o["format"] == 65 else (1.0, .663) if o["number"] == 9 else (.7, .45)))
check("the instances reach the widths of the proof: (5.19, 1.721) at these digits, and (1.0, 0.663) or (0.7, 0.45)", every(wide)); check("control seen to fail: pieces narrower by 0.3% in variance", spoil(wide, ROWS, **{x: lambda o, x=x: o[x]*997//1000 for x in ("x1", "x2", "p1", "p2")}))

print("3. grids, normalisers, the pick, the credit and ranges")
shape = lambda o: G % (o["l"]*o["ratio"]) == G % o["l0"] == G//o["l"] % 2 == 0 and o["bw"] <= o["ba"] < o["bb"] and o["k"] < 2**16 and o["fine"] <= 256 and o["lm"] > 0 and o["counts"][-1] == 0 and 0 not in o["counts"][:-1] and len(o["counts"]) <= 30 \
    and 2**15 <= o["fm"] < 2**16 and 16*o["l"] > 4*o["ha"] and 16*o["l0"] > 4*o["hw"] and o["cap"] < 2**12 and o["t"] <= 32 and (o["nc"] > 0 or o["a1"] == o["a2"] == o["nr"] == o["lv"] == o["dl"] == o["nb1"] == o["nb2"] == 0) and (o["nc"] > 0 or not fixed(o)) and (o["nc"] == 0 or not groups(o))
check("L L' and L0 divide 2 gamma_2, V_W >= V_A > V_B, levels lie in range, a fixed set has a check, and a row with no check has theta = 0", every(shape)); check("control seen to fail: L = 35, L0 = 35, bW over bA, or a1 = 1 with no check", spoil(shape, l=lambda o: 35) and spoil(shape, l0=lambda o: 35) and spoil(shape, bw=lambda o: o["ba"] + 1) and spoil(shape, BARE, a1=lambda o: 1))
listed = lambda o: o["nc"] < 2**40 and o["m"] <= 41 and o["nb2"] <= 15 and (o["nb2"] >= 10 or not fixed(o)) and all((G//o[l])**2*o[b] < 2**42*mp.ln2 for l, b in (("l", "ba"), ("l0", "bw"))) and o["ha"]*o["ratio"] + o["hb"] + 3 <= 2*o["fine"] and o["bb"] - o["ba"] > 2**13 \
    and 1 <= o["nk"] <= o["ng"] <= 16 and o["ng"] <= o["listed"] <= 4096 and 1 <= o["price"] and max(o["k"], 4*o["price"]) <= o["ceiling"] < 2**32
past = dict(nc=lambda o: 2**40, m=lambda o: 42, nb2=lambda o: 16, bw=lambda o: int(2**42*mp.ln2/(G//o["l0"])**2) + 1, fine=lambda o: (o["ha"]*o["ratio"] + o["hb"])//2 + 1, bb=lambda o: o["ba"] + 2**13, ng=lambda o: 17, listed=lambda o: 4097, ceiling=lambda o: max(o["k"], 4*o["price"]) - 1)
check("the widths that the specification lists: nc < 2^40, m <= 41, nb2 <= 15, d^2 < 4 ln 2 V on both coarse grids, hA L' + hB + 3 <= 2 L'', bB - bA > 2^13, nk <= ng <= 16, nl <= 4,096 and C >= max(K, 4 D)", every(listed))
check("control seen to fail: nine of them at the first value past the bound, where the value before holds", all(spoil(listed, **{n: g}) and every(lambda o: listed(dict(o, **{n: g(o) + (1 if n in ("fine", "bb", "ceiling") else -1)}))) for n, g in past.items()))
def upper(o): n = normalisers(o); return min(n[:2]) > 1 and n[0]**(256*scored(o))*n[1]**256 >= 1 + two(-20) and n[2]**(scored(o)*o["m"]) >= 1 + two(-20)
lower = lambda o: min(normalisers(o)[3]) >= mpf(6)/100
check("the products of N_A and N_W over all places, and of N_B over the refined ones, pass the bounds on the normalisers by 1 + 2^-20, and the chance to keep is 0.06 or more", every(upper) and every(lower))
check("control seen to fail: cA, cW or cB higher by 2^-25, or cW lower by 2^-6", all(spoil(upper, **{c: lambda o: o[c] + (o[c] >> 25)}) for c in ("ca", "cw", "cb")) and spoil(lower, cw=lambda o: o["cw"] - (o["cw"] >> 6)))
allowed = lambda o: o["ng"] <= o["nk"]*mp.exp(o["lm"]*two(-16)) and (o["nk"] == o["ng"] or o["nk"]*(mp.exp(o["lm"]*two(-16)) - 1) > 1)
check("ng / nk is at most M, and nk (M - 1) > 1 where nk < ng", every(allowed)); check("control seen to fail: the best of ng, or M just under ng / nk", spoil(allowed, PICK, nk=lambda o: 1) and spoil(allowed, PICK, lm=lambda o: int(2**16*log(o["ng"]/o["nk"]))))
far = lambda v: ceil(gauss(v)[1]*sqrt(v[0]/v[1])) + 1
def sizes_of(o, devs=1):
    """Bounds on a scaled rest before and after its tests, on W, on e', on the sides of the test of norms, on an answering share and on the coarse noise."""
    d, dA, t, n1, n2 = den(o), G//o["l"], terms_of(o), 256*l1(o), 256*(scored(o) + 1); n = (o["ha"] + 1)*dA; most_ = max(o["bb"]*(n + (o["hb"] + 1)*dA//o["ratio"]), o["bw"]*(o["hw"] + 1)*(G//o["l0"])); y = far((2**40, o["b1"]))
    x = [d*(2**o[b] + 1) for b in ("nb1", "nb2")] if o["nc"] else [d*rb(o[r])*devs for r in ("x1", "x2")]; W = [t*v for v in x]; raw, share = 2**24, 2**(o["nb1"] - 10)
    if pieces(o): p, gr = AB.classes(o); piece = far(AB.draws(o)[0]); raw = d*(sum(c*abs(w) for c, w in p)*piece + sum(c*abs(w)*far((v*o["p1"], 256)) for _, v, c, w in gr)); share = comb(o["n"] - 1, holders(o) - 1)*(piece//1024 + 1)
    if groups(o): raw, share = 2**(52 - 19), 2**19
    e = 2**11*d*(o["b1"]*n1*y*W[0] + most_*n2*W[1]) + o["b1"]*n1*W[0]**2 + o["bb"]*n2*W[1]**2 + 2**45*o["lm"]*d*d
    return raw, max(W), e, max(o["a1"]*o["x2"]*n1*x[0]**2 + o["a2"]*o["x1"]*n2*x[1]**2, o["nr"]*o["x1"]*o["x2"]*d*d), share, n, y
grids = lambda o: ((o, 0), (centred(o), 0), (o, 1))
def ranges(o, devs=1):
    raw, W, e, norm, share, n, y = sizes_of(o, devs); be, d, t = slopes(o), den(o), terms_of(o); odd = d//(d & -d)
    return all(g.KAP < 2**128 and g.D < 2**29 and g.N*g.D + g.e == g.e*q < 2**41 and (g.D + 2*g.e)**2 < 2**62 and g.e*(2*(g.h + 1)*g.D + 3*g.e) < 2**62 and b["y"] < mp.ln2 and b["tau"] <= two(-8) and b["kd"] < 2 for g, b in ((Grid(*x), round_bound(*x)) for x in grids(o))) \
        and o["ba"]*n < o["bb"]*q and raw < (2**29*d if o["nc"] else 2**61) and W < 2**62 and e < 2**126 and e < 2**106*d*d and odd < 2**16 and d*d < 2**52 and norm < 2**126 and y + t*share + o["t"]*2**20 < 2**30 \
        and max(256*l1(o)*(t << o["nb1"])**2, 256*(scored(o) + 1)*(t << o["nb2"])**2) < 2**63 and max(be) < 2**40 and max(be)*o["peak"] < 2**62 and max(o["b1"]*o["x1"], o["bb"]*o["x2"], o["a1"]*o["x2"], o["a2"]*o["x1"], o["x1"]*o["x2"], 400*o["x1"]) < 2**64 \
        and o["lv"] + 30*o["dl"] < 2**62 and (o["l"]//2 - o["d0"])**3 < 2**16 and 16*o["cap"] < 2**16
check("the arguments of Exp on three grids and all integers lie in the stated widths (W under 2^%d, e' under 2^%d, the test of norms under 2^%d)" % tuple(max(int(sizes_of(o)[i]).bit_length() for o in ROWS) for i in (1, 2, 3)), every(ranges))
check("control seen to fail: bounds on coefficients twelve bits wider with a check, or 2^28 times wider with none", spoil(ranges, CHECKED, nb1=lambda o: o["nb1"] + 12) and not any(ranges(o, 2**28) for o in BARE))
check("the range test lies at 20 deviations or within one step above, and a rest in range has entries under 40; control seen to fail: one step less", every(lambda o: all((rb(r) - 1)**2 < 400*r <= rb(r)**2 < (40 << 10)**2 for r in (o["x1"], o["x2"])), BARE) and not any((rb(o["x1"]) - 1)**2 >= 400*o["x1"] for o in BARE))
ws = lambda o: [reach(o, o[b]) for b in ("bw", "ba", "bb")] + [isqrt(6*(o["t"]*2**40//o["bw"] + 2**28))]
ramp = lambda w, top=2**17: w < G//2 and 2*w*(2**40//w) >> 32 <= 512 and tri(w, w) == 0 and tri(w, -w) <= top and all(a <= b for a, b in zip(*[[tri(w, d - s) for d in range(-w - 9, w + 9, 97)] for s in (0, 97)]))
check("Tri falls with the distance and stays in 0 to 2^17, so a score is at most 2^28; control seen to fail: a top of 2^16", every(lambda o: all(map(ramp, ws(o)))) and 2048*2**17 <= 2**28 and not ramp(ws(ROWS[1])[0], 2**16))
moves = sorted((s for r in range(6) for s in combinations(range(16), r)), key=lambda s: (sum(s) + 3*len(s), s)); cost = lambda s: sum(s) + 3*len(s)
masks = sorted((x for x in range(2**16) if bin(x).count("1") <= 5), key=lambda x: (cost([r for r in range(16) if x >> 15 - r & 1]), -x))
check("the %d sets of at most five ranks start with the empty one, and their order equals the order of masks that the crate takes; control seen to fail: rising masks" % len(moves), moves[0] == () and [tuple(r for r in range(16) if x >> 15 - r & 1) for x in masks] == moves
      and [tuple(r for r in range(16) if x >> 15 - r & 1) for x in sorted(masks, key=lambda x: (cost([r for r in range(16) if x >> 15 - r & 1]), x))] != moves)
sys.path.insert(0, str(HERE.parent/"rime")); S = importlib.import_module("sampler")
def fits(o):
    v, l, k = drawn(o), l1(o), scored(o) + 1; lanes = 4*(l + k)
    return 2**40 <= 496*4**12*o["b1"] and 196*l + 177 - 4*l + 4*l*sum(S.ladder(2**40, o["b1"])) <= 7616 and all(a[0] <= 496*4**12*a[1] and b[0] <= 496*4**10*b[1] and 48*lanes + 177 + 4*(l*sum(S.ladder(*a)) + k*sum(S.ladder(*b))) <= 1088*(lanes//8) for a, b in zip(v[::2], v[1::2]))
check("pieces, noises and first parts lie in the range of the sampler", every(fits)); check("control seen to fail: second parts 3,000 times wider in variance", spoil(fits, ONE_SET + PIECES, p2=lambda o: 3000*o["p2"], x2=lambda o: 3000*o["x2"]))
short = lambda M, n, N: -N*(rel_entr(n/N, top(M)/256) + rel_entr(1 - n/N, 1 - top(M)/256))/log(2) if n/N < top(M)/256 else 0.0      # Chernoff's bound, log2
worst = lambda r: max(short(M, n, r(M, n)) for o in ROWS for M, n in ((o["l0"], 256*o["k"]), (o["l0"], 256), (o["l"], 256*scored(o)*o["k"]), (o["fine"], scored(o)*o["m"]*o["k"])) if top(M) < 256)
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
    c, w, f = (grid(*x) for x in grids(o)); l = l1(o); gy, tie = two(gauss((2**40, o["b1"]))[0]), 2*64*comb(4*l, 4)*two(-144 + 22); pc = max([gauss(v)[0] for v in drawn(o)] or [-999])
    total.append((max(c[0], w[0], f[0], gy), 2**10*(256*l*gy + tie + 256*l*c[0] + 256*w[0]) + l*o["m"]*f[0], pc, max(c[0], w[0]), f[0], gy))
    print("  row %d: coarse %s | row 0 %s | fine %s | first part %.1f, pieces and noises %s | an attempt %.1f" % (o["number"], c[1], w[1], f[1], lg(gy), "%.1f" % pc if drawn(o) else "as on that key", lg(total[-1][1])))
check("each value lies under 2^-80, an attempt under 2^-59 - 2^-75, and each direct value under its bound", all(a <= two(-80) and b <= two(-59) - two(-75) and c <= -80 for a, b, c, *_ in total) and all(near))
most_ = [lg(max(x[i] for x in total)) for i in (3, 4)] + [max(max(lg(x[5]), x[2]) for x in total), lg(max(x[1] for x in total))]
check("the largest are 2^%.1f on coarse grids, 2^%.1f on fine ones, 2^%.1f for first parts, pieces and noises and 2^%.1f for an attempt" % tuple(ceil(10*x)/10 for x in most_), most_[3] < -60)
check("control seen to fail: with two points less on each side of the coarse grid an attempt passes 2^-59", all(2**10*1280*round_bound(dict(o, ha=o["ha"] - 2), 0)["div"] > two(-59) for o in ROWS))
v = "%d/%d" % drawn(ROWS[4])[1]; a, b = S.line(v)[0], S.line(v, 2**70)[0]; mp.prec = 300
check("a stored divergence of Rime's sampler returns (2^%.2f); control seen to fail: 2^%.0f after 2^-34 of mass moves" % (a, b), abs(a - GAUSS[v][0]) < .011 and b > -80)
def lag(o, up):
    """The least and largest gap between exp(theta) and the chance of Accept, over exponents e' at this denominator."""
    d2, g = den(o)**2, []
    for x in [1, d2 - 1, d2, d2 + 1] + [int(d2*2.0**u) + 1 for u in rng.uniform(0, 67.5, 60)]: g.append(mp.exp(-mpf(x)/(d2*two(61))) - accept_bound((ceil_div(x, d2) if up else x//d2) << 20)*two(-96))
    return min(g), max(g)
x = [lag(o, True) for o in ROWS]; check("Accept lies under exp(theta) by at most 2^%.1f, where the proof allows 2^-57; control seen to fail: with the quotient rounded down it lies above" % (ceil(10*lg(max(b for a, b in x)))/10), all(0 <= a and b <= two(-61) + two(-71) for a, b in x) and all(lag(o, False)[0] < 0 for o in PIECES + GROUPS))

print("5. admission at the exact variance, and the shift of the levels")
ROOTS = np.exp(1j*np.pi*np.outer(2*np.arange(128) + 1, np.arange(256))/256)
def short_terms(t, n): c = np.zeros((n, 256)); np.put_along_axis(c, 1 + np.argsort(rng.random((n, 255)), axis=1)[:, :t], rng.choice([-1., 1.], (n, t)), axis=1); return c
def filtered(o, c): t = terms_of(o); p = np.concatenate([abs(x @ ROOTS.T)**2 for x in np.array_split(c, 20)]); return (((p - t)**2).mean(1)/2 < o["squares"] + .5), p.max(1)
def true_ln(o, places, c, row0):
    X = [o["x1"], o["x2"]] if not pieces(o) else [float(AB.m0(o)*s) for s in AB.sigma2(o)]; p = abs(ROOTS @ c)**2; k = lambda b, x: o["chi"]*b*x/2**59
    C = np.stack([np.concatenate([-c[256 - i:], c[:256 - i]]) for i in range(256)], 1); s = l1(o)*np.log(1 + o["a1"]/2**15 - k(o["b1"], X[0])*p).sum() + np.log(1 + o["a2"]/2**15 - k(row0, X[1])*p).sum()
    for row in places:
        d = np.full(256, float(o["ba"])); d[row] = o["bb"]; s += np.log(np.linalg.eigvalsh((1 + o["a2"]/2**15)*np.eye(256) - k(1, X[1])*C.T @ (d[:, None]*C))).sum()/2
    return s, C, p
gaps, bare, other, moved, taken = [], [], [], [], 0
for o in ROWS:
    c = short_terms(terms_of(o), 400); flat, peak = filtered(o, c)
    for c in c[flat & (peak < o["peak"]/256 - .01)][:4]:
        I_ = [sorted(map(int, rng.choice(256, o["m"], replace=False))) for _ in range(scored(o))]; c_ = list(map(int, c)); r = passes(o, c_) and admit_product(o, I_, spec(c_))
        if r:
            t, C, p = true_ln(o, I_, c, o["bw"]); ln = lambda r: log(r[0]) + r[1]*log(2); gaps.append(t - ln(r)); taken += admit(o, I_, spec(c_)); bare.append(t - ln(admit_product(o, I_, [s - 4 for s in spec(c_)]))); other.append(true_ln(o, I_, c, o["ba"])[0] - ln(r))
            u = C @ np.sign(np.cos(np.pi*(2*p.argmax() + 1)*(np.arange(256) + .3)/256))/2**11/(den(o) if groups(o) else 1)      # an error aligned with the peak of the spectrum
            if nu_delta(o): moved.append(sqrt((o["b1"]*l1(o)*u @ u + o["bw"]*u @ u + sum(o["ba"]*u @ u + (o["bb"] - o["ba"])*u[i] @ u[i] for i in I_))/2**40)/nu_delta(o))
check("on %d pairs the product lies under the full determinant by %.3f to %.3f nats, and %d are admitted" % (len(gaps), min(gaps), max(gaps), taken), min(gaps) > 0 and max(gaps) < .2 and taken >= 30)
check("control seen to fail: it lies above with a spectrum that is low by 2^-6, and above the determinant of a nonce that is not wide on row 0", max(bare) < 0 and max(other) < 0)
check("rounding errors that follow the peak of the spectrum shift by %.2f to %.2f of nu_delta; control seen to fail: a fifth of nu_delta is passed" % (min(moved), max(moved)), .2 < min(moved) and max(moved) < 1)

print("6. fit challenges: format, pk, sq | share of c' that pass, p_fit")
n, share = 200000, {}
for o in ROWS:
    key = (o["format"], o["peak"], o["squares"])
    if key not in share:
        c = short_terms(terms_of(o), n); flat, peak = filtered(o, c); both_ = flat & (peak <= o["peak"]/256 - 1/256); clear = np.where(abs(peak - o["peak"]/256) > .02)[0][:150]
        share[key] = both_.mean(), all(passes(o, list(map(int, c[i]))) == both_[i] for i in clear), int(both_[clear].sum()); print("  %d, %d, %d | %.4f, %.4f" % (*key, share[key][0], share[key][0]*(terms_of(o) + 1)/512))
low = lambda o: share[o["format"], o["peak"], o["squares"]][0]*.95; fit = lambda o: low(o)*(terms_of(o) + 1)/512; kl = lambda a, b: n*(rel_entr(a, b) + rel_entr(1 - a, 1 - b))/log(2)
check("the filters in integers agree on 150 values each, and the bounds are 4.5 and 1.0, or 4.0 and 0.95, times the terms, rounded down", all(s[1] and s[2] > 3 for s in share.values())
      and every(lambda o: (o["peak"], o["squares"]) == ((int(4.5*256*terms_of(o)), terms_of(o)**2//2) if o["nc"] else (4*256*59, int((.95*59)**2/2)))))
x = min(kl(low(o)/.95, 512/(terms_of(o) + 1)/2**11) for o in ROWS), min(kl(low(o)/.95, low(o)) for o in ROWS)
check("a p_fit under 2^-11 would pass so many with chance under 2^-%d, and a share under 0.95 of the measured one under 2^-%d; control seen to fail: a measured share of 0.004" % x, x[0] > 10**4 and x[1] > 20 and kl(.004, 512/60/2**11) < 20)
few = lambda f: max(binom.cdf(o["ng"] - 1, int(o["listed"]*f), fit(o)) for o in ROWS)
check("a list holds fewer than ng fit candidates with chance at most %.0e; control seen to fail: a quarter of each list gives %.2f" % (few(1), few(.25)), few(1) < .001 < few(.25))
def out_of_bytes(need, room):
    """log2 of the chance that draws which take a byte with chances a / 256 need more than room bytes."""
    f = np.zeros(len(need) + 1); f[0] = 1; a = np.array(need)/256
    for _ in range(room): f = np.append(f[:-1]*(1 - a), f[-1]) + np.append(0, f[:-1]*a)
    return log2(f[:-1].sum())
some = lambda tries, room: max(log2(o["nc"]*o["n"]) + np.logaddexp2(tries*log2(1 - low(o)*(1 - 2**out_of_bytes(range(256 - terms_of(o), 256), 128))), out_of_bytes(list(range(257 - o["m"], 257))*scored(o), room)) for o in CHECKED)
check("some sample of a key check runs out of tries or bytes with chance at most 2^%d (this moves the chance to pass alone)" % ceil(some(256, 408)), some(256, 408) < -35); check("control seen to fail: with 128 tries, or with 350 bytes for the sets", some(128, 408) > -35 and some(256, 350) > -35)

print("7. the theorem's terms at 2^44 attempts")
print("  row: T of N | J p_ok | log2 eps_1, eps_n | chi nu^2, Omega_0 | nu at the mean, nu_delta, nu_Z | log2 of the key's terms | a, R, log2 Gamma_0/a | clipped mass | pass | bits lost, target | flip; ST | log2 Lambda_s | M, in the proof's table")
T, PK = {}, {}
st = lambda o, t: t[3] + (RE.ST[o["format"]] - PRICE(o))*(1/(t[1][1]*(1 - 1/t[1][2])) + 2**-14) + flip(o)
for o, md in zip(ROWS, MODELS):
    key = (o["format"], o["l"], o["d0"], o["cap"], o["s0"]); pk = PK[key] = PK.get(key) or p_ok(o); eps = smoothing(o); lv, L, ek, lost, ls = t = terms(o, md["passing"], pk, eps); T[o["number"]] = t + (pk, eps)
    print("  %d: %d of %d | %.3f | %d, %d | %.0f, %.1f | %.4f, %.1e, %.4f | %.2f | %d, %d, %.1f | %.1g | %.2f | %.3f, %.1f | %.1f; %.1f | %.1f | %.3f, %.3f" % (o["number"], o["t"], o["n"], 65536*pk, ceil(eps[0]), ceil(eps[1]), o["chi"]*mean_shift(o), omega0(o),
          sqrt(mean_shift(o)), nu_delta(o), mp.sqrt(lv[0][-1]), lg(ek), L[1], L[2], lg(L[3]/L[1]), L[4], md["passing"], lost, md["lost"], flip(o), st(o, t), lg(ls), exp(o["lm"]/2**16), md["M"]), flush=True)
t = lambda o: T[o["number"]]; pairs = list(zip(ROWS, MODELS))
stated = lambda pk, eps, key, ls, clip: [65536*pk <= 4, eps[0] < -2900, eps[1] < -68, key < two(-124), ls < two(-11), clip <= .5]
check("J p_ok is at most 4, eps_1 under 2^-2900, eps_n under 2^-68, the key's terms under 2^-124 with 40 levels and the factor ng, Lambda_s under 2^-11, the clipped mass under 1/2", every(lambda o: all(stated(*t(o)[5:], t(o)[2], t(o)[4], t(o)[1][4]))))
o = ROWS[-1]; narrow = smoothing(dict(ROWS[1], **{b: ROWS[1][b]*2 for b in ("b1", "ba", "bb")}))
check("control seen to fail: a bound on the score higher by 1%, nonces of half the variance, a term at nu_Z four times larger, twice Lambda_s, and a shift twenty times nu_Z",
      not any(stated(p_ok(dict(o, s0=o["s0"]*101//100)), narrow, t(o)[2] + 3*two(-126), 2*lambda_s(o), costs(400*t(o)[0][0][-1], o["lm"]*two(-16), t(o)[1][1], 1, 0, two(-57))[0])))
check("the bits lost stay within the target", all(t(o)[3] <= md["lost"] for o, md in pairs))
check("control seen to fail: M lower by 1% in its logarithm, half the price of a response, or a pick among one candidate less", all(terms(dict(o, **k), md["passing"], *t(o)[5:])[3] > md["lost"] for o, md in pairs for k in [dict(lm=o["lm"]*99//100), dict(price=o["price"]//2)] + [dict(nk=o["nk"] - 1)]*(o["nk"] > 1)))
keeps = lambda o, x: x <= (7.7 if o["format"] == 65 else RE.ST[87] - 218.8)
check("SelfTargetMSIS with the flip loses at most %.1f bits, within the 7.7 bits of room on ML-DSA-65, and at most %.1f on ML-DSA-87; control seen to fail: M within 0.1%% of 1 + 1 / nk on ML-DSA-65" % tuple(ceil(10*max(st(o, t(o)) for o in ROWS if o["format"] == f))/10 for f in (65, 87)),
      every(lambda o: keeps(o, st(o, t(o)))) and not any(keeps(o, 1 + flip(dict(o, lm=int(2**16*log((1 + 1/o["nk"])*1.001))))) for o in PICK if o["format"] == 65))
def bounds(o, scale):
    x, p, _ = t(o)[0]
    if not o["nc"]: return [p[z]*scale >= min(1, two(131 + ell(o))*mp.exp(omega0(o) - o["chi"]*(mp.sqrt(x[z]) - nu_delta(o))**2))*(1 - two(-200)) for z in range(40)]
    c = o["counts"] + [0]*(40 - len(o["counts"]))
    return [binom.logcdf(c[z], o["nc"], float(p[z])*scale) + min(0, float(mp.ln2 + omega0(o) - o["chi"]*x[z] - mp.log(p[z]*scale))) <= -(130 + ell(o))*log(2) + 1e-6 for z in range(40)]
check("each p_z meets its condition at 130 + l_c, on the exact binomial tail or by Lemma 2; control seen to fail: each p_z lower by 3%", every(lambda o: all(bounds(o, 1))) and every(lambda o: not any(bounds(o, .97))))
old = lambda o, free: log2(o["listed"]*holders(o)*QA) + 128.01 - 4*free; x = max(old(o, 256*(scored(o) + 1) - scored(o)*o["m"]) for o in ROWS)
check("eps_2 is under 2^%d beside g Q_a 2^-500, which is under 2^-452, at Q_h = 2^128; control seen to fail: with top bits closed on 40 places alone" % ceil(x), x < -5100 and every(lambda o: holders(o)*QA < 2**48) and min(old(o, 40) for o in ROWS) > -128)

print("8. sizes and prices on the stored rates\n  row: lenA, lenB | draws per nonce | admitted, named, kept and decoded, combined | attempts, responses | attempts for a response over D | kB sent, received; in the proof's table | rounds after the message, with spare sessions ready for the repeats | log2 signatures")
def price(o, md):
    t_, lA, lB, n, K = o["t"], len_a(o), len_b(o), normalisers(o), o["k"]; dB = G//o["l"]//o["ratio"]; bits_, tags, l = ceil(K/8), 32*(t_ - 1)*(not fixed(o)), l1(o)
    keep = float(n[4])**t_*(1 - 2*ndtr(-o["fine"]/2*dB/sqrt(t_*(2**40/o["ba"] - 2**40/o["bb"]))))**(l*o["m"]); p = keep*md["admitted"]*md["named"]*exp(-t_*o["lm"]/2**16); c = md["combined"]
    j = np.arange(5); pm = binom.pmf(j, K, p); pm[4] = 1 - pm[:4].sum(); s = 1/(1 - pm @ (1 - c)**j); rel = s*(pm @ (1 - (1 - c)**j))/c
    up = s*(144 + K*lA + 64 + 16 + bits_ + K*lB*md["named"]*float(n[4]) + 64 + tags + 16 + bits_) + rel*(16 + (1 + 608*l if fixed(o) else 640*l)); down = s*(73 + 137 + 8*(not fixed(o)) + 73 + 74 + 73 + 224*t_ + tags + K*(lA + (lB*float(n[4])**t_ + 2)*md["named"]) + 2*bits_) + 75*rel
    return lA, lB, 1/n[3][0], md["admitted"], md["named"], keep, c, s*K, rel, s*K/rel/o["price"], up/1e3, down/1e3, md["kB"], 2*s + rel, 44 - log2(s*K)
for o, md in pairs: print("  %d: %d, %d | %.2f | %.3f, %.3f, %.3f, %.3f | %.1f, %.2f | %.2f | %.1f, %.1f; %.1f | %.1f | %.1f" % (o["number"], *price(o, md)))
check("honest runs earn 1.2 times what they spend or more, and send within 6% of the proof's table; control seen to fail: at a price higher by a third, or at M higher by 1%",
      all(price(o, md)[9] >= 1.2 and abs(price(o, md)[10]/md["kB"] - 1) < .06 for o, md in pairs) and not any(price(dict(o, price=ceil(o["price"]*4/3)), md)[9] >= 1.2 for o, md in pairs) and all(price(dict(o, lm=o["lm"] + 655), md)[10] > 1.06*md["kB"] for o, md in pairs if o["t"] > 9))
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
