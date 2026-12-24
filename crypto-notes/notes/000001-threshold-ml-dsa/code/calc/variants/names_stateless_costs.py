"""Costs of Yedoma with no state (proofs/exact-stateless.md): bytes, rounds and work for one signature, session by session, and the sizes of Theorem 4.

Run:  python3 names_stateless_costs.py          (under two minutes)
Places and depths come from the circuits of _exact_gates.py, chances and units from exact_seeds_costs.py. Bytes are a party's mean, with dealers and panels in turns and values in memory.
Calm: all N answer, wires lie in f + 1 slots, checks are by all. Silent: f parties do not answer, one slot, checks by folds.
"""
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import ceil, comb, exp, lgamma, log, log2, prod, sqrt
from pathlib import Path

import _cores as CO
import _exact_gates as EG
import exact_seeds_costs as X
from _exact_gates import CODES, ONE, ZERO, Circuit, columns, entered, fold, lines, place_counts, rounding, sort_counts, tail, tally

bad, SE, Q, KQ, KP = [], X.SE, X.Q, EG.KEEP_Q, 960 / 1021
EK, EP, EQ, TAG, T = 40, 32.5, 32, 32, 1.4 * X.SE["T256"]      # the check on bits runs in GF(2^320), since a dealer hashes the coins of its link
blocks, values, BAND = X.blocks, X.values, X.band(1)           # BAND: share and size of Band for a gate with one summand
EG.CODES[104, 4] = EG.CODES_P[104, 4] = EG.leaders(4)
S = ((4, 1, (3, 1)), (7, 2, (5, 2)), (10, 3, (7, 3)), (13, 4, (104, 4)), (19, 6, (13, 6)), (25, 8, (17, 8)))
LINES, GATE, W, Y = 1500, 1800, sort_counts(1536, 26, 77), sort_counts(1280, 20, 77)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


def below(n, need, p): return sum(exp(lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1) + k * log(p) + (n - k) * log(1 - p)) for k in range(max(0, need - 400), need))
def short(n, need, pools):
    """Chance that n lines in each slot leave one slot short. A slot of the test takes its two digits in one slot modulo p, so the digits come in pairs."""
    lo, more = divmod(need // 2, pools); return (more and more * below(n, 2 * lo + 2, KP)) + (pools - more) * below(n, 2 * lo, KP)
def spare(need, pools):
    n = next(n for n in range(2 * ceil(need / 2 / pools), 2 * need + 40) if short(n, need, pools) <= 0.01); return n * pools, short(n, need, pools)
def digit_lines(k, kap):
    """Lines for digits and the chance of a void: the rule of section 3 on one slot, and on slots the least number that leaves under 1%."""
    n = ceil(98 * k + 6 * sqrt(k)); return (n, below(n, 92 * k, KP)) if kap == 1 else spare(92 * k, kap)


class Rec(Circuit):
    """A circuit that also counts its kept bits by round."""
    def __init__(s): super().__init__(1); s.at, s.off = Counter(), 0
    def place(s, pairs, lin=(), kind="kept"):
        key = s.part, "kept"; before = s.count.get(key, 0); w = super().place(pairs, lin, kind); s.at[w[1] + s.off] += s.count.get(key, 0) - before
        return w


@lru_cache(None)
def circuits(key):
    """Kept bits and last round of a fixed line with all carries kept (inputs in round 1), and of a rounding (the reply to D' in round 0). Last, the kept bits of both by round.
    With a code the dealers' numbers of a rounding are added ahead of D', and these places get rounds under 0."""
    m = CODES[key]; lead, n = bool(m.get("set")), len(columns(m)); first = place_counts(*key)["nonce"]["first"]; c, last = Rec(), 0
    for x in lines(c, m, [[(0, 0 if lead and i == n - 1 else 1)] * 23 for i in range(n)], 2**23 - 1, raw=first):
        c.part = ""
        if first:      # one ripple, as in nonce_first
            K = sum(o[1] for o in x) >> 23; over = lambda c0: [[o[0][i] for o in x if i < len(o[0])] for i in range(c0, 30)]
            c0 = max(t for t in range(13, 20) if len(x) * 2**t + 8191 * (K + 1) + 99 <= 2**20 - 8191)
            R, up = c.add(over(c0)[:23 - c0], 23 - c0, spill=True); high = over(23); high[0] = high[0] + up
            Z = [[c.no(z) for z in h] for h in high] + [[]] * 6 + high + [[]] * 3; Z[13] = Z[13] + [ONE]
            out = c.add([([o[0][i] for o in x] if i < c0 else [R[i - c0]]) + Z[i] for i in range(23)], 23, True)
        else: out = fold(c, x[0] + [ZERO] * (24 - len(x[0])), 23, 23)
        last = max(last, max(w[1] for w in out))
    line, la = (tally(c, m["k"])["kept"], last), c.at
    c, flag = Rec(), 0; c.off = 0 if lead else -99
    sums = list(lines(c, m, [[(0, 0 if lead and i == n - 1 else -99)] * 23 for i in range(n)], 2**23 - 1)); c.off = 0
    for V, hi, _ in sums:
        if not lead:   # the public operand, with all digits set
            V = [(w[0], 0) if w[0] not in ("0", "1") else w for w in V]; wd = (hi + Q - 1).bit_length(); V = c.add([V[i:i + 1] + ([ONE] if i < 23 else []) for i in range(wd)], wd)
        c.part = ""; flag = max(flag, rounding(c, V + [ZERO] * (24 - len(V)), key == (3, 1))[1][1]); c.part = ""
    return line, (tally(c, m["k"])["kept"], flag), tuple({r: v / m["k"] for r, v in x.items() if v} for x in (la, c.at))


def ahead(key):
    """Kept bits for one place that a code adds ahead of D', and the rounds that they take. They run beside the adders of step 1 and lie under check A."""
    early = {r: v for r, v in circuits(key)[2][1].items() if r <= 0}; return sum(early.values()), len(early)
def under(key, k, nl, digits):
    """Products on bits under checks A and B of a session of k attempts."""
    (lk, _), (rk, _), _ = circuits(key); ah = ahead(key)[0]
    return nl * lk + digits * place_counts(*key)["digit", 6]["kept"] * KP + 1536 * k * ah + 1, k * (1536 * (rk - ah) + 9 * 1280 + W["rows"] + Y["rows"])


@lru_cache(None)
def tables_by_round(key):
    """Kept bits of a mask with its tables, by rounds from the end of the sorting. The sums of the dealers' numbers take these rounds too."""
    mp, c, pay = EG.CODES_P[key], Rec(), [(0, 0)] * 9
    root, _ = EG.trim(c, (0, 0), pay, (0, 0), (0, 0), (0, 0)); one = Counter(c.at); c.at.clear(); c.part = ""
    for V, _, _ in lines(c, mp, EG.fresh(mp, 10, -99), 1023, [[(pay + [(0, 0)], 1023), ([(0, 0)], 1)]] * mp["k"]): c.part = ""; EG.tables(c, fold(c, V, 10, 11), root); c.part = ""
    return Counter({r: v / mp["k"] for r, v in c.at.items()}) + one


@lru_cache(None)
def part_by_round(n):
    """Kept bits of the sorting of one part, by round."""
    c, (width, J, x) = Rec(), {1536: (11, 26, W), 1280: (10, 20, Y)}[n]; EG.sort(c, [(0, 0)] * n, [[(0, 0)] * width] * n, J, x["g"], list(x["fan"]), x["caps"], x["late"])
    return c.at
def sorting_by_round(): return part_by_round(1536) + part_by_round(1280)
def fullest(types):
    """Bits that a party sends for the sortings if a slot holds i parts w and j parts y, for (i, j) in types: each round costs its fullest slot."""
    w, y = part_by_round(1536), part_by_round(1280); return sum(max(i * w[r] + j * y[r] for i, j in types) for r in set(w) | set(y))
@lru_cache(None)
def packed(k, kap, near=2):
    """The cheapest packing of k parts w and k parts y into kap slots, among those with at most three fullest kinds of slot, each within 'near' of the even share."""
    span = range(max(0, k // kap - near), min(k, k // kap + near) + 1); kinds = list(product(span, span))
    fits = lambda ts: any(sum(t[0] for t in x) >= k and sum(t[1] for t in x) >= k for x in combinations_with_replacement(ts, kap))
    return next(c for c, ts in sorted((fullest(ts), ts) for m in (1, 2, 3) for ts in combinations(kinds, m)) if fits(ts))
def packed_all(k, kap):
    """The same over all packings, for small k."""
    kinds = list(product(range(k + 1), repeat=2)); best = {(0, 0, frozenset())}
    for _ in range(kap): best = {(a + i, b + j, used | {(i, j)}) for a, b, used in best for i, j in kinds if a + i <= k and b + j <= k}
    return min(fullest(used) for used in {u for a, b, u in best if a == b == k})


def owned(N, f, live):
    """Seeds that a party reads for a value known to one of the live parties, in the mean: all its seeds if it is the owner, else those that the owner holds too."""
    return ((live - 1) * comb(N - 2, f) + comb(N - 1, f)) / live
def pieces(N, f, key, live):
    """Pieces that a party draws for the sources of one fresh line. The groups of leaders are disjoint, so each seed gives one piece. With a code each number is known to its dealer."""
    return comb(N - 1, f) if CODES[key].get("set") else entered(CODES[key]) * owned(N, f, live)


def session(N, f, key, calm, k, gates, digits):
    """Phases of one session: name, bytes sent, bytes received, rounds, bits of stream, seconds, labels. Last, what a party that deals and sends each bare value sends over the mean, in the whole session and up to a void.
    A label names its ring, so a round has a mask and a zero label in each ring that it uses, and AES takes one key for each label on each seed."""
    code, pc, kap, live = not CODES[key].get("set"), place_counts(*key), (f + 1 if calm else 1), (N if calm else N - f)
    (lk, lr), (rk, rr), _ = circuits(key); ah, panels = ahead(key)[0], []; dealers, keys, known, z = (2 * f + 1 if code else f), comb(N - 1, f), owned(N, f, live), 1 + f / kap
    nl, dk, mk, m, ph = LINES * k + GATE * gates, pc["digit", 6]["kept"] * KP, pc["mask", "w"]["kept"], min(k, kap), []
    inq, inp = entered(CODES[key]) * 23 * (nl + 1536 * k), entered(EG.CODES_P[key]) * 10 * (digits + 46 * k)
    d = ceil(log2((inq + inp) / dealers + 66 * 11 + 31 * 26)); lst = d * (d + 1) * EK + 89 * 11 / 8 + 26 * 51 / 8 + (values(blocks(d + 2)) + 2) * EK + EQ + EP
    def kept(name, bits, r, res=0, full=1, labs=0): ph.append((name, (bits * full + 10 * res) / kap / 8, (bits + 10 * res) / 8, r, z * (bits * full + 16 * res) * keys, bits / CO.GF, (2 * r + labs) * keys))      # labs: labels modulo p
    def bare(name, bits, s, r): ph.append((name, bits * (f + s) / s / live / 8, bits / 8, r, 0, 0, 0)); panels.append(bits / s / 8 * (1 - (f + s) / live))      # f + s parties send
    def test(name): ph.append((name, EK * kap + TAG * (N - 1), 2 * f * (EK * kap + TAG), 1, 0, 0, 0))
    def chk(name, K, P, F, seen=True):
        rings = [(EK, K), (EP, P)] + ([(EQ, F)] if F is not None else []); e = sum(s for s, _ in rings); blind = 3 * (name == "check A")
        if calm: u, dn, r, st, w, lab = e + TAG * (N - 1), (e + TAG) * (N - 1), 1, 8 * e * f * keys, 0.2, (len(rings) + blind) * keys
        else:
            bk = blocks(int(K) + 1); b = [bk] + [blocks(int(x) + 1, len(bk)) if x else [] for _, x in rings[1:]]
            kp = sum(s * (values(x) + (x[-1] + 1 if x else 0) + N) for (s, _), x in zip(rings, b))
            u, dn, r, st, w = kp + e * (N - 1), kp + e * 2 * f, max(map(len, b)) + 3, 8 * (kp * (1 + f) + e * N) * keys, 5
            lab = (sum(2 * (len(x) + 2 if x else 1) + N + 2 * bool(x) for x in b) + blind) * keys      # in each ring: levels, (E2) and (E3); targets; last and factor
        ph.append((name, u, dn, r * seen, st, K * w * T + P * X.TP * w / 2, lab)); return r
    if code: bare("D", 23 * nl, m, 1)
    sent, fresh = (inq + inp) / 8 + lst * dealers, 40 * (nl * code + 1536 * k) + 16 * (digits + 46 * k)      # leaders enter the pieces of a fixed line, and draw no residue for it
    ph.append(("dealing", sent / live, sent * (1 - 1 / live), 1, ((inq + inp) * known + fresh * pieces(N, f, key, live)) * (1.5 if calm else 1) + 40 * nl * keys * (2 if calm else 1) + 8 * lst * dealers * known,
               (inq + inp) * (SE["LEAF"] + SE["TREE"] / live) * T, (k + gates + 2) * keys + 7 * dealers * known))      # nonces, gates, sources in two rings; inputs in four rings and stamps in three
    kept("adders", nl * lk + digits * dk + 1536 * k * ah, lr - 1); A = chk("check A", under(key, k, nl, digits)[0], 1, 1)
    bare("h", 3 * nl + 4 * digits, kap, 1); test("test h"); void = sent * (1 / dealers - 1 / live) + sum(panels)      # a void session ends here
    bare("D'", 23 * 1536 * k, m, 1); bare("lower digits", 10 * GATE * KQ * gates + 46 * k, kap, 0)
    kept("rounding", 1536 * k * (rk - ah) + 9 * 1280 * k, rr, 46 * k * 92, labs=12)      # the powers take six rounds
    srt = k * (W["kept"] + Y["kept"]); kept("sorting", srt, W["last"], 0, kap * packed(k, kap) / srt)      # a part lies in one slot
    ph.append(("joined", 0, 0, 0, 0, k * (W["products"] + Y["products"]) * (1 / CO.GF + 0.2 * T), 0))
    B = chk("check B", under(key, k, nl, digits)[1], 46 * k * 92, 0, False)
    bare("w1", 6144 * k + 11 * 46 * k, kap, 0); kept("Fetch", 0, 0, 1024 * k, labs=2); early = sum(v for r, v in tables_by_round(key).items() if r <= B + 2); C = chk("check C", 1 + 46 * k * early, 128 * k, None, False); kept("Shift", 0, 0, 46 * k, labs=1)
    kept("tables", 46 * k * mk, max(pc["mask", "w"]["last"], B + 2 + C + 1)); kept("Mark", 46 * k, 1)
    D = chk("check D", 46 * k * (mk - early + 13), 1024 * k, None); bare("marks", 46 * k, kap, 1); test("test marks")
    return ph, lst, (A, B, C, D), sent * (1 / dealers - 1 / live) + sum(panels), void


def times(ph, lv, whole=False):
    """How often a party with no memory takes the replies of each phase, or does its work. What belongs to round i of R counts R + 1 - i times: work in its own round and in each later one, and a reply in each later request, with one more after the last round.
    A phase is spread evenly over its rounds, and one with no round of its own lies beside D' or the tables. whole: a check counts whole from its first round, since the first level of its folds holds most products."""
    B, C = lv[1:3]; left, out = sum(x[3] for x in ph), []
    beside = {"lower digits": (-1, 1), "joined": (0, 1), "check B": (0, B), "w1": (B, 1), "Fetch": (B + 1, 1), "check C": (B + 2, C), "Shift": (B + 2 + C, 1)}      # rounds that pass first, and length
    for name, _, _, r, *_ in ph: at, n = beside.get(name, (0, r)); out.append(left - at - (0 if whole and name.startswith("check") else (n - 1) / 2)); left -= r
    return out


def row(N, f, key, calm, k, many=False):
    """many: a session serves one attempt of each of k messages."""
    p = X.low * X.zed * (1 - below(LINES, 1280, KQ)) * (1 - X.MISS); e3, kap, live = 1 / (1 - X.MISS), (f + 1 if calm else 1), (N if calm else N - f)
    ns = 1 / p / k if many else 1 / (1 - (1 - p) ** k); digits, void = digit_lines(k, kap)
    a, lst, lv, da, va = session(N, f, key, calm, k, e3 / ns if many else 1, digits); b, _, lb, db, vb = session(N, f, key, calm, k, 0, digits)
    na, nb = (ns, 0) if many else (e3, ns - e3); tot = lambda ph, i, cut=99: sum(x[i] for x in ph[:cut]); cut = [x[0] for x in a].index("test h") + 1
    up, down, r, st, secs, lab = (na * tot(a, i) + nb * tot(b, i) + void / (1 - void) * (na * tot(a, i, cut) + nb * tot(b, i, cut)) for i in range(1, 7))
    last, panel = e3 * (2 + 2 * BAND[0]) + 1, e3 * (4416 + BAND[0] * BAND[1] * 23 / 8) + 3680
    ans = r + last                                                         # answers, each with a tag, and requests, each with a name
    up += panel * (f + 1) / live + e3 * (1 + BAND[0]) * (EQ + TAG * (N - 1)) + TAG * ans * (1 - 1 / live) + TAG * (ns * (k + 7) + 2)
    down += e3 * (4416 + (1 + BAND[0]) * 2 * f * (EQ + TAG)); plain = down; down += 64 * ans * (1 - 1 / live)
    per = tot(a, 3); first = (tot(a, 1) + TAG * per * (1 - 1 / live) + TAG * (k + 7)) / 1e3, (tot(a, 2) + 64 * per * (1 - 1 / live)) / 1e3      # one session with the gate, on the same terms
    again = sum(n * t * x[2] for n, ph, levels in ((na, a, lv), (nb, b, lb)) for t, x in zip(times(ph, levels), ph))
    dealers = f if CODES[key].get("set") else 2 * f + 1      # all of them may hold the hidden seed, so it has the seven labels of each, where the work takes the mean over the seeds of a party
    return dict(up=up / 1e3, top=(up + na * da + nb * db + void / (1 - void) * (na * va + nb * vb) + panel * (1 - (f + 1) / live)) / 1e3, down=down / 1e3, rounds=(r * k if many else r) + last, per=per, lv=lv, list=lst / 1e3,
                secs=st / CO.AES + secs + lab * SE["LABEL"], stream=st / CO.AES, coord=(live - 1) * down / 1e6, into=(live - 1) * up / 1e6, none=again / plain, replay=again / 1e6, gates=e3 / ns if many else 1, first=first,
                digits=digits, void=void, ns=ns, p=p, ph=a, labels=(tot(a, 6) - 7 * dealers * owned(N, f, live)) / comb(N - 1, f) + 7 * dealers)


def redone(N, f, key, calm, k, proofs=True):
    """The factor on work with no memory, by two counts. In the first a round repeats the streams, labels and gates of all earlier rounds. The work of a check comes again only in the rounds of this check and in the answer that tests it, since a cookie then stands for the pass.
    The dealers' proofs lie under check A with their leaves, their masks and six of the seven labels of a dealer, since later rounds read only its inputs on bits. A dealer builds its tree once, and draws its own masks once more for its message.
    In the second count a round repeats all work of earlier rounds. proofs = False leaves these masks and labels in each round."""
    live, dealers = (N if calm else N - f), (f if CODES[key].get("set") else 2 * f + 1); known = owned(N, f, live)
    x, leaf, own, out = row(N, f, key, calm, k), SE["LEAF"] / (SE["LEAF"] + SE["TREE"] / live), comb(N - 1, f) / live / known, [0, 0, 0]
    for n, gates in ((1 / (1 - X.MISS), 1), (x["ns"] - 1 / (1 - X.MISS), 0)):
        ph, lst, lv, _, _ = session(N, f, key, calm, k, gates, x["digits"]); A, B, C, D = (r + 1 for r in lv); within = {"check A": A, "check B": B, "joined": B, "check C": C, "check D": D}
        for t, (name, _, _, _, st, secs, lab) in zip(times(ph, lv, True), ph):
            w = st / CO.AES + secs + lab * SE["LABEL"] + k * (W["products"] + Y["products"]) / CO.GF * ((name == "sorting") - (name == "joined"))
            tree, masks = (secs, proofs * dealers * known * (8 * lst / CO.AES + 6 * SE["LABEL"])) if name == "dealing" else (0, 0)
            out[0] += n * (within[name] * w if name in within else t * (w - tree - masks) + tree * (leaf * A + 1 - leaf) + masks * (A + own)); out[1] += n * t * w; out[2] += n * w
    return out[0] / out[2], out[1] / out[2], out[2]


def claim(n, b, N):
    """Products under an account on a check by folds with n products and block counts b: the rows, one vector for each level, and (E1) to (E3)."""
    return int(n + sum(n / prod(b[:i]) for i in range(len(b))) + b[-1] + 2 + N)


def account(N, f, key, levels=True, on="B"):
    """One account on check A or B of four attempts in one slot: kB sent, kB received by a holder from 2f + 1 provers, seconds. Each prover has its own weights, so in check B a holder joins the products of the sorting again for each.
    Masks take a label in each of three rings. Modulo q check A folds, and check B has the products of (E3) only. The vanishing mask takes a label in each ring, on the seeds whose set holds the prover.
    On check A each dealer also accounts, by a tag toward each holder, who answers with a point in each ring."""
    n, P, F = under(key, 4, 4 * LINES + GATE, 404)[on == "B"], (4232 * 4 if on == "B" else 1), N if on == "B" else 1
    if levels: bk = blocks(int(n) + 1); n, P, F = claim(n, bk, N), claim(P, blocks(P + 1, len(bk)), N), F if on == "B" else claim(F, blocks(F + 1, len(bk)), N)
    b = blocks(n + 1); own = (values(b) + 2) * EK + (values(blocks(P + 1)) + 2) * EP + (values(blocks(F + 1)) + 2) * EQ
    work = (n * 2.5 + 4 * (W["products"] + Y["products"]) * 0.2 * (on == "B")) * T + P * X.TP * 2.5 / 2 + comb(N - 1, f) * (8 * own / CO.AES + 3 * SE["LABEL"]) + comb(N - 2, f - 1) * 3 * SE["LABEL"]
    dealers = (f if CODES[key].get("set") else 2 * f + 1) * (on == "A")
    return (own + TAG * (N - 1) * (1 + dealers / (N - f)) + (2 * f + 1 + dealers) * (EK + EP + EQ)) / 1e3, ((2 * f + 1) * (len(b) * 128 + 300 + TAG) + dealers * TAG) / 1e3, (2 * f + 1) * work


def loads(key, k, nl, digits, B, late):
    """Bits of stream for one value in each round of a session on one slot, at 16 bits per residue. Digit lines are spread evenly over the rounds of the adders.
    What a code adds ahead of D' starts in round 2, or ends as late as D' allows. Fetch takes the round of the tables that it runs beside, and Shift and Mark count under labels of their own."""
    (lk, lr), _, (line, rnd) = circuits(key); pc, L, ahead = place_counts(*key), Counter(), [r for r in rnd if r <= 0]
    for r, v in line.items(): L["adders", r] += v * nl
    for r in range(2, lr + 1): L["adders", r] += digits * pc["digit", 6]["kept"] * KP / (lr - 1)
    for r, v in rnd.items(): L[("adders", r - (max(ahead) - lr if late else min(ahead) - 2)) if r <= 0 else ("rounding", r)] += v * 1536 * k
    for r in range(1, 10): L["rounding", r] += 1280 * k
    for i, s in enumerate((2, 4, 8, 16, 32, 30)): L["rounding", i + 1] += 16 * 46 * k * s
    for r, v in sorting_by_round().items(): L["sorting", r] += v * k
    for r, v in tables_by_round(key).items(): L["tables", r] += v * 46 * k
    L["tables", B + 2] += 16 * 1024 * k; L["Shift"] += 16 * 46 * k; L["Mark"] += 46 * k
    return L


def aes(N, f, key, k, gates=1):
    """log2 of the term for streams from AES in one session on one slot: squares of the blocks that one label draws from the hidden seed, over 2^129. Each gate has a label of its own, and masks and zeros have one for each round.
    All listed dealers may lie outside the set that lacks the hidden seed, so all of them read it."""
    code, ph = f > 4, session(N, f, key, False, k, gates, 101 * k); nin, dealers, nl = entered(CODES[key]), (2 * f + 1 if code else f), LINES * k + GATE * gates
    src = (nin if code else 1) * ((nl * code + 1536 * k) * 40 / 128 + 147 * k / 8)
    ins = dealers * ((nin * 23 * (nl + 1536 * k) / dealers + ph[1] * 8) / 128) ** 2
    g = max(sum((v / 128) ** 2 for v in loads(key, k, nl, 101 * k, ph[2][1], late).values()) for late in (False, True)) * (1 + f * f)
    return log2(src ** 2 + k * (LINES * 40 / 128) ** 2 + gates * (GATE * 40 / 128) ** 2 + ins + g) - 129
show = lambda r: "%.0f (%.0f); %.0f | %.0f | %s | %.1f, %.1f" % (r["up"], r["top"], r["down"], r["rounds"], "%.2g" % r["secs"] if r["secs"] < 99.5 else "%.0f" % round(r["secs"], -1), r["coord"], r["into"])

if __name__ == "__main__":
    print("Controls")
    r = X.row(17, 8, J=(26, 20, 77), reuse=False); check("the base sends %.0f kB among 17 with nothing carried (printed 342), and a batch among three takes %d rounds (printed 130)" % (r["up"], X.row(3, 1)["ahead"]), round(r["up"]) == 342 and X.row(3, 1)["ahead"] == 130)
    pc = place_counts(17, 8); (lk, lr), (rk, rr), _ = circuits((17, 8))
    check("a line keeps %.0f bits, two more than there (%.0f), and a rounding %.0f, a public operand more than there (%.0f)" % (lk, (pc["nonce"]["kept"] - 9) * KQ, rk, pc["rounding"]["kept"]), round(lk - (pc["nonce"]["kept"] - 9) * KQ) == 2 and 22 <= rk - pc["rounding"]["kept"] <= 25)
    t = X.load((17, 8), (26, 20, 77), False, 1, 1); ph = session(25, 8, (17, 8), False, 1, 0, 92 / KP)[0]
    u = sum(x[1] for x in ph if x[0] in ("adders", "rounding", "sorting", "tables")) - (2 * LINES + (LINES - 1280 / KQ) * (lk - 2) + 1536 * (rk - pc["rounding"]["kept"])) / 8; v = (t["kept"] + 10 * t["prod_p"]) / 8
    check("less these changes, the kept places of an attempt take %.1f kB, as in the base (%.1f)" % (u / 1e3, v / 1e3), abs(u - v) < 0.002 * v)
    pc = place_counts(3, 1); per = row(4, 1, (3, 1), True, 4)["per"]; base = pc["nonce"]["top"] + pc["rounding"]["flag"] + W["last"] + pc["mask", "w"]["last"]
    check("a calm session among four takes %d rounds: the %d of the base's program, less 2, and 8 for checks, tests, D', Mark and its masks" % (per, base), per == base - 2 + 8)
    ph = session(25, 8, (17, 8), False, 4, 1, 404); L = loads((17, 8), 4, 4 * LINES + GATE, 404, ph[2][1], False); names = ("adders", "rounding", "sorting", "Fetch", "Shift", "tables", "Mark")
    u, v = sum(L.values()), sum(x[4] for x in ph[0] if x[0] in names) / 9 / comb(24, 8); by, on = Counter(), Counter()
    for x, y in L.items(): n = x[0] if type(x) is tuple else x; by[n] += y; on[n] += 1
    even = sum(by[n] ** 2 / on[n] for n in by) / 128 ** 2      # the same bits, spread evenly over the rounds of each phase
    check("the loads by round sum to the streams of the phases (%.0f and %.0f kbit among 25 at four), and without Fetch they do not (%.0f)" % (u / 1e3, v / 1e3, (u - 16 * 4096) / 1e3), abs(u - v) < 1e-6 * v < abs(u - 16 * 4096 - v))
    check("control: even loads over each phase give %.1f bits less in the squares" % log2(sum((x / 128) ** 2 for x in L.values()) / even), sum((x / 128) ** 2 for x in L.values()) > 1.3 * even)
    add, (ah, deep) = next(x[4] for x in ph[0] if x[0] == "adders") / 9 / comb(24, 8), ahead((17, 8))
    check("the adders hold the %.0f bits a place that the code among 25 adds ahead of D', %d rounds deep in %d, in the phases as in the loads (%.0f kbit); control: without them the phase has %.0f" % (ah, deep, lr - 1, add / 1e3, (add - 6144 * ah) / 1e3),
          abs(add - by["adders"]) < 1e-6 * add < 6144 * ah and all(ahead(key)[1] < circuits(key)[0][1] for key in ((9, 4), (13, 6), (17, 8))) and ahead((7, 3)) == (0, 0))
    lead, sets = {0, 1}, [set(U) for U in combinations(range(7), 2)]; group = [min(lead - U, default=None) for U in sets]; held = [sum(j not in U for U, d in zip(sets, group) if d is None or d not in U) for j in range(7)]
    check("among seven with two leaders a party draws %d pieces for a fresh line, as a list of the groups gives; control: a value known to each leader on all its seeds gives %d" % (pieces(7, 2, (5, 2), 7), 2 * comb(5, 2)), set(held) == {pieces(7, 2, (5, 2), 7)} != {2 * comb(5, 2)})
    mean = sum(not U & {0, j} for U in sets for j in range(5)) / 5
    check("a value known to one of five live parties among seven lies on %.0f seeds of a party in the mean, by the same list; control: the count for a party that is not the owner is %d" % (mean, comb(5, 2)), abs(owned(7, 2, 5) - mean) < 1e-9 < mean - comb(5, 2))
    check("spare lines leave a void under 1%% on pairs of digits; control: among 25 at four, 50 lines in each slot, which serve single digits, leave %.2f%%" % (100 * short(50, 368, 9)),
          all(spare(92 * k, f + 1)[1] <= 0.01 for _, f, _ in S for k in (2, 4, 5, 6, 8, 16, 36)) and 9 * below(50, 41, KP) <= 0.01 < short(50, 368, 9))
    ph, _, _, up, void = session(25, 8, (17, 8), False, 4, 1, 404); whole, early = (sum(x[2] - x[1] for x in ph if x[0] in z) for z in (("D", "h", "D'", "lower digits", "w1", "marks"), ("D", "h")))
    check("on one slot among 25 all 17 deal, and a member of each panel sends each bare value whole, %.1f kB over the mean in a session and %.1f in a void one; control: the dealing alone adds nothing" % (up / 1e3, void / 1e3), abs(up - whole) + abs(void - early) < 1e-6 < early)
    check("on one slot the rule for lines leaves a void under 1%%; control: 98k lines alone leave %.1f%% at four" % (100 * below(392, 368, KP)), all(digit_lines(k, 1)[1] < 0.01 for k in (1, 2, 4, 5, 6, 8, 16, 36)) and below(392, 368, KP) > 0.01)
    mean = (W["kept"] + Y["kept"]) / 2; small = [(k, kap) for k in (1, 2, 3, 4) for kap in (1, 2, 3, 4, 5, 7, 9)]
    check("the packing of the sortings is the best of all for up to four attempts, and a slot for each part costs %d bits; control: the mean size of a part is %.0f" % (packed(4, 9), mean),
          all(packed(*x) == packed_all(*x) for x in small) and packed(4, 1) == 8 * mean and packed(4, 9) > W["kept"] > mean)
    ph = session(4, 1, (3, 1), False, 4, 1, 404); lab, D = next(x[6] for x in ph[0] if x[0] == "check D") / 3, ph[2][3] - 3
    check("check D among four has %d labels in two rings on %d levels, as listed by hand; control: one label for each round and target gives %d" % (lab, D, 2 * (D + 3) + 4), lab == 2 * (2 * D + 2 + 2 + 4 + 1 + 1) > 2 * (D + 3) + 4)
    x = row(25, 8, (17, 8), True, 4); bare = sum(v[1] for v in x["ph"]) / 1e3
    check("a first calm session among 25 sends %.1f kB with the tags on 147 answers and 11 cookies (4.87 kB by hand); control: the phases alone give %.1f" % (x["first"][0], bare), x["per"] == 147 and abs(x["first"][0] - bare - 4.868) < 1e-3)
    check("an account on 4,096 products in blocks of eight has %d, its rows, four vectors and 14 more among four; control: with no levels it takes %.2f s among 13" % (claim(4096, [8] * 4, 4), account(13, 4, (104, 4), False)[2]),
          claim(4096, [8] * 4, 4) == 4096 + 4096 + 512 + 64 + 8 + 14 and account(13, 4, (104, 4), False)[2] < 1 < account(13, 4, (104, 4))[2])
    print("lines run short in one attempt of %.0f and one gate of %.0f; Band runs in %.3f of the passes, on %.0f places" % (1 / below(LINES, 1280, KQ), 1 / below(GATE, 1536, KQ), *BAND))
    print("lines for digits on one slot at 4, 8, 16, 36 attempts:", [(k, "%d, %.4f" % digit_lines(k, 1)) for k in (4, 8, 16, 36)], "; in calm at four:", [(N, spare(368, f + 1)[0]) for N, f, _ in S])
    head = "kB sent (by a party that deals and sits on each panel); received | rounds | core-seconds | MB that the coordinator sends, takes in"
    for k in (2, 4, 5, 6, 8, 16):
        print("\n%d at once, %.2f sessions a signature:" % (k, row(4, 1, (3, 1), True, k)["ns"]), head)
        for N, f, key in S: print(" ", (N, f), "calm", show(row(N, f, key, True, k)), "  silent", show(row(N, f, key, False, k)))
    print("\nOne attempt of each of 36 messages in a session")
    for N, f, key in S: print(" ", (N, f), "calm", show(row(N, f, key, True, 36, True)), "  silent", show(row(N, f, key, False, 36, True)))
    print("\nA session of four: rounds calm, silent; rounds of checks A to D by folds; list kB; first calm session kB sent, received; first silent one received; for a signature, the factor on downloads with no memory and the seconds of streams; labels on a seed that all dealers hold, in a session with the gate")
    for N, f, key in S:
        x, y = row(N, f, key, True, 4), row(N, f, key, False, 4); print(" ", (N, f), x["per"], y["per"], y["lv"], "%.1f; %.0f, %.0f; %.0f; %.0f, %.0f (%.0f MB, %.0f MB); %.2g s, %.2g s; %.0f, %.0f" % (x["list"], *x["first"], y["first"][1], x["none"], y["none"], x["replay"], y["replay"], x["stream"], y["stream"], x["labels"], y["labels"]))
    check("the factors on work with no memory divide by the core-seconds above, less void sessions; control: the factor on downloads is not that of the first count among four",
          all(0.98 < redone(N, f, key, calm, 4)[2] / row(N, f, key, calm, 4)["secs"] < 1 for N, f, key in S for calm in (True, False)) and row(*S[0], True, 4)["none"] > 10 * redone(*S[0], True, 4)[0])
    small = [(name, 0, 0, r) for name, r in (("adders", 3), ("check A", 2), ("check B", 0), ("Fetch", 0), ("check C", 0), ("tables", 7))]; laid = ((1, 2, 3), (4, 5), (6, 7), (9,), (10, 11), range(6, 13))
    check("in a session of 12 rounds that is laid out by hand, each phase counts as often as its rounds give, %.0f times for three first rounds; control: half the rounds of a phase for its own part give %.1f" % (times(small, (2, 2, 2, 2))[0], 9 + 3 / 2),
          times(small, (2, 2, 2, 2)) == [sum(13 - i for i in x) / len(x) for x in laid] and times(small, (2, 2, 2, 2), True) == [11, 9, 7, 4, 3, 4])
    ph, lst, *_ = session(25, 8, (17, 8), True, 4, 1, 459); x = next(v for v in ph if v[0] == "dealing"); known = owned(25, 8, 25)
    check("among 25 in calm the masks of the 17 proofs are %.0f%% of the streams of the dealing, and with them and their labels under check A the first count is %.0f; control: in each round they give %.0f" % (800 * lst * 17 * known / x[4], redone(*S[-1], True, 4)[0], redone(*S[-1], True, 4, False)[0]),
          8 * lst * 17 * known < x[4] and 7 * 17 * known < x[6] and redone(*S[-1], True, 4)[0] + 10 < redone(*S[-1], True, 4, False)[0] <= redone(*S[-1], True, 4)[1])
    for i, how in enumerate(("streams, labels and gates come again in each round, and a check, with the dealers' proofs under check A, in its own rounds and its test", "all work comes again in each round")):
        print("work with no memory, as a factor, calm and silent, if %s:" % how, [(N, "%.3g, %.3g" % (redone(N, f, key, True, 4)[i], redone(N, f, key, False, 4)[i])) for N, f, key in S])
    print("a code among 13, four at once:", show(row(13, 4, (9, 4), True, 4)), "  silent", show(row(13, 4, (9, 4), False, 4)))
    for on in "AB": print("an account on check %s: kB sent, received, seconds" % on, [(N, "%.1f, %.0f, %.2g" % account(N, f, key, on=on)) for N, f, key in S])
    print("stored: seeds kB, key kB, with s1 in all slots", [(N, "%.1f, %.1f, %.1f" % (comb(N - 1, f) * 0.032, (2816 * 23 + 28160 * (f + 1)) / 8e3, (2816 * 23 + 28160 * (f + 1) + 1280 * 23 * f) / 8e3)) for N, f, _ in S])
    print("votes for a seed, kB: whole 3.68; packed", ["%d: %.2f" % (N, 3.68 / (f + 1)) for N, f, _ in S], "; sets of 2f + 1 votes", [comb(N, f) for N, f, _ in S])
    print("streams from AES, log2 for a session and over 2^64 messages:", [(N, k, "%.1f, %.1f" % (v := aes(N, f, key, k, y["gates"]), v + 64 + log2(y["ns"]))) for N, f, key in (S[0], S[-1]) for k in (4, 8, 36) for y in [row(N, f, key, False, k, k > 16)]], "; a session of four among 7, 13:", ["%.1f" % aes(N, f, key, 4) for N, f, key in (S[1], S[3])])
    d = 0.0
    for n, x in ((1536, W), (1280, Y)):
        p, size = EG.NEAR["w" if n == 1536 else "y"], x["g"]
        for cap, m in zip(x["caps"], x["fan"]): d += n // size * tail(size, p, cap); size *= m
        d += sum(tail(n // x["fan"][-1] * (i + 1), p, cap) for i, cap in enumerate(x["late"]))
    p = row(4, 1, (3, 1), True, 4)["p"]; mid = lambda q: q + log2(2.0 ** -396 + 2 * 2.0 ** -214)
    print("delta 2^%.1f; attempts that can pass check B: %.1f a message; at Q = 21 * 2^64 theta^Q = %.3f and the middle term is 2^%.1f; at Q = 2^72 %.2f and 2^%.1f; theta^Q = 2 at 2^%.1f messages; all 256 fail with 2^%.1f" % (
        log2(d), 1 / p + 15, exp(21 * 2 ** 64 * d / 4), mid(64 + log2(21)), exp(2 ** 72 * d / 4), mid(72), log2(0.6931 * 4 / d / 21), 256 * log2(1 - p)))
    g = {}; exec((Path(__file__).parent / "stateless_costs.py").read_text().split("# With Gyre")[0].replace("print(", "(lambda *a, **k: 0)("), g)
    c, pg = g["circuit"](25), g["chance"](25); st = g["streams"](25, c["draws"], c["products"]) + g["check_streams"](25)
    print("the signer on the Gyre circuit among 25, by its own script:", ["%d at once: %.1f MB, %.1f silent, %.0f rounds, %.2g core-seconds" % (w, g["signature"](25, 25, w) / 1e6, g["signature"](25, 17, w) / 1e6, 17 / (1 - (1 - pg) ** w) + 1, w / (1 - (1 - pg) ** w) * st * 40 / CO.AES) for w in (1, 4)])
    sys.exit(1 if bad else 0)
