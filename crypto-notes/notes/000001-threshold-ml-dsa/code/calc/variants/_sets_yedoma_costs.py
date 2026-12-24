"""The counts of exact_seeds_costs.py, exact_slots_costs.py and names_costs.py, with the parameter set and the engine's sizes as parameters."""
from collections import Counter
from functools import lru_cache
from math import ceil, comb, isqrt, log2, sqrt

import numpy as np

import _cores as CO
import exact_seeds_costs as EX
import exact_slots_costs as SL
import names_costs as NC
from _sets_profile import TODAY
from _sets_yedoma import CODES, Q, Par, entered, key_counts, part_counts, place_counts, sort_counts

SE, blocks, values, KMAC, FORM = EX.SE, EX.blocks, EX.values, SL.KMAC, SL.FORM
LABEL = SE["LABEL"]


@lru_cache(None)
def hints(name, b):
    """The share of passes with too many hints, and for each f the share at which Band runs with its mean size. 600 keys and challenges."""
    P = Par(name, b=b); S, rng = P.S, np.random.default_rng(1); E0 = np.zeros((600, P.nw))
    for i in range(600):
        t0 = rng.integers(-4095, 4097, (S.K, 256)); ext = np.concatenate([-t0, t0], 1)
        E0[i] = np.abs(sum(s * ext[:, 256 - p:512 - p] for p, s in zip(rng.choice(256, S.TAU, replace=False), rng.choice([-1, 1], S.TAU)))).ravel()
    def over(pr):
        d = np.zeros((len(pr), S.OMEGA + 1)); d[:, 0] = 1
        for j in range(P.nw): x = pr[:, j:j + 1]; d[:, 1:] = d[:, 1:] * (1 - x) + d[:, :-1] * x; d[:, 0] *= 1 - pr[:, j]
        return 1 - d.sum(1).mean()
    live, W, wide = np.maximum(E0 - S.BETA - 1, 0), 2**b, P.G - P.fail
    def band(parts):
        R, m = parts * (W - 1), np.ones(1)
        for _ in range(parts): m = np.convolve(m, np.ones(W) / W)
        grid = np.arange(0, 2 * R + 2, W // 16); part = np.array([np.dot(m, np.maximum(g - np.arange(R + 1), 0)) for g in grid])
        sure, may = np.where(live > R, live - R / 2, np.interp(live, grid, part)) / wide, (live + R / 2 * (live > 0)) / wide
        return over(may) - over(sure), (may - sure).sum(1).mean() + 3
    return over(live / wide), {f: band(f + 1) for f in (1, 2, 3, 4, 5, 6, 7, 8, 12)}


class Cost:
    def __init__(s, P, prof=TODAY, keccak=False):
        s.P, s.prof, n = P, prof, P.n
        s.EB, s.EQ, s.EP = prof.ell / 8, prof.element(Q), prof.degree(P.p) * n / 8
        s.nq, s.np, s.kb = prof.sums(Q), prof.sums(P.p), n + 1 + prof.numbers                      # sums of the link, and bits of a quotient modulo p
        s.list, s.leaf, s.x = ceil(s.np * (2 * n + s.kb) / 8), s.kb * s.np, 16 / n    # bytes and leaves that they add; bits of stream for a bit modulo p
        s.D, s.MAC, s.KEY, s.rate = prof.digest, prof.mac, prof.key, KMAC if keccak else CO.AES
        s.again = s.rate / CO.AES; s.form = FORM * s.again      # a further sharing reads the same pieces, so it keeps its time on a slower stream
        s.TK, s.TP = SE["T256"] * (ceil(prof.ell / 64) / 4) ** 1.58, EX.TP * (prof.degree(P.p) / 26) ** 2
        v = prof.verdict_bits - 1; s.short = (prof.verdict_bits / 8, ceil(v / log2(P.p)) * n / 8, ceil(v / log2(Q)) * 23 / 8)
        s.miss, s.band = hints(P.name, P.b)
        s.lowB, s.zB, s.topB, s.gate = P.nw * 23 / 8, P.ny * 23 / 8, P.top / 8, P.nw * P.b
        s.sh = {x: P.shape(x) for x in "wKF"}; s.J = {x: s.sh[x][0] for x in "wKF"}; s.one, s.two = P.stages; s.j1, s.j2 = (sum(s.J[x] for x in ps) for ps in P.stages)
        s.pp, s.pb = sum(j * h + b for j, h, b in s.sh.values()), P.rows_of("wKF")

    def wave(s, k):
        low, zed = s.P.p1, s.P.p2
        ok, none, noz = 1 - (1 - low * zed * (1 - s.miss)) ** k, (1 - low) ** k, (1 - low * zed) ** k
        return k / ok, k * low / ok, none / ok, (noz - none) / ok, (1 - noz) / ok

    def fetch(s, ps, k): return sum(ceil(s.sh[x][0] / k) * s.sh[x][1] for x in ps) * s.P.n / 8

    def engine(s, M, f, products, leaves, flat):
        """The batch of seed_engine_costs.py, for bits and ties."""
        keys, known, d = comb(M - 1, f), comb(M - 2, f), ceil(log2(leaves / M + (46 + s.prof.numbers) * s.nq))
        link, coins, main = SE["tree"](d)[0] * s.EB + (69 + s.prof.numbers) * s.nq / 8, 2 * s.EB, blocks(products + M * d)
        fold, last, verdict, tested = s.EB * values(main) * (not flat), s.EB * (not flat), s.EB + s.EQ, (2 - flat) * s.EB + s.EQ
        parts = dict(name=s.D + s.MAC * (M - 1), link=link + coins * (f + 1) / M, folds=fold * (2 * f + 1) / M + last * (f + 1) / M, verdict=verdict * (M - 1))
        return dict(sent=sum(parts.values()), down=s.D * (M - 1) + s.MAC + (M - 1) * link + coins + fold + last + verdict, parts=parts, d=d, levels=-1 if flat else len(main), blocks=[] if flat else [main],
                    stream=8 * (link * ((M - 1) * known + keys) + (coins + fold + last + M * tested) * keys), labels=3 * keys * LABEL,
                    secs=s.TK * (leaves * (SE["LEAF"] + SE["TREE"] / M) + products * (SE["FLAT"] if flat else SE["FOLD"])) + 3 * keys * LABEL)

    # ---- the count of exact_seeds_costs.py: rows with no slots
    def load(s, code, a, y, spread=False):
        pc, t, P = place_counts(s.P, code, spread), Counter(), s.P
        def add(x, n):
            for k in ("kept", "open1", "open2", "prod_p", "open_q", "in_q", "in_p", "products"): t[k] += n * x.get(k, 0)
        add(pc["rounding"], P.nw * a)
        for x in "wKF":
            u, c, n = y if x == "K" else a, part_counts(P, code, x), P.parts[x][0]
            if x != "w": add(pc["nonce"], n * u); t["lines"] += n * u / P.keep_q
            add(c["fetch"], u); add(c["masks"], u); t["kept"] += u * c["sort"]["kept"]; t["products"] += u * c["sort"]["rows"]; t["joined"] += u * c["sort"]["products"]
        return t

    def batch(s, M, f, products, leaves, prod_p, flat, k=1, rows_q=None):
        x = s.engine(M, f, int(products), leaves + s.leaf * M, flat); keys, b, EP = comb(M - 1, f), [] if flat else blocks(int(prod_p), x["levels"]), s.EP
        up = s.list + EP * (values(b) * (2 * f + 1) / M + (not flat) * (f + 1) / M + M - 1); down = s.list * (M - 1) + EP * (values(b) + (not flat) + 1)
        rows_q = (not EX.led(M, f)) if rows_q is None else rows_q; blinds = k * ((2 - flat) * s.EB + s.x * (3 - flat) * EP + 1.6 * (1 + rows_q) * s.EQ) - ((2 - flat) * s.EB + s.EQ); st = 8 * (s.list * ((M - 1) * comb(M - 2, f) + keys) + (s.x * EP * values(b) + M * blinds) * keys)
        return dict(up=x["sent"] + up, down=x["down"] + down, secs=(x["stream"] + st) / s.rate + x["secs"] + prod_p * s.TP * (0.2 if flat else 2.5), rounds=2 + (1 if flat else x["levels"] + 2))

    def folds(s, pp, pb):
        """Check 1 with folds: levels modulo p start in round 7 and those in bits in round 8. Gives both lists of blocks and the round of Open."""
        at = max(7 + len(blocks(pp)), 8 + len(blocks(pb)))
        return blocks(pp, at - 7), blocks(pb, at - 8), at

    def after(s, T, N, f, k=1, flat=False, slots=1, approve=False):
        a, y, e1, e2, e3 = s.wave(k); (share, mean), half, EB, EP, EQ = s.band[f], (f + 1) / T, s.EB, s.EP, s.EQ
        sm = (a * s.j1 + y * s.j2) * (s.P.n + 1) / 8
        z = dict(up=a * ((s.topB / slots if slots > 1 else s.topB * half) if approve else s.topB) + sm + s.MAC * (T - 1) * approve, down=a * s.topB + sm + s.MAC * approve, drawn=0.0)
        def send(times, size, sent, mask=True): z["up"] += times * sent; z["down"] += times * size; z["drawn"] += times * size * mask
        cut = EB - EB / s.x      # drawn counts s.x bytes of stream for a byte of residues, and an element in bits takes its bytes flat
        def verdict(times, size, bits=True): z["up"] += times * size * (T - 1); z["down"] += times * size; z["drawn"] += times * (size - bits * cut) * T * slots
        if flat:
            send(y, s.fetch(s.one, 1), s.fetch(s.one, slots))
            if k == 1: verdict(y, EP + EB); send(e3, s.fetch(s.two, 1), s.fetch(s.two, slots)); verdict(e3, EP + EB + EQ)
            else: send(y, s.fetch(s.two, 1), s.fetch(s.two, slots)); verdict(e3, EP + EB); verdict(e3, EQ, False)
            r, labels, work = (3, 5, 8 + (k > 1)), 2 * y + 2 * e3, 0.2; early = 0.2 * sum(s.sh[x][0] * s.sh[x][1] + s.sh[x][2] for x in s.one)
        else:
            bp, bb, at = s.folds(s.pp, s.pb)
            if k > 1: at = max(at, 8 + len(blocks(s.pp))); bp = blocks(s.pp, at - 8)      # the levels modulo p start one round later
            send(a, s.fetch(s.one, 1), s.fetch(s.one, slots)); send(y, s.fetch(s.two, 1), s.fetch(s.two, slots))
            for times, size in ((e3, values(bp) * EP + values(bb) * EB), ((y - e3) * (k == 1), (2 * bp[0] - 2) * EP)): send(times, size, size)
            send(e3, EP + EB, EP + EB); verdict(e3, EP + EB); z["drawn"] += e3 * ((EP + EB) * T - cut * (values(bb) + 1 + T)); verdict(e3, EQ, False)
            r, labels, work = (4, 7, at + 4), a + 2 * e3, 2.5; early = 1.5 * s.pp * (1 - 1 / bp[0])
        send(e3, s.lowB, s.lowB * half, False); send(e3 * share, mean * 23 / 8, mean * 23 / 8 * half, False); verdict(e3 * share, EQ, False); z["up"] += s.zB * half
        keys = comb(N - 1, f)
        return dict(up=z["up"], down=z["down"], secs=8 * s.x * z["drawn"] * keys / s.rate + (labels + share) * keys * LABEL + e3 * (s.pp * s.TP * work + s.P.nw * 121e-9) + (k == 1) * (y - e3) * early * s.TP,
                    rounds=e1 * r[0] + e2 * r[1] + e3 * (r[2] + 2 * share) - (e3 - 1) + approve)

    def ahead(s, M, f, t, gates, slots, code, N=None, cov=None):
        two, one = ((2 * f + 1) / M, (f + 1) / M) if slots == 1 else (1 / slots, 1 / slots)
        ins, keys, known, n, nw = t["in_q"] + t["in_p"], comb((N or M) - 1, f), ((M - 1) * comb((N or M) - 2, f) + comb((N or M) - 1, f)) / M, s.P.n, s.P.nw
        up = two * (t["kept"] + t["open2"] + n * t["prod_p"] + 23 * t["prod_q"]) + one * (t["open1"] + 23 * t["open_q"]) + ins / M + gates * nw * 23 * (f + 1) / M
        down = t["kept"] + t["open2"] + t["open1"] + n * t["prod_p"] + 23 * (t["open_q"] + t["prod_q"]) + ins * (M - 1) / M + gates * nw * 23
        # The families of leaders are disjoint, so each seed gives one piece for a line or a bit of a gate. With leaders the rounding has no source.
        drawn = (40 * t["lines"] + s.x * t["in_p"] / f) * keys if CODES[code].get("set") else (t["in_q"] * 40 / 23 + t["in_p"] * s.x) * known
        st = (t["kept"] + 16 * t["prod_p"] + 80 * t["prod_q"]) * (keys + (EX.COVERS.get(slots, 0) if cov is None else cov) / slots) + (ins * known + drawn) * (1 + s.form * (slots > 1)) + gates * nw * (40 + s.P.b) * keys
        return up / 8, down / 8, st / s.rate + (t["products"] + t["joined"]) / CO.GF + t["joined"] * 0.2 * s.TK

    def depth(s, code):
        """Rounds of the program: the top of the nonce, and from there to the tables of the low part."""
        pc = place_counts(s.P, code)
        return pc["nonce"]["top"], pc["rounding"]["open_q"] + pc["rounding"]["flag"] + part_counts(s.P, code, "w")["rounds"]

    def row(s, M, f, T=None, slots=1, K=32, k=1, approve=False):
        T, code = T or M, SL.CODE.get((M, f), (M, f)); a, y, _, _, e3 = s.wave(k); K = ceil(K / slots) * slots
        t, n = s.load(code, a, y), K / a; u, d, w = s.ahead(M, f, t, e3, slots, code)
        b = s.batch(M, f, t["products"] * n, (t["in_q"] + t["in_p"] + e3 * s.gate * f) * n, t["prod_p"] * n, M > 3 * f, slots)
        p = s.after(T, M, f, k, T > 3 * f, slots if T == M else 1, approve); top, last = s.depth(code)
        return dict(up=(u + b["up"] / n + p["up"]) / 1e3, down=(d + b["down"] / n + p["down"]) / 1e3, post=p["up"] / 1e3, rounds=p["rounds"], secs=w + b["secs"] / n + p["secs"], ahead=b["rounds"] + top + last,
                    split=b["rounds"] + max(last, top + 4 + part_counts(s.P, code, "K")["rounds"]), t=t)

    def first(s, M, f, K):
        t = s.load((M, f), K, K); b = s.batch(M, f, t["products"], t["in_q"] + t["in_p"] + 2 * s.gate * f, t["prod_p"], False)
        return (s.ahead(M, f, t, 2, 1, (M, f))[0] + b["up"] + s.after(M, M, f)["up"]) / 1e3, 1 - (1 - 1 / s.wave(1)[0]) ** K

    def keygen(s, M, f):
        t = Counter({k: (s.P.nw + s.P.ny) * v for k, v in key_counts(s.P, (M, f)).items()}); t["open_q"] += s.P.nw; t["open1"] += 256; t["lines"] = t["in_q"] / 23 / f
        u, _, w = s.ahead(M, f, t, 0, 1, (M, f)); b = s.batch(M, f, t["products"], t["in_q"] + t["in_p"], 1, False)
        return (u + b["up"] + 70 * s.EQ) / 1e3, w + b["secs"]

    def setup(s, M, f): return (comb(M, f) * (M - f - 2) * s.KEY / M + s.D + s.MAC * (M - 1)) / 1e3


@lru_cache(None)
def pool(k, a, classes, low, turns=20000):
    rng, free, sets, per = np.random.default_rng(7), np.zeros(classes, int), Counter(), k * a // classes
    for t in range(turns):
        lack = np.maximum(per - free, 0); m = -(-int(lack.sum()) // k); free = np.maximum(free - per, 0)
        for _ in range(m * k - int(lack.sum())): free[np.argmin(free)] += 1
        if t: sets[m] += 1
        free = free + rng.binomial(per, 1 - low, classes)
    return {m: v / (turns - 1) for m, v in sets.items()}


class Slots(Cost):
    """The count of exact_slots_costs.py: bundles round by round, lines in whole groups with margins, and a pool of kept parts."""
    def __init__(s, P, prof, M, f, k, T=None, K=32, packed=False, brief=False, keccak=False):
        super().__init__(P, prof, keccak)
        s.M, s.f, s.k, s.T, s.a, s.packed, s.brief, s.keccak = M, f, k, T or M, ceil(K / k), packed, brief, keccak
        s.code = SL.CODE[M, f]; m = CODES[s.code]; s.n, s.enter, s.lead = m["k"], entered(m), bool(m.get("set"))
        s.w, s.keys, s.known, s.cov, s.all = 4 if M + k <= 16 else 8, comb(M - 1, f), comb(M - 2, f), SL.covers(M, f, k), (T or M) == M
        s.mean = ((M - 1) * s.known + s.keys) / M; s.src = s.keys if s.lead else s.enter * s.mean      # pieces of sources for a line
        s.size, s.forms, s.pc = s.short if brief else (s.EB, s.EP, s.EQ), lambda n: 1 + s.form * (n - 1), place_counts(P, s.code, s.all, SL.Rounds)
        s.win = {x: [s.pc["digit", b]["win"] for b in P.parts[x][2:]] for x in "wKF"}; s.kinds = sorted({w for v in s.win.values() for w in v})
        s.pow = {x: s.J[x] * sum(2**b - 2 for b in P.parts[x][2:]) for x in "wKF"}

    def fixed(s, products, leaves, prod_p, rows_q=True):
        M, f, k, flat, EB, EP, EQ = s.M, s.f, s.k, s.M > 3 * s.f, s.EB, s.EP, s.EQ
        x = s.engine(M, f, int(products), leaves + s.leaf * M, flat); b = [] if flat else blocks(int(prod_p), x["levels"])
        opens, fold = (not flat) * k * (EB + EP), 0 if flat else EB * values(x["blocks"][0]) + EP * values(b)
        up = x["parts"]["name"] + x["parts"]["link"] + s.list + fold * (2 * f + 1) / M + opens * (f + 1) / M + sum(s.size) * (M - 1)
        link = x["parts"]["link"] - 2 * EB * (f + 1) / M + s.list
        down = s.D * (M - 1) + s.MAC + (M - 1) * link + 2 * EB + fold + opens + sum(s.size)
        blinds = M * ((EB + s.x * 2 * EP + 1.6 * (1 + rows_q) * EQ) * s.forms(k) + (not flat) * k * (EB + s.x * EP))
        masks = link * ((M - 1) * s.known / s.keys + 1) + 2 * EB + fold + opens
        secs = x["secs"] + (k - 1) * products * s.TK * (SE["FLAT"] if flat else SE["FOLD"]) + k * prod_p * s.TP * (0.2 if flat else 2.5) + 8 * (masks + blinds) * s.keys / s.rate
        return dict(up=up, down=down, secs=secs, rounds=2 + (1 if flat else x["levels"] + 2), link=8 * link * (M - f), blinds=8 * blinds)

    def digits(s, m, w): return ceil(sum(s.J[x] * s.win[x].count(w) * (m if x == "K" else s.a) for x in "wKF") / (s.k if s.all else 1))
    def keep(s, w): return s.pc["digit", w]["keep"]

    def led(s, m, z):
        sets, p, nF, nK = min(s.M, s.a), s.P.keep_q, s.P.parts["F"][0], s.P.parts["K"][0]
        need = [nF * (s.a // sets + (i < s.a % sets)) + nK * (m // sets + (sets - 1 - i < m % sets)) for i in range(sets)]
        have = [ceil(x / p + z * sqrt(x * (1 - p)) / p) for x in need]
        return sum(have), sum(SL.short(n, p, x) for n, x in zip(have, need))

    def batch(s, m, gates, gN=None, gD=None):
        P, a, k, M, f, pc, nF, nK = s.P, s.a, s.k, s.M, s.f, s.pc, s.P.parts["F"][0], s.P.parts["K"][0]
        if gN is None:
            need, lo, step = nF * a + nK * m, lambda x, p: ceil(x / p / s.n), max(1, 8 // s.n)
            ways = [s.led(m, z / 4) for z in range(4, 17)] if s.lead else [(g, SL.short(g * s.n, P.keep_q, need)) for g in range(lo(need, P.keep_q), lo(need, P.keep_q) + 16 * step + 1, step)]
            base = {w: lo(s.digits(m, w), s.keep(w)) for w in s.kinds}; gD = {w: v + 12 for w, v in base.items()}
            gN = min(ways, key=lambda g: s.batch(m, gates, g, gD)["each"])
            for w in s.kinds: gD[w] = min(range(base[w], base[w] + (3 if s.n > 1 else 40)), key=lambda g: s.batch(m, gates, gN, {**gD, w: g})["each"])
        (gN, lack), pairs, top = gN, k if s.all else 1, pc["nonce"]["top"]
        t0 = top + pc["rounding"]["open_q"]; fw, fy, by, z = t0 + pc["rounding"]["flag"], top + 4, Counter(), dict(prod=0, joined=0)
        def lay(c, times, at, keep=lambda p: True):
            for (r, kind), v in c.take(keep).items(): by[r + (100 if r < -50 else at), kind] += times * v
            z["prod"] += times * c.products(keep)
        gR, gW, gY, fl = ceil(P.nw * a / s.n), ceil(s.J["w"] * a / s.n), ceil((s.J["F"] * a + s.J["K"] * m) / s.n), SL.Rounds()
        fl.equal([(0, 0)] * (P.nb - P.n + 1))
        lay(pc["nonce"]["c"], gN, 0, lambda p: p != "nonce flag"); lay(fl, nF * a + nK * m, top); lay(pc["rounding"]["c"], gR, t0)
        for w in s.kinds: lay(pc["digit", w]["c"], gD[w] * pairs, 0)
        last = {}
        for x, times, at in (("w", a, fw), ("K", m, fy), ("F", a, fy)):
            o = sort_counts(P, x, SL.Rounds); last[x] = o["last"]
            for (r, kind), v in o["c"].take().items(): by[r + at, kind] += times * v
            z["prod"] += times * o["rows"]; z["joined"] += times * o["products"]; J, d, c = s.J[x], P.parts[x][2:], pc["mask", "w" if x == "w" else "y"]["c"]
            by[30, "open"] += times * J * (sum(s.win[x]) - sum(d)); by[at + last[x], "open"] += times * J * sum(d)
            lay(c, times * J / s.n, at + last[x], lambda p: p == "slot tables"); lay(c, times * J, at + last[x], lambda p: p == "slot trim")
        lay(pc["mask", "w"]["c"], gW, fw + last["w"], lambda p: p == ""); lay(pc["mask", "y"]["c"], gY, fy + last["K"], lambda p: p == "")
        per = Counter()
        for (r, _), v in by.items(): per[r] += v
        kept, opened = sum(v for (_, x), v in by.items() if x == "kept"), sum(v for (_, x), v in by.items() if x != "kept")
        bits = sum(ceil(v / (8 * s.w) - 1e-9) * 8 * s.w for v in per.values())
        powers = a * (s.pow["w"] + s.pow["F"]) + m * s.pow["K"]; res = P.n * powers + 23 * P.nw * a * pc["rounding"]["open_q"]
        in_q, in_p = 23 * s.enter * s.n * (gN + gR) * k, P.n * s.enter * s.n * (sum(gD.values()) * pairs + gW + gY) * k
        fx = s.fixed(z["prod"], in_q + in_p + gates * s.gate * f, powers, not s.lead)
        up = (bits + res + 48 + (in_q + in_p) / M) / 8 + gates * s.lowB * (f + 1) / M + fx["up"]
        down = (k * (kept + opened + res) + (in_q + in_p) * (M - 1) / M) / 8 + gates * s.lowB + fx["down"]
        more = s.form * (k - 1) * a * P.top * s.all * s.keys + s.form * k * m * 40 * s.n * s.src
        if s.packed and s.lead: more += s.form * (k - 1) * 40 * gN * k * s.src
        elif s.packed: more += s.form * 40 * s.n * (k - 1) * s.src * (gR + k * a + gN + k * (a + m))
        drawn = k * s.n * (40 * (gN + gR * (not s.lead)) + 16 * (sum(gD.values()) * pairs + gW + gY))      # bits of one piece for each line
        st = k * (kept + 16 * powers) * s.keys + (in_q + in_p) * s.mean + drawn * s.src + gates * P.nw * (40 + P.b) * s.keys + more
        secs = st / s.rate + k * ((z["prod"] + z["joined"]) / CO.GF + z["joined"] * 0.2 * s.TK) + ((bits + res + (16 - P.n) * powers) * s.cov + 8 * down) / KMAC + fx["secs"]
        made = k * (a - lack - pairs * sum(SL.short(gD[w] * s.n, s.keep(w), s.digits(m, w)) for w in s.kinds)); share = (M - f) / M
        aes = (drawn * (1 if s.lead else s.enter * share) + gates * P.nw * (40 + P.b), k * (kept + 16 * powers) + (in_q + in_p) * share + fx["link"], fx["blinds"] / s.forms(k))
        return dict(up=up, down=down, secs=secs, made=made, each=up / made, rounds=fx["rounds"] + max(per), split=fx["rounds"] + max(max(per) - top, top + 4 + part_counts(P, s.code, "K")["rounds"]), aes=sum(x * x for x in aes) / 2**14 / 2**129)

    def after(s, n=1, late=False, approve=True):
        T, f, k, P, EB, EP, EQ = s.T, s.f, s.k, s.P, s.EB, s.EP, s.EQ
        a, y, e1, e2, e3 = s.wave(n); (share, mean), flat, half, wide = s.band[f], T > 3 * f, (f + 1) / T, k if s.all else 1
        late, approve, (sb, sp, sq) = late or n > 1, approve and s.all, s.size
        sw, sy = ceil(s.j1 * P.n / 8) + ceil(s.j1 / 8), ceil(s.j2 * P.n / 8) + ceil(s.j2 / 8)
        z = dict(up=a * (ceil(P.top * n / wide / (8 * s.w)) * s.w / n if approve else s.topB) + a * sw + y * sy + s.MAC * (T - 1) * approve, down=a * (s.topB + sw) + y * sy + s.MAC * approve, drawn=0.0)
        def send(times, size, sent, mask=True): z["up"] += times * sent; z["down"] += times * size; z["drawn"] += times * size * mask
        FB = EB / s.x
        def verdict(times, rings):
            for x, e, ns in rings: z["up"] += times * x * (T - 1); z["down"] += times * x; z["drawn"] += times * e * T * s.forms(ns)
        np_, nb, nq = k if s.all else 2, k if approve else 2, k if s.packed else min(3, k)
        tw, ty = (y, y if late else e3) if flat else (a, y)
        send(tw, s.fetch(s.one, 1), s.fetch(s.one, wide)); send(ty, s.fetch(s.two, 1), s.fetch(s.two, wide)); cov = a * s.topB / wide * approve + s.x * s.all * (tw * s.fetch(s.one, wide) + ty * s.fetch(s.two, wide))
        if flat:
            if late: verdict(e3, [(sp, EP, np_), (sb, FB, nb), (sq, EQ, nq)])
            else: verdict(y, [(sp, EP, np_), (sb, FB, nb)]); verdict(e3, [(sp, EP, np_), (sb, FB, 2), (sq, EQ, nq)])
            r, labels, work, early = (3, 5, 8 + late), 2 * y + 2 * e3, 0.2, sum(s.sh[x][0] * s.sh[x][1] + s.sh[x][2] for x in s.one)      # early: products of check 1 that run beside the last Mark
        else:
            def fold(xp, op, xb, ob):
                at = max(7 + late + len(blocks(xp)), 8 + len(blocks(xb))); bp, bb = blocks(xp, at - 7 - late), blocks(xb, at - 8)
                return values(bp) * EP + values(bb) * EB + op * EP + ob * EB, (2 * bp[0] - 2) * EP, at, op, ob, values(bb) + ob
            two = sum(j * h + b for j, h, b in (s.sh["w"], s.sh["F"])), P.rows_of("wF")
            assert not s.all
            size, first, at, op, ob, xb = max(fold(s.pp, 1, s.pb, 1), fold(two[0], 2, two[1], 2))
            send(e3, size, size); send((y - e3) * (not late), first, first); z["drawn"] += e3 * (T * (op * EP + ob * FB) - xb * (EB - FB))
            verdict(e3, [(sp, EP, np_), (sb, FB, nb), (sq, EQ, nq)]); r, labels, work, early = (4, 7, at + 4), a + 2 * e3, 2.5, 0.6 * s.pp * (1 - 1 / (first / EP / 2 + 1))
        lo, zz = (ceil(P.nw / wide) * 23 / 8, sum(ceil(P.parts[x][0] / wide) for x in "KF") * 23 / 8) if s.packed else (s.lowB * half, s.zB * half)
        send(e3, s.lowB, lo, False); send(e3 * share, mean * 23 / 8, mean * 23 / 8 * half, False); verdict(e3 * share, [(sq, EQ, nq if s.packed else 1)]); z["up"] += zz
        secs = 8 * s.x * z["drawn"] * s.keys / s.rate + (labels + share) * s.keys * LABEL + e3 * (s.pp * s.TP * work + P.nw * 121e-9) + (not late) * (y - e3) * early * s.TP * work + 8 * ((cov + s.packed * (lo + zz)) * s.cov + z["down"]) / KMAC
        return dict(up=z["up"], down=z["down"], secs=secs, rounds=e1 * r[0] + e2 * r[1] + e3 * (r[2] + 2 * share) - (e3 - 1) + approve, a=a, gates=e3)

    def later(s, n=1, late=False):
        p = s.after(n, late); bs = [(v, s.batch(m, s.k * s.a * p["gates"] / p["a"])) for m, v in pool(s.k, s.a, 1 if s.lead else s.k, s.P.p1).items()]
        mean = lambda x: sum(v * b[x] for v, b in bs); signs = mean("made") / p["a"]
        return dict(up=(mean("up") / signs + p["up"]) / 1e3, down=(mean("down") / signs + p["down"]) / 1e3, post=p["up"] / 1e3, rounds=p["rounds"], secs=mean("secs") / signs + p["secs"],
                    ahead=bs[-1][1]["rounds"], split=bs[-1][1]["split"], aes=log2(mean("aes") / signs) + 64)

    def first(s, K):
        r = Slots(s.P, s.prof, s.M, s.f, s.k, s.T, K, s.packed, s.brief, s.keccak); b = r.batch(r.a, 2)
        return (b["up"] + r.after()["up"]) / 1e3, 1 - (1 - 1 / s.wave(1)[0]) ** b["made"]

    def keygen(s):
        P, (per, bits) = s.P, (5, 4) if s.P.S.ETA == 4 else (7, 3); c, keep = ceil((P.nw + P.ny) / s.k), s.keep(6)
        n = per * s.n * ceil(ceil((c + int(c * ((1 / keep - 1) if P.p == 509 else 1 / 16)) + (5 if P.p == 509 else 3) * isqrt(c) // 2 + 8) / per) / s.n); t = {x: v * keep * n for x, v in key_counts(P, s.code).items()}
        if per == 7:  # the margin on pairs of a trit and a bit
            t["prod_q"] = 4 * (n + n // 5 + 3 * isqrt(n) + 8)
        b, res, ins = t["kept"] + (P.n - 6) * n + 6 * c, 23 * (t["prod_q"] + t["open_q"]) + (23 + P.n) * c, s.k * (t["in_q"] + t["in_p"]); fx = s.fixed(t["products"], ins, 1)
        return ((b + res) / 8 + 70 * s.w / 2 + ins / s.M / 8 + (s.lowB + 32) * (s.f + 1) / s.M + fx["up"]) / 1e3


class Robust(Cost):
    """The count of names_costs.py: words, tallies, audits and the lock among N = 3f + 1."""
    def held(s, k): return 1 + (k - 1) * s.again      # one blind in k slots
    def tally(s, T, e, reply=True): return s.D + e + s.prof.secret, s.D + reply * (T - 1) * (e + s.prof.secret)

    def rbatch(s, N, M, f, products, leaves, prod_p, k):
        flat, keys, known, EB, EP, EQ, dims = M > 3 * f, comb(N - 1, f), comb(N - 2, f), s.EB, s.EP, s.EQ, NC.dims
        x = s.engine(M, f, int(products), leaves + s.leaf * M, flat)
        bb = [] if flat else blocks(ceil(products / k) + M * x["d"]); bp = [] if flat else blocks(ceil(prod_p / k), len(bb))
        link = SE["tree"](x["d"])[0] * EB + (69 + s.prof.numbers) * s.nq / 8 + s.list
        fold, last = (0, 0) if flat else (values(bb) * EB + values(bp) * EP, (EB + EP) * k)
        up = s.D + link + 2 * EB * (f + 1) / M + fold * (2 * f + 1) / M + last * (f + 1) / M
        down, st, each, lock = s.D * (M - 1) + (M - 1) * link + 2 * EB + fold + last, link * ((M - 1) * known + keys) + (2 * EB + fold + last) * keys, EB + EQ + EP, s.D + s.prof.secret
        for e in (EB, each): u, d = s.tally(M, e); up, down, st = up + u, down + d, st + e * dims(N, f, M, 1) * keys
        up, down, st = up + lock, down + lock * (M - 1), st + (each * s.held(k) + (not flat) * (EB + EP) * k) * keys
        return dict(up=up, down=down, secs=8 * st / s.rate + x["secs"] + 7 * keys * LABEL - x["labels"] + prod_p * s.TP * (0.2 if flat else 2.5), rounds=5 + (1 if flat else len(bb) + 2))

    def rafter(s, N, M, T, f):
        P, (A, Y, E1, E2, E3), EB, EP, EQ, dims = s.P, s.wave(1), s.EB, s.EP, s.EQ, NC.dims
        marked, flat, kM, k, keys = A * (1 - P.low * P.zed) + E3 - 1, T > 3 * f, min(M - 2 * f, f + 1), min(T - 2 * f, f + 1), comb(N - 1, f)
        w, (share, mean), half, z = 8 if N + f + 1 > 32 else 5, s.band[f], (f + 1) / T, dict(up=0.0, down=0.0, bits=0.0, labels=A)
        def send(times, size, slots, rate, mask, parts=None):
            sent = size / slots if parts is None else parts
            z["up"] += times * sent; z["down"] += times * size; z["bits"] += times * 8 * rate * (sent * dims(N, f, T, slots) + mask * size)
        def test(times, e, wires, audit=False, rings=2):
            u, d = s.tally(T, e, not audit); z["up"] += times * u; z["down"] += times * d; z["labels"] += times * rings; z["bits"] += times * 8 * 1.3 * e * (wires + dims(N, f, T, 1))
        for times, ps in ((A, s.one), (Y, s.two)):
            j = sum(s.J[x] for x in ps)
            send(times, s.fetch(ps, 1), k, s.x, 1, s.fetch(ps, k)); send(times, j * P.n / 8, 1, s.x, 0); send(times, j / 8, 1, 1, 0, ceil(j / w) * w / 8)
        send(A, s.topB, k, 1, 0, ceil(P.top / (w * k)) * w / 8)
        part = lambda ps: ceil(sum(s.sh[x][0] * s.sh[x][1] for x in ps) / kM) + sum(s.sh[x][2] for x in ps)
        pp, pb = lambda n, m: n * part(s.one) + m * part(s.two), lambda n, m: ceil((P.rows_of(s.one) * n + P.rows_of(s.two) * m) / kM) + 1
        if flat:
            z["labels"] += 3 * (E1 + E2 + E3) + 2 * (E2 + E3); z["up"] += E2 * s.D; z["down"] += E2 * s.D
            z["labels"] += E2 * 2; z["bits"] += E2 * 8 * 1.3 * (EP + EB) * (s.held(kM) + dims(N, f, T, 1))      # commit 1 rides beside the last Mark
            test(E3, EP + EB, s.held(kM)); test(E3, EB + EQ, s.held(kM)); test(marked, EP + EB, s.held(kM), True)
            r, work = (3, 5, 10, 3), 0.2 * (A * pp(1, 0) + Y * pp(0, 1) + E2 * pp(1, 1)) * kM
        else:
            at = max(11, s.folds(pp(1, 1), pb(1, 1))[2]); bp, bb = blocks(pp(1, 1), at - 7), blocks(pb(1, 1), at - 8)
            z["labels"] += 4 * (E1 + E2 + E3) + 3 * (E2 + E3) + (len(bp) + len(bb) + 2) * E3 + E2
            send(E3, values(bp) * EP, 1, s.x, 1); send(E3, values(bb) * EB, 1, 1, 1); send(E2, (2 * bp[0] - 2) * EP, 1, s.x, 1)
            send(E3, kM * (EP + EB), 1, 1.3, 1); test(E3, EP + EB, kM + s.held(kM)); test(E3, EQ, 1, rings=1)
            n, m = marked / 5, 5 * Y * (1 - P.p2) / marked; ap = blocks(int(pp(5, m))); ab = blocks(int(pb(5, m)), len(ap))
            send(n, values(ap) * EP, 1, s.x, 1); send(n, values(ab) * EB, 1, 1, 1); send(n, kM * (EP + EB), 1, 1.3, 1); test(n, EP + EB, kM + s.held(kM), True)
            z["labels"] += n * (len(ap) + len(ab) + 2); r, work = (4, 7, at + 6, 3), (2.5 * (A * pp(1, 0) + Y * pp(0, 1)) + 2 * E2 * pp(1, 1)) * kM
        z["up"] += E3 * (s.lowB + share * mean * 23 / 8) * half + s.zB * half; z["down"] += E3 * (s.lowB + share * mean * 23 / 8); test(E3 * share, EQ, 1, rings=1)
        blinds = A if flat else E3 + marked / 5
        return dict(up=z["up"], down=z["down"], secs=z["bits"] * keys / s.rate + (z["labels"] + blinds) * keys * LABEL + work * s.TP + E3 * P.nw * 121e-9, rounds=E1 * r[0] + E2 * r[1] + E3 * (r[2] + r[3] * share) - (E3 - 1))

    def rrow(s, N, f, M=None, T=None, K=32):
        M = M or N; T = T or M; k = min(M - 2 * f, f + 1); K, best, (A, Y, _, _, E3) = ceil(K / k) * k, None, s.wave(1)
        for code in NC.codes(M, f):
            t, n = s.load(code, A, Y, k > 1), K / A; u, d, w = s.ahead(M, f, t, E3, k, code, N, NC.held(M, f, k)[1] * (k > 1))
            b, p = s.rbatch(N, M, f, t["products"] * n, (t["in_q"] + t["in_p"] + E3 * s.gate * f) * n, t["prod_p"] * n, k), s.rafter(N, M, T, f)
            x = dict(up=(u + b["up"] / n + p["up"]) / 1e3, down=(d + b["down"] / n + p["down"]) / 1e3, post=p["up"] / 1e3, rounds=p["rounds"], ahead=b["rounds"] + sum(s.depth(code)), secs=w + b["secs"] / n + p["secs"], code=code)
            if best is None or x["up"] + x["down"] / 20 < best["up"] + best["down"] / 20: best = x
        return best
