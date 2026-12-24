"""The counts of Serac for each parameter set and each profile of sizes (proofs/other-sets-serac.md).

The model is that of moulin_cores_costs.py and names_serac_costs.py, with the set, the table and the sizes as arguments, and with the
rounding on 44 cells.
"""
import contextlib
import io
import json
from functools import lru_cache
from math import ceil, comb, exp, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr

import _cores as CO
import _sets_serac_top as TOP
from _sets import Set
from _sets_serac_table import P, SETS, TABLES

HERE, Q = Path(__file__).resolve().parent, CO.Q
MC = {"__file__": str(HERE / "moulin_cores_costs.py"), "__name__": "serac"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "moulin_cores_costs.py").read_text().split('print("1. Controls")')[0], MC)
PK, SE, KIT, busiest, squares = MC["PK"], MC["PK"]["SE"], MC["KIT"], MC["busiest"], MC["squares"]
PRODUCTS, FULL_RATE = 7000, CO.AES      # bits of a kit that stand for products, which keep their time on slower streams
pick = lambda n: (16 * n / 11 + 10 * sqrt(n) + 64) / n      # bits of a note for a residue modulo 11: one flag for each candidate, for n places
CO.DIGITS[3] = [(0, 2), (1, 1), (4, 0)]


class Par(Set):
    """A set with Serac's constants. tables: (m, n, variance, hidden variance, compared bits, level, scales)."""

    def __init__(s, name, nu, admit, v1, v2, tables, cells, P):
        super().__init__(name)
        s.nu, s.admit, s.v1, s.v2, s.tables, s.grids, s.P = nu, admit, v1, v2, tables, cells, P
        s.nw, s.nz, s.top = 256 * s.K, 256 * s.L, 6 if name == 44 else 4
        rng, out = np.random.default_rng(7), []
        for _ in range(200):
            t0, total = rng.integers(-4095, 4097, (s.K, 256)), np.zeros((s.K, 256))
            for place, sign in zip(rng.choice(256, s.TAU, replace=False), rng.choice([-1, 1], s.TAU)):
                moved = np.roll(t0, place, axis=1)
                moved[:, :place] *= -1
                total += sign * moved
            out.append(total.ravel())
        s.ct0, s.memo = np.array(out), {}

    def hints(s, spread, edge):
        """The chance of at most omega hints, for low parts uniform up to edge from a cut and added noise of this deviation."""
        if (spread, edge) not in s.memo:
            d = max(spread, 1.0)
            over = lambda a: d * np.exp(-a * a / 2 / d / d) / sqrt(2 * np.pi) + a * ndtr(a / d)
            p, w = (over(s.ct0 - edge) + over(-s.ct0 - edge)) / (2 * (s.G2 - edge)), np.zeros((len(s.ct0), s.OMEGA + 2))
            w[:, 0] = 1
            for j in range(s.nw):
                x = p[:, j:j + 1]
                w, old = w * (1 - x), w
                w[:, 1:] += old[:, :-1] * x
            s.memo[spread, edge] = float(w[:, :s.OMEGA + 1].sum(1).mean())
        return s.memo[spread, edge]

    def bits(s, j):      # bits of a value under cells * 2^j, two to a string on 44 cells
        return j + (5.5 if s.name == 44 else 4)

    def noise(s, T, j, j2):
        return (Q - 1) // (s.CELLS << j) * ((T + 4 ** (j - j2) - 1) / 12) ** 0.5


def batch(p, M, f, products, leaves=0, ring=0, l=256, lr=260, flat=False, own=0, residues=0):
    """seed_engine_costs.batch at the sizes of a profile. own: sums of an own tie modulo 11."""
    blocks, values, tree = SE["blocks"], SE["values"], SE["tree"]
    t, ek, er, ef, n, keys, known = M, l / 8, lr / 2, p.element(Q), p.sums(Q), comb(M - 1, f), comb(M - 2, f)
    d = ceil(log2(leaves / M + (46 + p.numbers) * n + (6 + p.numbers) * own)) if leaves else 0
    link, coins = (tree(d)[0] * ek + ((69 + p.numbers) * n + (6 + p.numbers) * own) / 8, 2 * ek) if leaves else (0, 0)
    main = blocks(products + M * d)
    rings = [(ek, main)] + [(er, blocks(ring, len(main)))] * bool(ring) + [(ef, blocks(residues, len(main)))] * bool(residues)
    fold, each = sum(e * values(b) for e, b in rings) * (not flat), sum(e for e, _ in rings)
    last, verdict, tested = each * (not flat), each + ef * bool(leaves), (2 - flat) * each + ef * bool(leaves)
    tk = SE["T256"] * (ceil(l / 64) / 4) ** 1.58
    parts = dict(name=p.digest + p.mac * (t - 1), link=link + coins * (f + 1) / M, folds=fold * (2 * f + 1) / M + last * (f + 1) / M, verdict=verdict * (t - 1))
    return dict(sent=sum(parts.values()), down=p.digest * (t - 1) + p.mac + (M - 1) * link + coins + fold + last + verdict, parts=parts,
                stream=8 * (link * ((M - 1) * known + keys) + (coins + fold + last + t * tested) * keys), masks=8 * link * ((M - 1) * known + keys), blinds=8 * t * tested * keys, labels=3 * keys * SE["LABEL"],
                secs=tk * (leaves * (SE["LEAF"] + SE["TREE"] / M) + products * (SE["FLAT"] if flat else SE["FOLD"])) + ring * SE["TRING"] * lr / 260 * (SE["FLAT"] if flat else SE["WIDE"]) + 3 * keys * SE["LABEL"])


@lru_cache(None)
def grown(text, digits, mode=2):
    """Sums with no modulus. Gives the Shows and products of the shared sums and, for each line, its operands (shift, digits, count) and its
    largest value. mode 2 takes the chain of the matrix, 1 only the sums of equal columns, and 0 no shared sum."""
    m, one, cost = json.loads(text), 2 ** digits - 1, [0, 0]

    def add(ops):      # ops: (shift, bound, negative)
        top = sum(((2 ** b.bit_length() - 1) if neg else b) << s for s, b, neg in ops)
        cols = [sum(s <= i < s + b.bit_length() for s, b, _ in ops) for i in range(top.bit_length())]
        return top, cols
    if m["k"] == 1:
        rows = [[(0, one, False)] * m["dealers"]]
    else:
        steps, left = CO.network(m) if mode == 2 else ([], [{i: c[r] for i, (c, _) in enumerate(m["cols"]) if c[r]} for r in range(m["k"])])
        word = {}
        for i, (_, c) in enumerate(m["cols"]):
            word[i] = [one] * c
            if c > 1 and mode:
                top, cols = add([(0, one, False)] * c)
                cost[0], cost[1], word[i] = cost[0] + CO.column_shows(cols), cost[1] + SE["products"](cols), [top]
        for new, a, x, b, y in steps:
            top, cols = add([(abs(x) - 1, word[a][0], x < 0), (abs(y) - 1, word[b][0], y < 0)])
            cost[0], cost[1], word[new] = cost[0] + CO.column_shows(cols), cost[1] + SE["products"](cols), [top]
        rows = [[(abs(v) - 1, w, v < 0) for i, v in r.items() for w in word[i]] for r in left]
    return cost[0], cost[1], [([(s, b.bit_length(), 1) for s, b, _ in r], *add(r)) for r in rows]


@lru_cache(None)
def rank11(text, f):
    """Whether each combination of lines with coefficients modulo 11, not all zero, has more than f nonzero entries."""
    m = json.loads(text)
    if m["k"] == 1:
        return True
    E, x = np.array([col for col, c in m["cols"] for _ in range(c)]).T, np.indices((11,) * m["k"]).reshape(m["k"], -1).T[1:]
    return bool(min(((x[i:i + 10 ** 5] @ E % 11 != 0).sum(1).min() for i in range(0, len(x), 10 ** 5))) > f)


@lru_cache(None)
def core44(text, b, keep):
    """Shows and products for one output on 44 cells, and the counts that each line leaves modulo 11."""
    k, (shows, prods, rows) = json.loads(text)["k"], grown(text, b)
    shows, prods, carry = shows + sum(CO.column_shows(c) for _, _, c in rows), prods + sum(SE["products"](c) for _, _, c in rows), [len(c) - b for _, _, c in rows]
    best = None
    for mode in (0, 1, 2):
        s, _, top = grown(text, 4, mode)
        plans = [TOP.plan(TOP.columns(*ops, (0, g, 1)), keep) for (ops, _, _), g in zip(top, carry)]
        x = (s + sum(p[0] for p in plans), tuple(p[2] for p in plans), mode, tuple(p[1] for p in plans))
        best = min(best or x, x)
    weight = sum(c * sum(map(bool, col)) for col, c in json.loads(text).get("cols", [[[1], json.loads(text)["dealers"]]])) / k
    return (shows + best[0]) / k + 1, (prods + best[0]) / k + weight, best[1], weight, best[2:]


@lru_cache(None)
def top44(left, n):
    """Shows and products of an attempt modulo 11, in the mean over the lines: the kept bits, the carry and n dithers."""
    cs = [tuple(a + b for a, b in zip(c, TOP.columns((0, 4, n), (0, 1, 1)))) for c in left]
    return np.array([sum(TOP.plan(c)[0] for c in cs), sum(map(TOP.products, cs))]) / len(left)


@lru_cache(None)
def through(text, left):
    """The same if the picks of a group pass through the chain of a matrix, in the mean over pairs of lines, and the part of the chain that serves."""
    out = []
    for mode in (0, 1, 2):
        s, prods, rows = grown(text, 4, mode)
        cs = [tuple(a + b for a, b in zip(c, TOP.columns(*ops, (0, 1, 1)))) for ops, _, _ in rows for c in left]
        out.append((s / len(rows) + sum(TOP.plan(c)[0] for c in cs) / len(cs), prods / len(rows) + sum(map(TOP.products, cs)) / len(cs), mode))
    return min(out)


class Group(SE["Cores"]):
    """M of N holders prepare on k slots, T sign, and checks fold if M <= 3f."""
    total, chains = PK["floored"], True

    def __init__(s, par, prof, M, f, T, k=1, N=None, most=None, own=False):
        super().__init__(M, f, T)
        s.par, s.prof, s.N, s.slots, s.own = par, prof, N or M, k, own * ceil(prof.link_bits / log2(11)) * (par.name == 44)
        s.w8 = 8 if (k > 1 and not N) or (N and N + (most or k) > 32) else 5
        s.l, s.lr = (ceil(x / s.w8) * s.w8 for x in (prof.ell, prof.ell_ring))
        s.more, s.cover, s.flat = comb(s.N - 1, f) / comb(M - 1, f), 0, (M > 3 * f if N else k > 1)
        if k > 1:
            s.win, s.show, s.d, s.cover = M, 1 / k, M - 1, PK["family"](M, f, k)[3] / k
        s.keys, s.bare = s.keys * s.more, comb(s.N - 2, f)      # a value known to another party lies on the seeds of the sets that miss both
        s.known = ((M - 1) * s.bare + s.keys) / M      # the mean over dealers, since an owner reads all seeds that it holds
        s.ek, s.er, s.ef, s.ep = ceil(ceil(prof.ell / 5) * 5 / 8), ceil(prof.ell_ring / 5) * 5 / 2, prof.element(Q) + 1, prof.element(par.P)

    def matrices(s):      # a matrix for six cheaters also serves beside five
        return super().matrices() + [m for m in CO.MATRICES if s.f == 5 and m["f"] == 6 and m["dealers"] <= s.M]

    def _masks(s, n): return super()._masks(n) + n * s.cover
    def _own(s): return ((s.T - 1) * s.bare + s.keys) / s.T * s.sbit

    def batch(s, rows, leaves, ring=0, key_tags=0):
        x = batch(s.prof, s.M, s.f, int(rows), leaves, int(ring), s.l, s.lr, s.flat, s.own * bool(leaves))
        wide = 8 * (s.slots - 1) * s.M * s.keys * (s.l / 8 + s.lr / 2 * bool(ring)) * CO.AES / FULL_RATE      # a blind in further slots reads the same pieces
        link = x["masks"] * ((s.M - 1) * s.bare + s.keys) / ((s.M - 1) * comb(s.M - 2, s.f) + comb(s.M - 1, s.f))      # masks of the links of all M dealers
        stream = s.more * (x["stream"] - x["masks"]) + link + (s.more - 1) * x["labels"] * CO.AES
        return dict(sent=x["sent"], down=x["down"], stream=stream + wide + (x["secs"] - rows * 15e-9 - leaves * 62e-9) * CO.AES,
                    verdict=x["parts"]["verdict"] / (s.M - 1), blinds=s.more * x["blinds"] + wide)

    def ring_batch(s, rows, n, products):
        x, y = s.batch(rows, 0), s.batch(rows, 0, products)
        return {key: x[key] + (y[key] - x[key]) * n / 4 for key in x}

    def cores(s, b, top, pre, merged=False):
        """The loads of a core: one for each matrix, and on 44 cells for each number of kept bits."""
        if s.par.name != 44:
            return [dict(s.core(b, m, top, pre), left=None) for m in s.matrices()]
        out = []
        for m in s.matrices():
            if merged and (m["dealers"] > s.T + (m["k"] == 1) or not rank11(json.dumps(m), s.f)):
                continue
            for keep in (5, 6, 7):
                sh, rows, left, weight, _ = core44(json.dumps(m), b, keep)
                if sh > 300:
                    continue
                D = m["dealers"] / m["k"] - (m["k"] == 1)
                bits = 24 + (pick(80 * s.par.nw * D / s.T / s.slots) if merged else 4)
                out.append(dict(show=sh + pre, masks=sh + pre, deal=D * bits, every=0, signer=0, down=D * bits, stream=D * s.known * (bits + 4 * merged + 40) + s._masks(sh + pre), cut=CO.cut(m["weight"], b), rows=rows + pre + D,
                                leaves=(23 + 4 * bool(s.own)) * D, dealers=0 if merged else m["dealers"] - (m["k"] == 1), left=left, weight=weight, name="%d lines on %d dealers, %d kept" % (m["k"], m["dealers"] - (m["k"] == 1), keep), matrix=m, keep=keep))
        return out

    def tries(s, j, j2, top, low, masks, core, later=None, count=128):
        """The load of an attempt. later, for the option: whether the block is carried. Plain dithers are f picks and a value of a set (f + 1 picks in the robust form)."""
        if s.par.name != 44:
            return s.attempt(j + 4, j2 + 4, top, low, masks)
        plain = (s.f + bool(s.own), *top44(core["left"], s.f + 1), "plain", None)
        codes = [(m["dealers"] / m["k"], *through(json.dumps(m), core["left"])[:2], "%d lines on %d" % (m["k"], m["dealers"]), m) for m in ([core["matrix"]] if later else s.matrices() * s.chains)
                 if m["k"] > 1 and m["dealers"] <= s.T and rank11(json.dumps(m), s.f)]
        out = []
        for held, t, rows, name, chain in [(0, *top44(core["left"], 0), "none", None)] if later is False else codes if later and codes else [plain] + codes:
            notes, t = held * pick(count * s.par.nw * max(held, 1) / s.T / s.slots), t + 1
            out.append(dict(show=low + t, masks=masks + t, deal=0, every=0, signer=s.par.bits(j) + notes / s.T, down=s.par.bits(j2) + notes, stream=s._masks(masks + t) + (4 * notes + 2 * (s.f + 1)) * s._own() + 8 * s.keys / s.M,
                            cut=44, rows=low + rows + s.f + 2, leaves=0, dealers=0, picks=held, name=name, chain=chain))
        return min(out, key=lambda x: s.total([(x, 1, s.par.nw)])[0])

    def place(s, m, n, t):
        """Bits for one place of a nonce."""
        gates, lifts, u = 2 ** m - m - 1 + t + m, squares(n, m) + n, n / s.par.L
        (t16, t32), big = (0.73, 1.75) if s.w8 == 8 else (0.38, 1.04), (2 + 1 / s.par.L) * (n > 16)      # pieces times eight or five coordinates, on 16 or 32 bits
        times = (big * t32 + (m + 1 + 1 / s.par.L - big) * t16) * 1e-9
        return dict(show=(gates + lifts + u) * (1.01 if s.show < 1 else 1), deal=0, dealers=0, every=0, signer=0, down=0, masks=0, leaves=0, rows=gates,
                    stream=s._masks(gates + lifts + u) + (t + m) * s.keys + (times * s.keys + 16e-6) * CO.AES)


def configs(e, tops, merged=False):
    """All profiles of a row, with the chances of an attempt."""
    p, T, h = e.par, e.T, max(e.T - e.f, 1)
    for top in tops if p.name != 44 else ("binary",):
        for b in (17, 18, 19, 20) if p.name != 65 else (18, 19):
            for j, j2 in p.grids:
                for pre, low in CO.DIGITS[j2]:
                    if p.name != 44 and j2 < 4:
                        continue
                    options = e.cores(b, top, pre, merged)
                    if p.name != 44:
                        plain = e.cores(b, top, 0)
                        options = [options[min(range(len(plain)), key=lambda i: e.total([(plain[i], 1, p.nw)])[0] * (1 + plain[i]["cut"] * p.nw / Q))]]
                    else:
                        price = lambda c: e.total([(c, 1, p.nw), (e.tries(j, j2, top, low, low, c), 1.6, p.nw)])[0] * (1 + c["cut"] * p.nw / Q)
                        options = [min(options, key=price)]
                    for core in options:
                        joint = comb(e.N, e.f) * 255 / 12 / 256 if top == "ring" else 0
                        spread, lost = sqrt(T * p.v2 / h + p.noise(T, j, j2) ** 2 + joint), core["cut"] + p.CELLS
                        window, hint = (1 - (2 * p.CELLS * p.BETA + lost) / Q) ** p.nw, p.hints(round(spread, -2), round(p.BETA + lost / (2 * p.CELLS), -1))
                        for m, n, var, hid, t, level, scales in p.tables:
                            for k in scales:
                                step = k * Q / 2 ** n
                                sigma, B, circle = sqrt(step ** 2 * (var + T * hid / h) + T * p.v1 / h), p.nu / (sqrt(var) * step), 2 ** n / (var * step)
                                test, norm = exp(-level * B) * (1 - exp(-circle / 64)) * 64 / circle, (1 - 2 * ndtr(-(p.G1 - p.BETA) / sigma)) ** p.nz
                                if norm > 0.9:
                                    yield dict(top=top, b=b, j=j, j2=j2, pre=pre, low=low, core=core, window=window, hint=hint, norm=norm, test=test, m=m, n=n, t=t, k=k, sigma=sigma, B=B, var=var,
                                               form=(top, b, j, j2, pre, m, n, k))


@lru_cache(None)
def dims(N, f, T, k):
    """Mean number of values that a seed gives for one element of a word among T senders on k slots."""
    return sum(comb(T - 1, u) * comb(N - T, f - u) * max(T - k - u, 0) for u in range(f + 1)) / comb(N - 1, f)


def price(e, c, stages, ahead, alone=False, names=False, merged=False, size=128, kits=256, rho=1 / 64, first=False, join=4, masks=8, plan=None):
    """kB sent by the busiest party and received by a signer, rounds and seconds for a later signature, or for a first batch."""
    p, z, T, f, M, N, AES, LABEL = e.par, e.prof, e.T, e.f, e.M, e.N, CO.AES, SE["LABEL"] * CO.AES
    nw, nz, top, core, window, test, fit, n = p.nw, p.nz, c["top"], c["core"], c["window"], c["test"], c["hint"] * c["norm"], c["n"]
    ek, ef, ep, dg, sec, pb = e.ek, e.ef, e.ep, z.digest, z.secret, ceil(log2(p.P) / 8)
    ew, resp, lowb, topb = e.er if top == "ring" else ek, nz * 23 / 8, nw * 23 / 8, nw * p.top / 8
    x, a = window ** (1 / stages), 1 / (p.admit * window * test * fit)
    opened, void = p.admit * sum(x ** i for i in range(stages)), T * nw / Q
    cores, last, calls, tries = a * opened / stages, a * p.admit * x ** (stages - 1), 1 / (test * fit), (a + ahead) / (1 - void)
    rounds, kept, spent = (1 + (1 - p.admit) * a if ahead else a) + a * opened + (1 + alone) * calls, last, calls      # after a refused challenge the next top travels alone
    if plan:      # a schedule on blocks of attempts
        tries, cores, last, kept, calls, spent, rounds = plan["tops"] / (1 - void), *(plan[key] for key in ("cores", "last", "kits", "calls", "nonces", "rounds"))
    used, audits = tries, names * (a + ahead) * rho / (1 - rho)
    tries += audits / (1 - void)
    nb, kb = ceil(size / 4 / e.slots) * e.slots, kits
    made, fresh, kn, count = cores + tries * void + audits, spent + audits + names * tries * void, kept, size
    if first:      # one batch of six attempts on new cores and nonces, with four kits
        made, count, kb, kn, tries, used = 6, 6, 4, 4, 6, 6
        fresh = nb = ceil(6 / e.slots) * e.slots
    att = e.tries(c["j"], c["j2"], top, c["low"], c["low"], core, count=count)
    if merged:      # an attempt on a new block takes no pick, and a later one takes one from each dealer of the group
        new, later = (e.tries(c["j"], c["j2"], top, c["low"], c["low"], core, x) for x in (False, True))
        att = {key: (made * new[key] + (tries - made) * later[key]) / tries for key in att if key not in ("name", "chain")}
    per, no = tries / count, e.place(c["m"], n, c["t"])
    fx = e.batch(nw * (core["rows"] * made + att["rows"] * tries) / per, nw * core["leaves"] * made / per, (top == "ring") * nw * (3 * made + tries) / per)
    stock, pool = e.ring_batch(nz * no["rows"] * nb, n, nz * ((c["m"] + 1) * nb + 1)), e.ring_batch(KIT["gates"] * kb, 41, 41 * kb)
    wide, both, helper = 8 * ew * (e.slots - 1) * e.keys * (N != M or names or e.slots > 1) * AES / FULL_RATE, [0, 0, 0], 0
    if alone:
        pair = ew + ef
        tags = pair * T * (2 * f + 1) / M
        fx["sent"], fx["stream"] = fx["sent"] + count * tags, fx["stream"] + count * tags * 8 * e.keys
        helper = fresh * 256 * ep + kn * (64 * ek + ep + (ek + ep) * T) + kn / kb * 130 * ep
        online = used * topb + lowb * cores + last * (pair * (T - 1) + pb)
        rel = [calls * ((ek + ep) * (T + 1) + resp), calls * 200, kn * (ek + ep) * (T + 1) * 8 * e.keys]
    else:
        keys = (f + 1) * (ek + ep + ef + ew)
        online = (used * topb + lowb * cores) * (f + 1) / T + (kept if plan else last) * pb
        rel = [calls * (keys + resp), calls * 200, calls * (2 * keys * 8 * e.keys + (f + 1) * wide)]
    if names:
        tally = lambda m, size, listed=True: (dg + sec + size, dg + listed * (m - 1) * (sec + size))
        add = lambda to, m, y: [to.__setitem__(i, to[i] + m * y[i]) for i in range(3)]
        for y, rings in ((fx, 2 + (top == "ring")), (stock, 2), (pool, 2)):      # tallies for Join and the check, with a label for words in each ring, the lock, and the coordinator's bytes
            v = y["verdict"]
            y["sent"] += tally(M, ek)[0] + tally(M, v)[0] + dg + sec - z.mac * (M - 1) - v * (M - 1)
            y["down"] += tally(M, ek)[1] + tally(M, v)[1] + (dg + sec) * (M - 1) + sec - z.mac - v
            y["stream"] += (8 * (ek + v) * dims(N, f, M, 1) + (1 + rings) * LABEL) * e.keys - y["blinds"] * (1 - 1 / M)
        er = e.lr * n / 8      # the values u open in a run of their own
        fold = 0 if M > 3 * f else (SE["values"](SE["blocks"](nz)) + e.slots) * er
        stock["sent"] += tally(M, er)[0] + fold
        stock["down"] += tally(M, er)[1] + fold
        stock["stream"] += e.keys * (8 * (nb * 32 * n / e.slots * dims(N, f, M, e.slots) + (er + fold) * (1 + dims(N, f, M, 1)) + er * (e.slots - 1)) + (3 + 5 * bool(fold)) * LABEL)
        out, dT = (N - 1 - f) / (N - 1), dims(N, f, T, 1)
        listed, mk = resp + sec + dg * ceil(log2(size * masks)), (1 + (T - 1) * out) * nz * 40 * e.keys
        pairs, share = 8 * ek * e.keys * (comb(T - 1, 2) * out * (N - 2 - f) / (N - 2) + (T - 1) * out), nz / 8 * (n - ((c["k"] & -c["k"]).bit_length() - 1))
        dith = (2 + 64 / 11 * att["picks"] / (f + 1) if p.name == 44 else 4) * nw
        up = tally(T, ek)[0] + ek * T + share + (23 - p.bits(c["j"])) * nw / 8 + listed + 64 * n * e.w8 / 8 + 2 * ef + ek + (dith / 8 if top == "binary" else ef)
        lists = (1 + (T - 1) * out) * LABEL * e.keys
        audit = (up, tally(T, ek)[1] + dg, mk + pairs + lists + (top == "binary") * (f + 1) * out * dith * e.keys + 8 * ek * e.keys * (T * out + dT) + 4 * LABEL * e.keys)
        dispute = (listed + ef * (T - 1) + z.claim_sig + ef * T, dg + (T - 1) * (z.claim_sig + 300), mk + pairs + lists + (T - 1) * (1 - out) * (8 * ek + LABEL) * e.keys + 2 * LABEL * e.keys)
        check3 = lambda listed, m=ew + ef + ep, rings=3: (*tally(T, m, listed), (8 * 1.3 * m * (1 + dT) + (1 + rings) * LABEL) * e.keys + wide)
        refused, miss = a - calls, calls * test * (1 - fit)
        add(both, tries, (sec, sec * (T - 1), 8 * ek * (1 + (T - 1) * out) * e.keys))
        add(both, used, (sec, sec * (T - 1), 0))
        add(both, per, (dg, dg * (T - 1), (masks * (nz * 40 + LABEL) + 2 * LABEL) * e.keys))
        add(both, refused / join, check3(False, ew + ef + ep * (third := 1 - (1 - (last - calls) / max(refused, 1e-9)) ** join), 2 + third))
        add(both, audits + tries * void, audit)
        add(both, miss, dispute)
        add(rel, calls * (1 - test) + miss, check3(True))
        add(rel, miss, (resp, f, 0))
    kit = (KIT["gates"] + KIT["lifts"]) / 8
    every = fresh / nb * stock["sent"] + kn * (kit * e.show * e.win / M + pool["sent"] / kb)
    got = fresh / nb * stock["down"] + kn * (kit + pool["down"] / kb) + used * topb + lowb * cores + both[1] + rel[1]
    more = kn * (KIT["gates"] + KIT["drawn"] - PRODUCTS * (1 - CO.AES / FULL_RATE)) * e.keys + fresh / nb * stock["stream"] + kn / kb * pool["stream"] + both[2] + rel[2]
    y = busiest(e, [(core, made, nw), (att, tries, nw), (no, fresh, nz)], online + both[0] + rel[0], fx, per, every, helper)
    one = lambda item, m: e.total([(item, 1, m)])[0]
    return dict(kB=max(y[:3]), helper=y[1], down=y[4] + got / 1e3, secs=y[5] + more / AES, rounds=rounds, after=(online + both[0] + rel[0]) / 1e3, c=c, plan=(stages, ahead),
                uses=(a, cores, calls, last), opens=(audits + tries * void + calls * test * (1 - fit)) / per, reach=calls * test / a, parts=(one(core, nw), one(att, nw), one(no, nz)), dither=att.get("name", ""), chain=att.get("chain"))


def sweep(e, plans=((1, 1), (2, 1), (3, 1), (3, 0)), tops=("binary", "ring"), merged=False, only=None, **k):
    """The cheapest profile for each plan (stages, attempts ahead)."""
    cs = [c for c in configs(e, tops, merged) if only in (None, c["form"])]
    return [min((price(e, c, *plan, merged=merged, **k) for c in cs), key=lambda x: x["kB"]) for plan in plans]


def keccak(fn):
    """The same call with streams at a tenth of the rate of AES."""
    keep = CO.AES
    CO.AES = keep / 10
    try:
        return fn()
    finally:
        CO.AES = keep


show = lambda x: "%.0f; %.0f at %.1f" % (x["kB"], x["down"], x["rounds"])
tell = lambda x: ("%s, b %d, cells %d, %d, table m %d n %d k %d, sigma %.0f, B %.4f, test %.3f, window %.3f, hints %.3f, norm %.3f; %.2f attempts, %.2f cores, %.2f nonces, %.2f kits; a core %.1f, an attempt %.1f, a nonce %.1f kB; %.1f kB after the message"
                  % (*(x["c"][i] for i in ("top", "b", "j", "j2", "m", "n", "k", "sigma", "B", "test", "window", "hint", "norm")), *x["uses"], *x["parts"], x["after"]))


def _par(name):
    s = SETS[name]
    rows = [(TABLES[kind]["m"], n, float(TABLES[kind]["var"]), float(TABLES[kind]["s"]), TABLES[kind]["t"], 9.05, scales) for kind, n, scales in s["rows"]]
    grids = ((6, 4), (6, 5), (5, 5), (5, 4), (7, 5), (6, 6), (7, 6)) if name == 44 else ((7, 5), (7, 6), (6, 6), (6, 5)) + ((8, 6), (8, 7), (7, 7)) * (name == 87)
    return Par(name, s["nu"], s["admit"], s["ratio"] * s["w"] ** 2, s["v2"] ** 2, rows if name != 65 else [rows[0][:6] + ((320, 384, 480),)], grids, P)


PARS = {name: _par(name) for name in (44, 65, 87)}
