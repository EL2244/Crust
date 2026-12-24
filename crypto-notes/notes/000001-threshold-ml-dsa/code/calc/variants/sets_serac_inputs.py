"""Plays on Tables A to D of proofs/other-sets-serac.md: the rows in which Serac on ML-DSA-44 and ML-DSA-87 differs from its base.

Run:  python3 sets_serac_inputs.py   (one to two minutes)

Signers, a coordinator's tests and a dealer of numbers take messages. Gates, ties, pads, openings, Mask, Release, tallies and nonces are one ideal part on values,
which runs the program that the honest parties have formed and passes only on one view. Its verdict reads T(c) modulo P, formed on values with the tau of the honest signers. Bits that one party knows and values of a set come from seeds,
on all sets up to five holders and on 18 sets among 17. A corrupt party runs the same code with no test, and plays read its state.
In the rows on the profile all callers hand their signers the same false profile, and in the row on kept contexts they approve such a context.
Key generation for signing, pair keys and links are ideal too, and a set-up fixes the length of the seeds only. Where a row says that the dither shows, a judge takes the parts that the adversary lacks from the ideal part,
learns the best guess from values that the adversary holds on one half of the places, and tests it on the other half. The two rows on the factor 44 run on linear forms in four unknowns.
"""
import hashlib
import json
import sys
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

exec((Path(__file__).resolve().parent / "sets_serac_toy.py").read_text().split("def run(")[0])
import _sets_serac_top as TOP
from _inputs_kit import H, Lin, Net, Party, Refused, controls, flow, step
from _sets_serac import core44, rank11
from _sets_serac_round import bits, pairs, value

ONE, TWO = (json.dumps(m) for m in (dict(k=1, dealers=2, weight=2, f=1), next(m for m in CO.MATRICES if (m["f"], m["k"], m["dealers"]) == (2, 2, 4))))
big = lambda *key: json.dumps(next(m for m in CO.MATRICES if (m["f"], m["k"], m["dealers"], m["weight"]) == key))
PAIRS, KEPT, SUMS = {(44, "lean"), (44, "base"), (65, "base"), (87, "large")}, (b"serac/claim", b"seed-engine/"), {"lean": 40, "base": 58}
STORED = {"lean": 26, "base": 32, "large": 36}      # bytes of a seed
BASE = dict(set=44, sizes="lean", table="short", n=16, k=88, T=3, N=3, f=1, b=17, j=5, j2=5, E=ONE, E2=None, chain2=None, closing="listed", option=False, robust=False, holders=(0,), columns=(), lines=(0,), n11=40, places=1024)
gen = lambda *a: np.random.default_rng(np.frombuffer(flow(32, *a), np.uint64))
count = lambda n: int(16 * n / 11 + 10 * n ** 0.5) + 64
matrix = lambda text: (lambda m: np.ones((1, m["dealers"]), int) if m["k"] == 1 else np.array([c for c, n in m["cols"] for _ in range(n)]).T)(json.loads(text))
def on(net, rule): net.met.add(rule); return rule not in net.drop      # a rule on programs, which all parties read alike


def doubled(cols, const):
    """A table with words of four bits, in which five residues have a second word. Its second input bit picks between the two."""
    code, read = TOP.table(cols, const); spare, r = [w for w in range(16) if read[w] is None], np.array([v or 0 for v in read])[value(code)]
    word = np.where((r < 5) & (sum(cols, [])[1] == 1), np.array(spare)[r % 5], value(code))
    return bits(word, 4), [spare.index(w) if v is None else v for w, v in enumerate(read)]


@lru_cache(None)
def one_word(kind):
    """True if each table gives one word for each residue and distinct words to distinct residues, on all inputs. The kind "none" opens the last bits as they are, and "double" is that of doubled()."""
    for c in TOP.TABLES:
        x = np.array(list(product((0, 1), repeat=sum(c)))).T; at = np.cumsum((0,) + c); cols = [list(x[at[i]:at[i + 1]]) for i in range(5)]
        word = value(TOP.table(cols, 0)[0]) if kind == "listed" else value(list(x)) if kind == "none" else value(doubled(cols, 0)[0])
        if {len(set(word.tolist())), len(set(zip(word.tolist(), (sum(x[at[i]:at[i + 1]].sum(0) << i for i in range(5)) % 11).tolist())))} != {11}: return False
    return True


class Gates(Rounding):
    narrow, raw, table = False, False, staticmethod(TOP.table)
    def chain(s, words, mode):
        if not (s.narrow and len(words[0]) == 4): return super().chain(words, mode)
        add = s.add; s.add = lambda ops: add([(w, 10 if len(w) == 4 and b == 15 else b, h) for w, b, h in ops])      # a word of four bits counts as 10
        try: return super().chain(words, mode)
        finally: del s.add
    def top(s, line, J, four, eleven):
        """The six bits, the residue for each word, and the word that opens."""
        middle, two, cols, const = line
        ops, fixed = eleven if isinstance(eleven, tuple) else ([(bits(a, 4), 0) for a in eleven], 0)
        carry = (value(middle) + (J % 2 ** s.j >> s.j - s.j2)) >> s.j2
        c0, c1, cols, const = [two[0], carry] + [a & 1 for a in four], [two[1]] + [a >> 1 for a in four], [list(c) + [carry] * (i == 0) for i, c in enumerate(cols)], const - fixed
        for w, h in ops:
            for i, x in enumerate(w): flip = (i + h) // 5 % 2; cols[(i + h) % 5].append(x ^ flip); const -= flip * 2 ** ((i + h) % 5)
        last = TOP.add(cols, const, TOP.plan(tuple(map(len, cols)))[1]); code, read = s.table(*last)
        return value([np.bitwise_xor.reduce(c0), np.bitwise_xor.reduce(c1) ^ pairs(c0)] + code), read, value(sum(last[0], [])) if s.raw else value(code)


def program(s, p, req):
    """Roles, groups and counts, from the profile and the request."""
    S, turn, g = req["S"], req["turn"], len(p["lines"]); at = lambda i, t: S[(i + t) % len(S)]
    out = []
    for a, old in enumerate(req["blocks"]):
        t = s.turns[old] if old and p["option"] and on(s.net, "record of columns") else turn
        pick = not p["option"] or bool(old) and on(s.net, "new picks")
        cols = tuple(at(i, t) for i in p["columns"]); hold = tuple(at(i, turn) for i in p["holders"])
        out.append(dict(old=old, hold=hold, cols=cols, pickers=(cols or hold) if pick else (), each=p["places"] // (g if cols else 1), turn=t))
    return out
def picks(net, prog, notes, j, kind="h"):
    """For each attempt the positions of the candidates that j picks, and its run."""
    at, out, start = np.flatnonzero(notes[kind, j]), [], 0
    for A in prog:
        n = A["each"] * (A["pickers"].count(j) if kind == "h" else A["cols"].count(j) * (not A["old"]))
        mine = at[start:start + n]; first = at[start - 1] + 1 if start and len(at) >= start else 0
        out.append((mine, first, mine[-1] + 1 if len(mine) else first)); start += n * on(net, "one pick")
    return out
unfit = lambda note, n: len(note) != count(n) or not np.isin(note, (0, 1)).all()
def wanted(p, prog, j, kind): return sum(A["each"] * (A["pickers"].count(j) if kind == "h" else p["option"] * A["cols"].count(j) * (not A["old"])) for A in prog)


class Engine:
    def __init__(e, net, p, C, size):
        e.net, e.p, e.C, e.blocks, e.att, e.views, e.terms, e.alpha, e.forms = net, p, C, {}, {}, {}, {}, {}, {}
        N, f = p["N"], p["f"]; e.sets = list(combinations(range(N), f)) if N < 6 else [tuple(sorted(C))] + [tuple(sorted((i + t) % N for t in range(f))) for i in range(N)]
        e.seed = {U: net.rng.bytes(size) for U in e.sets}
        if p["set"] == 44:
            e.R = Gates(json.loads(p["E"]), p["b"], p["j"], p["j2"], 6 + (N > 9), (p["j2"] - p["j2"] // 2, p["j2"] // 2)); e.R2 = Gates.__new__(Gates); e.R2.m, e.R2.shows = json.loads(p["chain2"] or p["E2"] or ONE), 0
            e.R.raw, e.R.table = p["closing"] == "none", doubled if p["closing"] == "double" else TOP.table; e.k = len(e.R.E); e.plus, e.minus = (np.tile(v, p["places"] // e.k) for v in (e.R.plus, e.R.minus))
        else: e.R = Sixteen(net.rng, f, p["b"], p["j"], p["j2"], p["places"]); e.plus, e.minus = e.R.plus, e.R.minus
    def known(e, j, size, top, *lab, spy=False):
        """Bits that j knows. With spy, the sum of the pieces that the adversary holds."""
        sets = [U for U in e.sets if j not in U][:None if on(e.net, "all sets") else 1]
        return np.bitwise_xor.reduce([np.zeros(size, np.int64)] + [gen(e.seed[U], j, *lab).integers(0, top, size) for U in sets if not spy or not set(e.C) <= set(U)])
    def of_set(e, hold, size, rid, a):
        U = tuple(sorted(set(hold))); g = gen(e.seed[U], "set", rid, a * on(e.net, "own positions"))
        return U, g.integers(0, 4, size), g.integers(0, 11, size)
    def enter(e, rid, prog, j, W, u, alpha):
        """Entries and parts of signer j. The last one gives all signers their terms d."""
        p, t = e.p, e.terms.setdefault(rid, {}); t[j] = (W, u); e.alpha.update({k: v for k, v in alpha.items() if e.dealer(prog[k[1]], k[2]) == j})
        if len(t) < p["T"]: return
        a, n, d = 44 if p["set"] == 44 else 16, p["places"], {}
        for i, A in enumerate(prog):
            name = A["old"] or (rid, i)
            if not A["old"]:
                if a == 16: e.blocks[name] = e.R.core()
                else:
                    xi = e.xi(rid, i); al = np.array([e.alpha.get((rid, i, c), -x % 11) for c, x in enumerate(xi)]); B = np.minimum(xi + xi // 1023, 2 ** 23 - 1)
                    e.blocks[name] = (e.R.E @ xi).T.ravel() % q, e.R.core(list(B), list(-xi % 4), list(al)), (al + xi) % 11
                    e.forms.setdefault(rid, []).append(sum((B >> t & 1) * (2 ** t % 11) for t in range(10)) + al)      # V' of the own tie
            u0 = 0
            if a == 44 and not p["robust"]: U, l0, h0 = e.of_set(A["hold"], n, rid, i); u0 = crt(l0, h0 * (not A["cols"]))
            U = u0 + sum(x[1][i] for x in t.values()); d[i] = e.net.rng.integers(0, q, (p["T"], n))
            d[i][-1] = (sum(x[0][i] for x in t.values()) + (U - e.blocks[name][0]) % q * pow(a, -1, q) - d[i][:-1].sum(0)) % q; e.att[rid, i] = dict(U=U, block=name, d=d[i])
    def dealer(e, A, c): return A["cols"][c] if e.p["option"] else (c + 1) % e.p["T"]
    def xi(e, rid, i): return gen(b"".join(e.seed.values()), "xi", rid, i).integers(0, q, (e.R.E.shape[1], e.p["places"] // e.k))
    def run(e, rid, honest):
        """Gates on the view of the honest parties. Gives False if they differ."""
        views = [e.views.get((rid, j)) for j in honest]
        if None in views or any(H(v) != H(views[0]) for v in views): return False
        prog, notes, Js = views[0]; p, n = e.p, e.p["places"]
        for i, (A, J) in enumerate(zip(prog, Js)):
            x, J = e.att[rid, i], J << p["j"] - p["j2"]; xi, held = e.blocks[x["block"]][:2]; a = 44 if p["set"] == 44 else 16
            x.update(J=J, x=(xi + ((q - 1) * J >> p["j"])) % q)
            if a == 16:
                u = np.array([e.known(j, n, 16, "u", rid, i) for j in A["hold"]]); x.update(W=(e.R.top(held, J, u) - (J >> p["j"])) % 16, read=None); x["w1"] = (x["W"] + (J >> p["j"])) % 16; continue
            four, h = [e.known(j, n, 4, "l", rid, i) for j in A["hold"]], []
            for c, j in enumerate(A["pickers"]):
                at = picks(e.net, prog, notes, j)[i][0][A["pickers"][:c].count(j) * A["each"]:][:A["each"]]
                h.append(np.append(e.known(j, len(notes["h", j]), 16, "h", rid)[at], np.zeros(A["each"] - len(at), int)))
            if not p["robust"]: _, l0, h0 = e.of_set(A["hold"], n, rid, i); four.append(l0); h += [h0] * (not A["cols"])
            if A["cols"] and h: e.R2.narrow = not on(e.net, "counts as 15"); via = e.R2.through(h, 2)
            W, word, read, g = np.zeros(n, int), np.zeros(n, int), {}, len(p["lines"]); both = int(np.lcm(g, e.k))
            for r in range(both):
                line = [[y[r // e.k::both // e.k] for y in part] for part in held[r % e.k][:2]] + [[[y[r // e.k::both // e.k] for y in c] for c in held[r % e.k][2]], held[r % e.k][3]]
                cut = lambda w: [y[r // g::both // g] for y in w]
                el = ([], 0) if p["lines"][r % g] < 0 else ([(cut(w), sh) for w, sh in via[p["lines"][r % g]][0]], via[p["lines"][r % g]][1]) if A["cols"] and h else [y[r::both] for y in h]
                W[r::both], read[r], word[r::both] = e.R.top(line, J[r::both], [y[r::both] for y in four], el)
            x.update(W=W, read=read, word=word, w1=reading(W, read, J, p["j"]))
        return True
    def meets(e, att, j, d): return not ((d - e.att[att]["d"][j]) % q).any()      # cells and parts against the d_j that was entered: the part of the robust file's test under chi' that reads no noise, pad or dither
    def weighs(e, att, j, l, run):
        """The part of the weighted sum of (A3) on the l_j and the run of j: the claimed bits against the true ones between the ends that honest signers form, with zeros as fill."""
        prog, notes, _ = e.views[att[0], e.honest[0]]; a, z = picks(e.net, prog, notes, j)[att[1]][1:]; true = e.known(j, len(notes["h", j]), 16, "h", att[0])[a:z]; fill = lambda v: np.append(v, np.zeros(max(len(run), z - a) - len(v), int))
        return (l == e.known(j, e.p["places"], 4, "l", *att) * (j in prog[att[1]]["hold"])).all() and (fill(run) == fill(true)).all()
    def entered(e, att, j, u): return (u == e.terms[att[0]][j][1][att[1]]).all()      # the part of the test under chi' that reads the dither of j
    def lifts(e, x, U=None):
        """Places at which w1 is no rounding in range of x and the dither of the terms."""
        a = 44 if e.p["set"] == 44 else 16; n = (x["x"] + q * (((x["U"] if U is None else U) - x["x"]) % a) - q * x["w1"] + a * q // 2) % (a * q) - a * q // 2
        return (n < -e.minus) | (n >= q + e.plus)
def reading(W, read, J, j, shift=0):
    t = np.array([[-1 if v is None else v for v in read[r]] for r in range(len(read))])[np.arange(len(W)) % len(read), W >> 2]
    return np.where(t < 0, -1, (crt(W & 3, t + shift) + (J >> j)) % 44)


class Signer(Party):
    def __init__(s, net, j, corrupt=False): super().__init__(net, j, corrupt); s.j, s.turns, s.v, s.rec, s.batch, s.approved, s.lie = j, {}, {}, {}, {}, set(), {}
    @step("prof", "terms")
    def take(s, prof, terms):
        p, on44 = prof, prof["set"] == 44; f, g = p["f"], len(p["lines"]); scales = {(t, n): ks for t, n, ks in SETS[p["set"]]["rows"]}.get((p["table"], p["n"]))
        s.need(listed_pair=(p["set"], p["sizes"]) in PAIRS, terms_of_the_setup=tuple(terms) == (p["set"], p["sizes"]), listed_ring=scales is not None, listed_scale=p["k"] in (scales or [p["k"]]))
        if on44: s.need(cells_fit=1 <= p["j2"] <= p["j"] <= 11, one_word=lambda: one_word(p["closing"]), **{"holders_with_no_set" if p["robust"] else "holders": len(set(p["holders"])) == len(p["holders"]) == f + p["robust"]}, sums_of_the_tie=not p["robust"] or p["n11"] == SUMS[p["sizes"]])
        if on44 and p["E2"]: s.need(**{"rank_of_E" if p["option"] else "rank_of_E2": lambda: rank11(p["E2"], f) and matrix(p["E2"]).shape[1] > f}, columns=len(set(p["columns"])) == len(p["columns"]), own_line=len(set(p["lines"])) == g,
                                    place_in_a_group=min(p["lines"]) >= 0, matrix_from_the_chain=p["chain2"] in (None, p["E2"]))
        if not s.corrupt and (min(p["holders"] + p["columns"]) < 0 or max(p["holders"] + p["columns"]) >= p["T"] or p["j2"] > p["b"] or p["option"] and (p["robust"] or p["E2"] != p["E"])): raise Refused("base")
        s.p = p; return True
    @step("req")
    def request(s, req):
        p, e, j = s.p, s.net.eng, s.j; rid = H("name", req); prog = program(s, p, req); notes, cand, n = {}, {}, p["places"]
        for kind in "ha"[:(1 + p["option"]) * (p["set"] == 44)]:
            cand[kind] = e.known(j, count(wanted(p, prog, j, kind)), 16, kind, rid); notes[kind, j] = s.lie.get("flags", lambda c, k: c < 11)(cand[kind], wanted(p, prog, j, kind)).astype(np.int64)
        s.batch[rid] = dict(req=req, prog=prog, notes=notes, cand=cand); return notes
    def parts(s, rid, notes):
        p, e, j, b, out, alpha = s.p, s.net.eng, s.j, s.batch[rid], [], {}; n, g = p["places"], len(p["lines"])
        for i, A in enumerate(b["prog"]):
            if p["set"] != 44: out.append(e.known(j, n, 16, "u", rid, i) * (j in A["hold"])); continue
            if not (s.corrupt or p["robust"] or tuple(sorted(set(A["hold"]))) in e.seed): raise Refused("not held")      # a set with no seed
            at = picks(s.net, b["prog"], notes, j)[i][0]; h = np.append(b["cand"]["h"][at - s.lie.get("term", 0)], np.zeros(A["each"] * A["pickers"].count(j) - len(at), int)).reshape(-1, A["each"])
            l, name = e.known(j, n, 4, "l", rid, i) * (j in A["hold"]), A["old"] or (rid, i)
            if not A["cols"]: out.append(crt(l, h.sum(0))); continue
            mine, E = [c for c, x in enumerate(A["cols"]) if x == j], matrix(p["E2"])[np.array(p["lines"])] * (np.array(p["lines"]) >= 0)[:, None]      # the line -1 leaves a place out
            if p["option"] and not A["old"]:
                a = b["cand"]["a"][picks(s.net, b["prog"], notes, j, "a")[i][0]].reshape(-1, A["each"]); s.v[name] = [(x + e.xi(rid, i)[c]) % 11 for c, x in zip(mine, a)]; alpha |= {(rid, i, c): x for c, x in zip(mine, a)}
            if p["option"] and len(s.v.get(name, ())) < len(mine) and not s.corrupt: raise Refused("not held")      # a column for which it kept no v
            sums = [((s.v.get(name) or [0])[t] if p["option"] else 0) + (h[t] if len(h) else 0) + np.zeros(A["each"], int) for t in range(len(mine))]
            out.append(crt(l, sum((E[:, c][:, None] * x).T.ravel() % 11 for c, x in zip(mine, sums))))
        return out, alpha
    @step("rid", "notes?")
    def enter(s, rid, notes=None):
        p, e, b = s.p, s.net.eng, s.batch[rid]; b["told"] = notes if notes and not s.keeps("own flags") else None; b["u"], alpha = s.parts(rid, b["told"] or b["notes"]); b["y"], W = [], []
        for i, A in enumerate(b["prog"]):
            y, w = e.noise(s.j, b["req"]["nonces"][i], s.j == b["req"]["S"][0]); b["y"].append(y); W.append(w)
        e.enter(rid, b["prog"], s.j, W, b["u"], alpha | s.lie.get("alpha", lambda r: {})(rid)); return True
    @step("rid")
    def cells(s, rid):
        p, b = s.p, s.batch[rid]; b["d"] = [s.net.eng.att[rid, i]["d"][b["req"]["S"].index(s.j)] for i in range(len(b["prog"]))]; gap, top = width(p)
        b["cells"] = [s.lie.get("cells", lambda d, c: c)(d, d // gap) for d in b["d"]]
        return [None if (d == q - 1).any() else c[0::2] + top * c[1::2] for d, c in zip(b["d"], b["cells"])]
    @step("rid", "notes", "J")
    def reply(s, rid, notes, J):
        p, b = s.p, s.batch[rid]
        s.need(own_note=all((notes[k] == v).all() for k, v in b["notes"].items()), enough_flags=all(v.sum() >= wanted(p, b["prog"], k[1], k[0]) for k, v in notes.items()), range_of_J=all((x < width(p)[1] >> p["j"] - p["j2"]).all() for x in J))
        if not s.corrupt and (any((x < 0).any() for x in J) or any(unfit(v, wanted(p, b["prog"], k[1], k[0])) for k, v in notes.items()) or b["told"] and H(b["told"]) != H(notes)): raise Refused("base")      # forms; notes come once
        b.update(all=notes, J=J); s.net.eng.views[rid, s.j] = (b["prog"], notes, J); return True
    def ready(s, rid):      # the verdict of the ideal part
        for i, A in enumerate(s.batch[rid]["prog"]): s.turns.setdefault(A["old"] or (rid, i), A["turn"]); s.rec[rid, i] = dict(state="ready", J=s.batch[rid]["J"][i] << s.p["j"] - s.p["j2"], read=s.net.eng.att[rid, i]["read"])
    @step("att", "ctx", "msg")
    def top(s, att, ctx, msg):
        r = s.rec[att]
        if not s.corrupt and (r["state"] != "ready" or (ctx, msg) not in s.approved): raise Refused("base")
        s.need(kept_context=not ctx.startswith(KEPT)); r.update(state="top", mu=s.net.eng.mu(ctx, msg)); return s.lie.get("top", 0)      # what its part of Top is off by
    @step("att", "W", "shift?", "limit?")
    def take_top(s, att, W, shift=0, limit=None):
        r, p, e = s.rec[att], s.p, s.net.eng
        if not s.corrupt and r["state"] != "top": raise Refused("base")
        r["W"] = W
        r["w1"] = reading(W, r["read"], r["J"], p["j"], shift if not s.keeps("own plan") else 0) if r["read"] else (W + (r["J"] >> p["j"])) % 16
        if (r["w1"] < 0).any() and s.keeps("code word"): r["state"] = "held" if p["robust"] and s.keeps("held at a word") else "closed"; raise Refused("code word")
        r["ct"] = e.S.challenge(r["mu"], np.maximum(r["w1"], 0).reshape(-1, 256)); r["c"] = e.S.sample_in_ball(r["ct"])
        if not s.corrupt and (star(r["c"], r["c"])[1:128] ** 2).sum() > (limit if limit and not s.keeps("y3") else SETS[p["set"]]["limit"]): r["state"] = "held"; raise Refused("y3")
        r["state"] = "stage"; return r["c"]
    @step("psi", "at", "margin?")
    def window(s, psi, at, margin=None):
        e = s.net.eng; m = margin if margin is not None and not s.keeps("margin") else e.S.CELLS * e.S.BETA
        if not s.corrupt and not ((psi >= e.plus[at] + m) & (psi < q - e.minus[at] - m)).all(): raise Refused("margin")
        return True
    @step("att", "tau?")
    def mask(s, att, tau=None): return tau if tau and not s.keeps("tau") else s.net.eng.S.TAU      # the factor of Gamma_0 that its term of D reads
    @step("att")
    def release(s, att): r = s.rec[att]; r["state"] = "spent"; return 63 if s.keeps("six bits") else 15      # the bits of W under its first wire
    @step("att")
    def refusals(s, att):
        if not s.corrupt and s.rec[att]["state"] != "held": raise Refused("held at a word")
        return s.rec[att]["W"]
    def run_of(s, att, j): b = s.batch[att[0]]; return picks(s.net, b["prog"], b["all"], j)[att[1]][1:]
    @step("att", "ends?")
    def opening(s, att, ends=None):      # (A2), after an ideal echo
        r, b = s.rec[att], s.batch[att[0]]
        if not s.corrupt and r["state"] != "ready": raise Refused("base")
        r["state"] = "audit"; a, z = ends if ends and not s.keeps("ends of a run") else s.run_of(att, s.j); d = b["d"][att[1]]
        l = s.net.eng.known(s.j, s.p["places"], 4, "l", *att) * (s.j in b["prog"][att[1]]["hold"])
        return dict(l=l, run=s.lie.get("run", lambda r, f: r)(b["cand"]["h"][a:z], b["notes"]["h", s.j][a:z]), at=a + s.lie.get("at", 0), low=d if (d == q - 1).any() else s.lie.get("low", lambda d, c: d - width(s.p)[0] * c)(d, b["cells"][att[1]]))      # after a void, d whole
    @step("att", "picker", "index")
    def element(s, att, picker, index):      # single points on an element of 48 candidates; the ideal part opens it
        a, z = s.run_of(att, picker); inside = s.keeps("one run"); t = (a if inside else a // 48 * 48) + 48 * index
        if not s.corrupt and (s.rec[att]["state"] != "audit" or index < 0 or t >= z): raise Refused("base")
        return int(t), int(min(z, t + 48) if inside else t + 48)
def width(p): a = 44 if p["set"] == 44 else 16; return (q - 1) // (a << p["j"]), a << p["j"]
def whole(c, top): return np.stack([c % top, c // top], 1).ravel()      # the two cells of each string


class Lead(Party):
    """The tests of an honest coordinator in the robust form. Each step gives the parties that it names."""
    @step("want", "notes", "cells", "top")
    def first(s, want, notes, cells, top): return {k[1] for k, v in notes.items() if unfit(v, want[k]) or s.keeps("short note") and v.sum() < want[k]} | {j for j, c in cells.items() if s.keeps("two cells") and any(x is not None and (x >= top ** 2).any() for x in c)}
    @step("att")
    def word(s, att):      # change (f). A signer that does not join is late. Tally, echo, claims and pads are one ideal step, which names each opener whose part of Top was off
        if not s.keeps("audit at a word"): return set()
        return {x.j for x in s.net.eng.P if x.refusals(att=att) is None} or {j for j, v in enumerate(s.net.eng.att[att]["off"]) if np.any(v)}
    @step("prog", "att", "notes", "cells", "opened")
    def audit(s, prog, att, notes, cells, opened):      # prog, att, notes and cells come from its own record
        e, (gap, top) = s.net.eng, width(s.net.eng.p)
        ends = lambda j, o: picks(s.net, prog, notes, j)[att[1]][1:] if s.keeps("ends at the coordinator") else (o["at"], o["at"] + len(o["run"]))
        off = lambda j, o, a, z: len(o["run"]) != z - a or s.keeps("flags fit") and ((o["run"] < 11) != notes["h", j][a:z]).any()
        part = lambda j, low: not (low == q - 1).any() if cells[j] is None else ((low < 0) | (low >= gap)).any()
        term = lambda j, low: s.keeps("terms meet their points") and not e.meets(att, j, low if cells[j] is None else whole(cells[j], top) * gap + low)
        true = lambda j, o: not s.keeps("sum on runs") or e.weighs(att, j, o["l"], o["run"])
        def dither(j, o, a, z):      # plain dithers
            A = prog[att[1]]; n = A["each"] * A["pickers"].count(j); h = o["run"][notes["h", j][a:z] > 0][:n]
            return not s.keeps("dither from the flags") or len(h) == n and e.entered(att, j, crt(o["l"], h.reshape(-1, A["each"]).sum(0)))
        return {j for j, o in opened.items() if off(j, o, *ends(j, o)) or part(j, o["low"]) or term(j, o["low"]) or not true(j, o) or not dither(j, o, *ends(j, o))}


class World(Engine):
    """A lying or honest coordinator with T signers. With key=False entries are random values and nothing is signed."""
    def __init__(w, net, C=(), key=False, terms=None, **change):
        p = BASE | change; net.eng = w; w.P = [Signer(net, j, j in C) for j in range(p["T"])]; w.lead, w.S, w.key, w.named = Lead(net, "lead"), Set(p["set"]), key, set()
        w.ok = all([x.take(prof=p, terms=terms or (p["set"], p["sizes"])) for x in w.P])
        if not w.ok: return
        super().__init__(net, p, C, STORED[(terms or (0, p["sizes"]))[1]]); w.honest = [j for j in range(p["T"]) if j not in C]
        if key:
            S, c0, tb, rng = w.S, SETS[p["set"]], TABLES[p["table"]], net.rng; w.step_, w.var, h = p["k"] * q / 2 ** p["n"], float(tb["var"]), p["T"] - p["f"]
            w.V, w.L, w.g = ((float(tb["s"]) * w.step_ ** 2 + c0["ratio"] * c0["w"] ** 2) / h, c0["v2"] ** 2 / h), 2 ** p["n"] / (w.var * w.step_), (P - 1) // (2 * p["k"] * q)
            w.level, w.draw = 9.05 * c0["nu"] / (sqrt(w.var) * w.step_), sampler(p["table"]); (w.s1, w.gam), rho = short_key(rng, S), rng.bytes(32)
            w.A, w.s2 = S.expand_a(rho), rng.integers(-2, 3, (S.K, 256)); w.t1 = power2round((S.times(w.A, w.s1) + w.s2) % q)[0]; w.pk, w.nonces, w.most = pk_encode(rho, w.t1), {}, 0.0
    def mu(w, ctx, msg): return hashlib.shake_256(hashlib.shake_256(w.pk if w.key else b"").digest(64) + bytes([0, len(ctx)]) + ctx + msg).digest(64)
    def noise(w, j, name, first):
        p, rng = w.p, w.net.rng
        if not w.key: return None, rng.integers(0, q, p["places"])
        if name not in w.nonces: x, sh = w.draw(rng, 256 * w.S.L), rng.integers(0, 2 ** p["n"], (p["T"], 256 * w.S.L)); sh[-1] = (p["k"] * x - sh[:-1].sum(0)) % 2 ** p["n"]; w.nonces[name] = x, sh
        y = np.rint(q * w.nonces[name][1][j] / 2 ** p["n"] + rng.normal(0, w.V[0] ** .5, 256 * w.S.L)).astype(np.int64); gap = width(p)[0]
        return y, (w.S.times(w.A, y.reshape(-1, 256) % q).ravel() + np.rint(rng.normal(0, w.V[1] ** .5, p["places"])).astype(np.int64) + first * (w.S.G2 + (w.plus - w.minus) // (2 * w.S.CELLS) + gap // 2 * (p["T"] % 2 - (p["j2"] < p["j"])))) % q
    def attempts(w, blocks, turn=0, bend=lambda notes, J: None, early=None, coin=None):
        """One batch. Gives the names of attempts that are ready, or nothing."""
        p, rng = w.p, w.net.rng; req = dict(salt=rng.bytes(32), S=tuple(range(p["T"])), turn=turn, blocks=tuple(blocks), nonces=tuple(rng.bytes(8) for _ in blocks)); rid = H("name", req)
        notes = {k: v for x in w.P for k, v in x.request(req=req).items()}; told = early(dict(notes)) if early else None
        if not all([x.enter(rid=rid, **({"notes": told} if told else {})) for x in w.P]): return []
        cells, (gap, top), s = {x.j: x.cells(rid=rid) for x in w.P}, width(p), p["j"] - p["j2"]; notes = told or notes
        if p["robust"]: w.named |= w.lead.first(want={k: wanted(p, w.P[0].batch[rid]["prog"], k[1], k[0]) for k in notes}, notes=notes, cells=cells, top=top)
        if w.named: return []
        J = [((sum(whole(c[i], top) for c in cells.values() if c[i] is not None) + np.zeros(p["places"], int) + p["T"] // 2 + (1 << s >> 1)) >> s) % (top >> s) for i in range(len(blocks))]; bend(notes, J)
        if not all([x.reply(rid=rid, notes=notes, J=J) for x in w.P]) or p["robust"] and not w.link(rid, coin) or not w.run(rid, w.honest): return []
        for x in w.P: x.ready(rid)
        w.notes, w.sent = notes, cells; return [(rid, i) for i in range(len(blocks)) if not w.key or all(c[i] is not None for c in cells.values())]
    def link(w, rid, early):
        """The own tie of each dealer on its numbers of this batch. early is a coin that the coordinator names before the bits."""
        for c, form in enumerate(np.concatenate(w.forms[rid], 1) if rid in w.forms else ()):
            s, rng = Tie(w.net, w.p["n11"], c, form), w.net.rng; lam = s.weights(coin=rng.bytes(32), **({"early": early} if early else {}))
            if not s.quotients(k=w.P[w.dealer(None, c)].lie.get("k", lambda z: [int(x) // 11 for x in z])(lam @ form), coin=rng.bytes(32)): return False
        return True
    def sign(w, att, msg, ctx=b"", flip=0, **told):
        """Top to Release on one attempt. Gives how it ended, and the signature or the released top."""
        x, S, pick = w.att[att], w.S, lambda *k: {a: told[a] for a in k if a in told}
        for s in w.P: s.approved.add((ctx, msg))
        x["off"] = [s.top(att=att, ctx=ctx, msg=msg) for s in w.P]
        if any(v is None for v in x["off"]): return "refused", None
        for v in x["off"]: flip = flip ^ v
        c = [s.take_top(att=att, W=x["W"] ^ flip, **pick("shift", "limit")) for s in w.P]
        if any(v is None for v in c): return "top", None
        c, r = c[0], w.P[w.honest[0]].rec[att]; psi = x["psi"] = (x["x"] - S.CELLS * S.mul(c, w.s2).ravel()) % q
        if not all([s.window(psi=psi, at=np.arange(len(psi)), **pick("margin")) for s in w.P]): return "window", None
        name, nu, tau = w.P[0].batch[att[0]]["req"]["nonces"][att[1]], S.mul(c, w.s1).ravel(), {w.P[j].mask(att=att, **pick("tau")) for j in w.honest}
        if len(tau) > 1: return "mask", None
        theta = -((w.T(name, c, tau.pop()) + P // 2) % P - P // 2) * w.L / P      # what the verdict reads
        w.gap = abs(theta + (2 * w.step_ * (w.nonces[name][0] @ nu) + nu @ nu) / (2 * w.var * w.step_ ** 2)); w.most = max(w.most, w.gap)      # what it misses of the true theta
        if (flip & w.P[w.honest[0]].release(att=att)).any() if np.ndim(flip) else False: return "wire", None
        if w.net.rng.exponential() < w.level - theta: return "test", None
        z = centre(sum(s.batch[att[0]]["y"][att[1]] for s in w.P) + nu).reshape(-1, 256); h = S.high_bits((S.times(w.A, z % q) - S.mul(c, w.t1 << 13)) % q).ravel() != r["w1"]
        if (r["w1"] != x["w1"]).any(): return "false top", None
        return ("format", None) if abs(z).max() >= S.G1 - S.BETA or h.sum() > S.OMEGA else ("signed", S.sig_encode(r["ct"], z, h.reshape(-1, 256)))
    def T(w, name, c, tau):
        """T(c) modulo P. The wire u moves to P through one piece for each set, and tau is the factor of Gamma_0."""
        n, cc = w.p["n"], star(c, c); m = np.array([gen(w.seed[U], "piece", name).integers(0, 2 ** n, 256) for U in w.sets]); near = lambda v: (P >> n) * v + (v + 2 ** (n - 1) >> n)
        u = (near(m).sum(0) + near((star(w.nonces[name][0], w.s1) - m.sum(0)) % 2 ** n)) % P
        return (sum(int(a) * int(b) for a, b in zip(c, u)) + w.g * (tau * int(w.gam[0]) + 2 * int(cc[1:128] @ w.gam[1:128]))) % P
    def audit(w, a, opened): return w.lead.audit(prog=w.P[0].batch[a[0]]["prog"], att=a, notes=w.notes, cells={j: c[a[1]] for j, c in w.sent.items()}, opened=opened)
    def until(w, ends, tries=40, **k):
        for t in range(tries):
            for a in w.attempts([None] * 3):
                end, sig = w.sign(a, b"m%d" % t, **{n: v(a) if callable(v) else v for n, v in k.items()})
                if end in ends: return end, sig, b"m%d" % t
                if end == "refused": return None, None, None
        return None, None, None
    def rest(w, att, seen=()):
        """x + w1 less the parts that the adversary knows: the hidden dither modulo 44, by place."""
        x, p, (rid, i) = w.att[att], w.p, att; A, n = w.P[0].batch[rid]["prog"][i], p["places"]; out = x["x"] + x["w1"] - sum(w.P[j].batch[rid]["u"][i] for j in list(w.C) + list(seen) if j < p["T"])
        if not p["robust"]: U, l0, h0 = w.of_set(A["hold"], n, rid, i); out = out - (not set(w.C) <= set(U)) * crt(l0, h0 * (not A["cols"]))
        return out % 44
def guessed(v, m=11, cls=None):
    """True if the best guess of v modulo m, learned on one half, beats chance on the other half by six deviations."""
    v = v % m; cls = np.zeros(len(v), int) if cls is None else np.unique(cls, return_inverse=True)[1]; h = len(v) // 2; t = np.zeros((cls.max() + 1, m)); np.add.at(t, (cls[:h], v[:h]), 1)
    return (t.argmax(1)[cls[h:]] == v[h:]).mean() > 1 / m + 6 * (1 / m / h) ** .5


class Tie(Party):
    """The own tie modulo 11 of one dealer, at a preparer, with the count of sums from the profile. Bits are inputs of the ideal part, which tests the last claim in the exponent of GF(2^192)."""
    STAR = 2 ** 192 - 1
    def __init__(s, net, sums, dealer, form): super().__init__(net, "preparer"); s.sums, s.dealer, s.form = sums, dealer, form
    @step("coin", "early?")
    def weights(s, coin, early=None):
        g, n = gen("coin", early if early and not s.keeps("coin after bits") else coin, s.dealer), len(s.form)
        s.lam = g.integers(0, 11, (s.sums, n)) if s.keeps("weight for each number") else np.repeat(g.integers(0, 11, (s.sums, 1)), n, 1); return s.lam
    @step("k", "coin")
    def quotients(s, k, coin):
        s.need(count_of_k=len(k) == s.sums, width_of_k=all(0 <= x < 2 ** 23 for x in k)); chi = [int.from_bytes(flow(24, "chi", coin, t * s.keeps("weight for each sum")), "big") for t in range(len(k))]
        return sum(c * (int(z) - 11 * x) for c, z, x in zip(chi, s.lam @ s.form, k)) % s.STAR == 0 or not s.keeps("own tie")
def false_alpha(w, err, count_=1, **lie): w.P[2].lie.update(lie, alpha=lambda rid: {(rid, i, 1): (-w.xi(rid, i)[1] + err) % 11 for i in range(count_)})      # signer 2 deals column 1
def tie(err, tries=1, early=None, change={}, **lie):
    """A batch in the robust form, in a new group for each try. True if it passes with a false alpha."""
    def play(net):
        for _ in range(tries):
            w = World(net, (2,), **ROBUST | change)
            if not w.ok: return False
            false_alpha(w, err, **lie); a = w.attempts([None], coin=early)
            if a and w.blocks[a[0]][2].any(): return True
    return play
one = np.eye(1024, dtype=int)[3]
def kernel(lam):
    M, col = lam.copy() % 11, []
    for c in range(64):
        r = next((r for r in range(len(col), len(M)) if M[r, c]), None)
        if r is None: v = np.zeros(lam.shape[1], int); v[c] = 1; v[col] = -M[:len(col), c] % 11; return v
        M[[len(col), r]] = M[[r, len(col)]]; r = len(col); M[r] = M[r] * pow(int(M[r, c]), -1, 11) % 11; M = (M - np.outer(M[:, c] * (np.arange(len(M)) != r), M[r])) % 11; col.append(c)


class Maker(Party):
    """A holder in key generation on five values. The ideal part holds the drawn values and lets it store on true replies only."""
    @step("y", "flags", "picks?")
    def take(s, y, flags, picks=None):
        s.need(fifth_power=all(pow(v, (P - 1) // 5, P) == 1 for v in y), reply_is_a_bit=bool(np.isin(flags, (0, 1)).all()), enough_candidates=(flags == 0).sum() >= 1024)
        return picks if picks is not None and not s.keeps("picks from the view") else np.flatnonzero(flags == 0)[:1024]
def keygen(net, lie=lambda y, fl: (y, fl), **told):
    rng = net.rng; y = [pow(int(a), 5, P) for a in rng.integers(1, P, 8)]; t = rng.integers(-1, 2, 1312); b = rng.integers(0, 2, 1312) if on(net, "own bit") else np.zeros(1312, int) + rng.integers(2)
    true = b * (t == 1); y2, fl = lie(list(y), true.copy()); at = Maker(net, "holder").take(y=y2, flags=fl, **told)
    return None if at is None or y2 != y or (fl != true).any() else (t + 3 * b - 1)[at]


class Small(Party):
    """A signer of three on linear forms, for the factor on c s2. Points have degree one, and signer 3 is corrupt."""
    def __init__(s, net, j, pts): super().__init__(net, j, j == 3); s.j, s.pts = j, pts
    @step("c")
    def stage(s, c): return s.pts["x"] - 44 * (c @ s.pts["s2"])
    @step("c", "psi", "arcs?")
    def claim(s, c, psi, arcs=None): return s.pts["x"] - (arcs if arcs and not s.keeps("arcs in the wire") else 44) * (c @ s.pts["s2"]) - psi
    @step("c")
    def tag(s, c): return s.pts["zeta"] + (c @ s.pts["sigma"]) @ s.pts["K"]
def factor(kind):
    def play(net):
        n, rng = 4, net.rng; s2, K = net.secret(n), rng.integers(1, 999, n); a = 44 if on(net, "arcs in sigma") or kind == "claim" else 16; key = lambda: rng.bytes(32); r2 = net.stream(key(), n, "s2")
        for t in range(n):
            x, rx, zeta, rz, c = net.stream(key(), n, "x"), net.stream(key(), n, "rx"), net.stream(key(), 1, "z")[0], net.stream(key(), 1, "rz")[0], rng.integers(-1, 2, (n, n))
            S = [Small(net, j, dict(x=x + j * rx, s2=s2 + j * r2, sigma=-a * (s2 + j * r2), zeta=zeta + j * rz, K=K)) for j in (1, 2, 3)]; net.show([v for k, v in S[2].pts.items() if k != "K"])
            at0 = lambda m: net.show(2 * m[0] - m[1]); psi = at0([s.stage(c=c) for s in S[:2]])      # pads let the sum show
            if kind == "claim": net.show([s.claim(c=c, psi=psi, arcs=16) for s in S[:2]])
            else: net.show(x @ K - zeta); at0([s.tag(c=c) for s in S[:2]])
        return net.fixes() == n
    return play


FIVE = dict(T=5, N=5, f=2, b=18, j=6, k=80, E=TWO, holders=(0, 1), places=40000)
CHAIN = FIVE | dict(E2=TWO, columns=(0, 1, 2, 3), lines=(0, 1))
ROBUST = dict(N=4, robust=True, holders=(0, 1))
def hidden(change, C, look, blocks=lambda w: w.attempts([None]), setup=lambda w: None):
    def play(net):
        w = World(net, C, **change)
        if not w.ok: return False
        setup(w); a = blocks(w); return bool(a) and look(w, a)
    return play
first = lambda w, a: guessed(w.rest(a[0]))
def again(turn=0): return lambda w: (lambda a: a + w.attempts([a[0]], turn))(w.attempts([None]))
def seventeen(key, option):
    """A matrix on 17 columns beside eight corrupt signers, and a sum of lines on which they hold all but one entry, or all."""
    text = big(*key); E = matrix(text); k = len(E)
    if option: lam = next(np.array(v) for v in product(range(11), repeat=k) if any(v) and ((np.array(v) @ E) % 11 != 0).sum() <= 8); C = np.flatnonzero(lam @ E % 11)
    else:
        l, c = next((l, c) for l in range(k) for c in range(15) if (E[l] != 0).sum() == 9 and E[l, c] and (E[:, c] == E[:, c + 1]).all() and (E[:, c] == E[:, c + 2]).all()); lam = np.eye(k, dtype=int)[l]; C = [x for x in np.flatnonzero(E[l]) if x != c]
    change = dict(T=17, N=17, f=8, b=18 + option, j=6, j2=5 + option, k=64, table="long", E=text, E2=text, option=option, holders=tuple(range(8)), columns=tuple(range(17)), lines=tuple(range(k)), places=8000 * k)
    def setup(w):
        for j in w.C: w.P[j].lie["flags"] = lambda c, n: (c >= np.sort(c)[-n]) | (n == 0)      # the largest candidates
    def look(w, a):
        v = w.rest(a[0]).reshape(-1, k) @ lam
        if option: return guessed(v)
        h = lambda j: (lambda b: b["cand"]["h"][np.flatnonzero(b["notes"]["h", j])[:8000]])(w.P[j].batch[a[0][0]]); return guessed(v, cls=h(c + 1) + h(c + 2))
    return hidden(change, tuple(int(x) for x in C), look, setup=setup if not option else lambda w: None)
def all_flags(notes, J=None): notes["h", 0] = np.ones_like(notes["h", 0]); return notes
def wrapped(notes, J): J[0][J[0] < 20 << 5] += 44 << 5      # entries stay under 2^11
def past(net):      # up to 20 batches of 800,000 places at b = 21, where such lifts are more frequent than at 17; only lifts at entries past the range count
    for t in range(20):
        w = World(net, (2,), places=800000, b=21); a = w.attempts([None], bend=wrapped)
        if not a: return False
        off = w.lifts(x := w.att[a[0]])
        if off.any(): print(f"lifts out of range: {off.sum()} among {800000 * (t + 1):,} places"); return bool((x["J"][off] >= 44 << 5).all())
def edge(net):      # 240 attempts under a request with no margin; at a false lift w1 and psi' do not give the dither modulo 44
    w, released, off = World(net, (2,), key=True), 0, 0
    for t in range(80):
        for a in w.attempts([None] * 3):
            if w.sign(a, b"m%d" % t, margin=0)[0] in ("signed", "format"): x = w.att[a]; released += 1; off += bool(((x["psi"] + x["w1"] - x["U"]) % 44).any())
    print("releases with a false lift: %d of %d" % (off, released)); return off > 0
def signed(ends, change={}, test=lambda w, sig, msg: True, **told):
    def play(net):
        w = World(net, (2,), key=True, **change)
        if not w.ok: return False
        end, sig, msg = w.until(ends, 12, **{k: (lambda f: lambda a: f(w, a))(v) if callable(v) else v for k, v in told.items()}); return end is not None and test(w, sig, msg)
    return play
def missed(change, test):      # 60 attempts; True if a signature verifies after a test that has missed theta
    def play(net):
        w = World(net, (2,), key=True, **change)
        return w.ok and any(end == "signed" and w.S.stock_verify(w.pk, b"m", sig) and test(w) for _ in range(20) for a in w.attempts([None] * 3) for end, sig in [w.sign(a, b"m")])
    return play
lean_seeds = lambda w, sig, msg: w.S.name == 87 and w.S.stock_verify(w.pk, msg, sig) and {len(k) for k in w.seed.values()} == {26}
def other_word(w, a):      # another code word at one place, by a change in the two upper bits
    x, f = w.att[a], np.zeros(w.p["places"], int)
    for t in range(64):
        for m in (16, 32, 48):
            if x["read"][0][(x["W"][t] ^ m) >> 2] is not None: f[t] = m; return f
def no_word(w, a): x, f = w.att[a], np.zeros(w.p["places"], int); f[0] = next(m << 2 for m in range(16) if x["read"][0][(x["W"][0] >> 2) ^ m] is None); return f
def claim_signed(w, sig, msg):
    from cryptography.hazmat.primitives.asymmetric import mldsa
    mldsa.MLDSA87PublicKey.from_public_bytes(w.pk).verify(sig, msg, b"serac/claim"); return True
def long_challenge(net):
    """True tops on new attempts, until a challenge lies over the bound 1,300. The request names the bound of ML-DSA-65."""
    for t in range(1000):
        w = World(net, (2,))
        for a in w.attempts([None] * 8):
            for s in w.P: s.approved.add((b"", b"m")); s.top(att=a, ctx=b"", msg=b"m")
            c = [s.take_top(att=a, W=w.att[a]["W"], limit=1700) for s in w.P]
            if (star(c[2], c[2])[1:128] ** 2).sum() > 1300: return all(v is not None for v in c)
def ended(net):      # a corrupt opener flips one bit of each word in its part of Top, so that the reply holds words that are no code words
    w = World(net, (2,), key=True, **ROBUST); w.P[2].lie["top"] = np.full(1024, 4); a = w.attempts([None])[0]
    return w.sign(a, b"m")[0] == "top" and 2 not in w.lead.word(att=a)
def spoiled(net):      # one false alpha in each block
    w = World(net, (2,), key=True, **ROBUST); false_alpha(w, one, 3)
    for t in range(12):
        a = w.attempts([None] * 3)
        if not a or w.audit(a[0], {s.j: s.opening(att=a[0]) for s in w.P}): return False
        for end, sig in (w.sign(x, b"m") for x in a[1:]):
            if end == "signed": return not w.S.stock_verify(w.pk, b"m", sig)
def shown(how):      # an audit of attempt 0 beside attempt 1, which then opens
    def look(w, a):
        at, lo, hi = picks(w.net, w.P[2].batch[a[0][0]]["prog"], w.notes, 0)[1]; o = w.P[0].opening(att=a[0], ends=(0, int(hi) if how == "ends" else int(lo))); seen = dict(enumerate(o["run"], o["at"]))
        if how == "element": w.P[1].opening(att=a[0]); true = w.known(0, len(w.notes["h", 0]), 16, "h", a[0][0]); seen = {t: true[t] for i in range(40) for r in [w.P[1].element(att=a[0], picker=0, index=i)] if r for t in range(*r)}
        got = [t for t, c in enumerate(at) if c in seen]
        return len(got) > 2 and all(w.rest(a[1])[t] % 11 == seen[at[t]] % 11 for t in got[:50])
    return lambda net: any(hidden(ROBUST | dict(holders=(0, 2)), (2,), look, two)(net) for _ in range(4))
def audited(lie, places=1024, tries=1):
    def play(net):
        w = World(net, (2,), **ROBUST | dict(holders=(0, 2), places=places)); w.P[2].lie.update(lie)
        for _ in range(tries):
            a = w.attempts([None])
            if not a: return not w.named and lie.get("flags") is short
            o = {s.j: s.opening(att=a[0]) for s in w.P}; b = w.P[2].batch[a[0][0]]; lo, hi = w.P[0].run_of(a[0], 2)
            if w.audit(a[0], o): return False
            if "flags" in lie: return ((b["cand"]["h"] < 11) != b["notes"]["h", 2])[lo:hi].any()
            if "term" in lie: return w.lifts(w.att[a[0]]).mean() > 0.5
            if (b["cells"][0] != b["d"][0] // GAP).any() and (b["d"][0] < q - 1).all(): return True
    return play
GAP = (q - 1) // (44 << 5)
upper = lambda d: (np.arange(len(d)) % 2 == 1) & (d % GAP == GAP - 1) & (d // GAP < 70)      # the next cell plus 44 2^j, with a part of zero, is the same residue


def honest(text, count_, C=(), turns=1, **change):
    def run_(net):
        w, done, good, left, tries, audits = World(net, C, key=True, **change), 0, 0, [], 0, 0
        while done < count_ and tries < 200:
            ready = w.attempts([w.att[a]["block"] for a in left] + [None] * (3 - len(left)), tries % turns); left = []
            if w.p["robust"] and ready: a = ready.pop(); audits += w.audit(a, {s.j: s.opening(att=a) for s in w.P}) == set()
            for a in ready:
                if left or done == count_ or net.rng.random() < 0.3: left.append(a); continue      # its block is carried into the next batch
                tries += 1; end, sig = w.sign(a, b"m%d" % done); assert not w.lifts(w.att[a]).any()
                if end == "signed": good += w.S.stock_verify(w.pk, b"m%d" % done, sig); done += 1
        print("%s: %d of %d verify after %d attempts%s; T misses theta by under 2^-30: %s; refusals: %s, by signers %s" % (
            text, good, done, tries, ", %d audits pass" % audits * w.p["robust"], w.most < 2 ** -30, sorted({r for _, _, r in net.refused}) or "none", sorted({j for j, _, _ in net.refused})), flush=True)
        return good == done == count_ and not w.named and w.most < 2 ** -30 and {r for _, _, r in net.refused} <= {"margin", "y3"} and not {j for j, _, _ in net.refused} & set(C)
    return run_
def five(net): s = keygen(net); print("a key on five values: counts", np.bincount(s + 2).tolist()); return np.bincount(s + 2).min() > 150 and len(np.bincount(s + 2)) == 5
SIZE, ON87 = dict(places=1024), dict(set=87, sizes="large", k=320, j=6, j2=6, holders=(0, 1), places=2048)
HONEST = [honest("44, 3 of 3, plain", 8), honest("44, 5 of 5, plain, two run with no test", 6, (1, 2), 5, **FIVE | SIZE), honest("44, 5 of 5, through a chain", 6, (), 5, **CHAIN | SIZE), honest("44, 5 of 5, the option, in turns", 8, (0, 4), 5, **CHAIN | SIZE | dict(option=True)),
          honest("44, 3 of 4, robust", 6, (1,), 3, **ROBUST), honest("87, 3 of 3", 8, **ON87), five]
pair = lambda m: lambda w, a: guessed(w.rest(a[0]) - w.rest(a[1]), m)
lines = lambda w, a: guessed(w.rest(a[0]).reshape(-1, 2) @ np.array([1, -1]))
lines_ = lambda w, a: (w.att[a[0]]["x"] + w.att[a[0]]["w1"]).reshape(-1, 2) @ np.array([1, -1])
def as_added(w, a):      # the picks of the corrupt signers, as the chain adds them to the difference of the lines
    E, A = matrix(w.p["chain2"]), w.P[0].batch[a[0][0]]["prog"][0]
    return sum((E[0, c] - E[1, c]) * (lambda b: b["cand"]["h"][picks(w.net, b["prog"], w.notes, j)[0][0]])(w.P[j].batch[a[0][0]]) for c, j in enumerate(A["cols"]) if j in w.C)
def off_by_honest(w, a):      # false also when the column of the cheater takes the true v
    if len(a) < 2: return False
    x, A = w.att[a[1]], w.P[0].batch[a[1][0]]["prog"][0]; E, v = matrix(w.p["E2"]), w.blocks[x["block"]][2]
    own = sum((E[:, c][:, None] * v[c]).T.ravel() for c, j in enumerate(A["cols"]) if j in w.C) + np.zeros(w.p["places"], int)
    return w.lifts(x, x["U"] + crt(0 * own, own % 11)).mean() > 0.5
two = lambda w: w.attempts([None, None])
FLAT = json.dumps(dict(k=2, dealers=4, weight=3, f=2, cols=[[[1, 0], 1], [[0, 1], 1], [[1, 1], 2]]))
largest, short, moved = (lambda c, n: c >= np.sort(c)[-n]), (lambda c, n: c < 5), (lambda c, n: np.append(False, c[:-1] < 11))
level = lambda z: (lambda k: [k[0] + sum(int(x) % 11 for x in z) // 11] + k[1:])([int(x) // 11 for x in z])
TABLE = [
    ("terms of the setup", "set and sizes of the set-up: a key of 87 signs on a set-up for 44, with seeds of 26 bytes", [signed(("signed",), ON87 | dict(terms=(44, "lean")), lean_seeds)]),
    ("listed pair", "a listed pair of set and sizes: the same, where profile and set-up name 87 and the sizes for 44", [signed(("signed",), ON87 | dict(sizes="lean"), lean_seeds)]),
    ("listed ring", "a listed table and ring: on a ring of 10 bits the test misses theta by the whole circle, and a signature verifies", [missed(dict(n=10, k=1), lambda w: abs(w.gap - w.L) < 2 ** -30)]),
    ("cells fit", "j up to 11: lifts leave their range", [hidden(FIVE | dict(j=12, j2=12), (), lambda w, a: w.lifts(w.att[a[0]]).mean() > 0.1)]),
    ("one word", "one word for each residue: the dither shows", [hidden(FIVE | dict(closing=c, places=200000), (1, 2), lambda w, a: guessed(w.rest(a[0]), cls=w.att[a[0]]["word"])) for c in ("none", "double")]),
    ("holders", "distinct holders: the same, modulo 2, where a holder that is named twice enters its two bits twice", [hidden(FIVE | dict(holders=(0, 0, 1)), (1, 3), lambda w, a: guessed(w.rest(a[0]), 2))]),
    ("columns", "distinct signers for the columns: the same", [hidden(CHAIN | dict(columns=(1, 1, 2, 0)), (1, 2), lines)]),
    ("own line", "a line for each place: the same", [hidden(CHAIN | dict(lines=(0, 0)), (3, 4), lines)]),
    ("place in a group", "each place in a group: the same", [hidden(CHAIN | dict(lines=(0, -1)), (0, 1), lambda w, a: guessed(w.rest(a[0])[1::2]))]),
    ("matrix from the chain", "the matrix is formed from its chain: the same", [hidden(CHAIN | dict(chain2=FLAT), (0, 1), lambda w, a: guessed(lines_(w, a) - as_added(w, a)))]),
    ("rank of E2", "the rank of the dither's matrix: the same", [hidden(CHAIN | dict(E2=FLAT), (0, 1), lines), hidden(FIVE | dict(E2=ONE, columns=(0, 1), lines=(0,)), (0, 1), lambda w, a: guessed(w.rest(a[0]), 11))]),
    ("rank of E", "the rank of the core's matrix in the option: the same, on a sum over five lines", [seventeen((8, 5, 17, 11), True)]),
    ("counts as 15", "a word counts as 15: the same", [seventeen((8, 4, 17, 9), False)]),
    ("all sets", "bits over all sets without their owner: the same", [hidden(FIVE, (1, 3), lambda w, a: guessed(w.rest(a[0]) - w.known(0, 40000, 4, "l", *a[0], spy=True), 4))]),
    ("own positions", "positions for values of a set: two dithers are equal", [hidden(FIVE, (0, 1), pair(44), two)]),
    ("one pick", "a candidate serves one pick: the same", [hidden(FIVE, (1, 2), pair(11), two)]),
    ("new picks", "new picks on a carried block: the same", [hidden(CHAIN | dict(option=True), (0, 1), pair(11), again())]),
    ("own note", "the own note: the dither shows", [hidden(FIVE, (1, 2), first, lambda w: w.attempts([None], bend=all_flags))]),
    ("range of J", "the range of J: a lift leaves its range, at b = 21 and with entries of 11 bits", [past]),
    ("record of columns", "columns from the item: the top is false by the parts of honest signers", [hidden(CHAIN | dict(option=True), (4,), off_by_honest, again(1))]),
    ("own plan", "the plan from the record: a release under a false top", [signed(("false top",), shift=1)]),
    ("six bits", "all six bits in the first wire: the same", [signed(("false top",), flip=other_word)]),
    ("kept context", "kept contexts: the group signs a claim", [signed(("signed",), ON87, claim_signed, ctx=b"serac/claim")]),
    ("y3", "the bound on challenges: a longer one goes on", [long_challenge]),
    ("tau", "tau in T(c): a signature verifies, and the test has missed theta by a multiple of Gamma_0", [signed(("signed",), test=lambda w, s, m: w.S.stock_verify(w.pk, m, s) and w.gap > 2 ** -17 and abs(w.gap - 10 * w.g * int(w.gam[0]) * w.L / P) < 2 ** -30, tau=49)]),
    ("margin", "the margin of the window: a release on a false lift", [edge]),
    ("arcs in sigma", "44 in sigma: s2 from tags", [factor("tag")]),
    ("arcs in the wire", "44 in the second wire: s2 from the bare points of claims in the robust form", [factor("claim")]),
    ("picks from the view", "picks from the view: s2 is constant", [lambda n: (lambda s: s is not None and len(set(s)) == 1)(keygen(n, picks=np.zeros(1024, int)))]),
    ("own bit", "a bit for each candidate: s2 on three values", [lambda n: any(s is not None and len(set(s)) <= 3 for s in (keygen(n) for _ in range(8)))]),
    ("holders with no set", "f + 1 distinct holders in the robust form: the dither shows", [hidden(ROBUST | dict(holders=h, places=40000), (2,), first) for h in ((2, 2), (2,))]),
    ("own tie", "the own tie: a false alpha passes, and in the second play it spoils a release while audits name nobody", [tie(one), spoiled]),
    ("sums of the tie", "its count of sums: with one sum a false alpha passes within 60 tries", [tie(one, 60, change=dict(n11=1))]),
    ("coin after bits", "weights after the bits: a false alpha passes", [tie(kernel(gen("coin", b"early", 1).integers(0, 11, (40, 1024))), early=b"early")]),
    ("weight for each number", "a weight for each number: the same", [tie(one - np.roll(one, 2))]),
    ("weight for each sum", "a weight for each sum: the same, within 60 tries", [tie(one, 60, k=level)]),
    ("width of k", "the width of a quotient: a false alpha passes", [tie(one, k=lambda z: [int(x) * pow(11, -1, Tie.STAR) % Tie.STAR for x in z])]),
    ("count of k", "the count of quotients: the same, on an empty list", [tie(one, k=lambda z: [])]),
    ("held at a word", "held at a word: an attempt ends, and the cheater is neither named nor late", [ended]),
    ("audit at a word", "the audit at such a word, at the coordinator: the same", [ended]),
    ("ends of a run", "ends of a run: picks of the next attempt show", [shown("ends")]),
    ("one run", "one run in an element: the same", [shown("element")]),
    ("short note", "a short note: the batch ends with no name", [audited(dict(flags=short))]),
    ("two cells", "the string for two cells: a false cell passes its audit, within 12 attempts of 120,000 places", [audited(dict(cells=lambda d, c: c + upper(d) * (1 + (44 << 5)), low=lambda d, c: np.where(upper(d), 0, d % GAP)), 120000, 12)]),
    ("terms meet their points", "cells and parts against d_j: a false cell in range passes its audit", [audited(dict(cells=lambda d, c: (c + (np.arange(len(c)) == 0)) % (44 << 5), low=lambda d, c: d % GAP))]),
    ("flags fit", "flags against candidates: false flags pass", [audited(dict(flags=largest))]),
    ("sum on runs", "the sum on runs: the same, under a run that fits them", [audited(dict(flags=largest, run=lambda r, f: np.where(f, r % 11, 15)))]),
    ("ends at the coordinator", "ends of a run at the coordinator: the same, with flags, term and the true run one place on", [audited(dict(flags=moved, term=1, at=1))]),
    ("dither from the flags", "the dither from the noted flags: a term on other picks passes, and the top is false", [audited(dict(term=1))]),
]
IDLE = [
    ("listed scale", "a listed scale, at k = 70", [missed(dict(k=70), lambda w: w.gap > 2 ** -17)]),
    ("own flags", "the term on own flags alone, where notes come once", [hidden(FIVE, (1, 2), first, lambda w: w.attempts([None], early=all_flags))]),
    ("enough flags", "the stop at a short note", [hidden(FIVE, (1, 2), first, setup=lambda w: w.P[1].lie.update(flags=short))]),
    ("code word", "the close at a word that is no code word", [signed(("signed", "false top"), flip=no_word)]),
    ("fifth power", "the test on fifth powers", [lambda n: keygen(n, lambda y, fl: ([next(g for g in range(2, 99) if pow(g, (P - 1) // 5, P) > 1) * y[0] % P] + y[1:], fl)) is not None]),
    ("reply is a bit", "the test on bits", [lambda n: keygen(n, lambda y, fl: (y, fl * 2)) is not None]),
    ("enough candidates", "the count of candidates", [lambda n: keygen(n, lambda y, fl: (y, fl * 0 + 1)) is not None]),
]
bad = []
def check(name, holds): print(("ok    " if holds else "FAIL  ") + name, flush=True); bad.extend([] if holds else [name])
controls(check, TABLE, IDLE, HONEST)
print("%d plays in %d rows, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len(IDLE)))
sys.exit(1 if bad else 0)
