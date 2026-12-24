"""The parties of block_rows_inputs.py (proofs/block-sessions.md, Table A): committee, task, coin, the program of a block, loading and requests.

Scaled: a ring of degree 4, 48 lines in two directions, blocks of 5 attempts (for 238), batches of 2 or 4, sets of up to 3 and 5 signers (for 40 and 128),
two attempts in a stack, samples of 16 slots whose numbers wrap at 32 at degree 256 (for 1,024 ciphertexts) and at 128 at degree 1,024 (for 4,096),
caps of 27 samples and 3 partners of a copy in rows 1 to 4 and at the digit 5, and 28 and 2 in row 0; 6 attempts for the most that the one byte of a task can name. Rows 2 and 4 have the inputs of proofs/moulin-engine-sizes.md, section 1.
A set has one scale for both parts. A dither spans 17 units and a challenge has coefficients up to 30, so a dither hides a shift far less than at the widths of Table 1.
Real: the primes q and P, the tests of C1 on byte, kind, number and sizes, commitments and tosses 1 and 2, pads of the session, the program from the squares to the test rows, the lift and the loading.
Ideal: the engine (products, one lane of the final check, equal digests in place of tags), noise and mask of the test, the MACs on the loaded key and on w and v, and the cover.
The engine takes a layout of any length. A sample is a share plus a value that the session's secret gives under the name and number of its vector.
Simpler than the protocol: the challenge is a hash of the high part of w, with no pick and no file at the low digit 4, a request has one attempt and no pads, no attempt is void,
and a key generation, a resharing or a batch for three rounds ends at C1, with no new party. C1 has no first part, no test on the rows that a build runs, and one bound on S for the low digits 0 to 3.
"""
from _lines_small import *

P = 15 * 2**17 * Q + 1
F, NA, SMALL, LARGE, SLOTS = Field(P, 7), 5, 3, 5, 16
SETS = {4: (100, 370), 5: (115, 355), 6: (135, 340)}
RT = pow(7, (P - 1) // 8, P)
ntt = lambda a: [sum(x * pow(RT, (2 * k + 1) * i, P) for i, x in enumerate(a)) % P for k in range(4)]
CAPS = {0: (28, 2), 1: (27, 3), 2: (27, 3), 3: (27, 3), 4: (27, 3), 5: (27, 3)}
WRAP = {2: 128, 3: 32, 4: 32, 5: 32}


class Form:
    """A constant plus cells times public factors."""

    def __init__(a, c=0, t=()): a.c, a.t = c % P, dict(t)
    def __add__(a, b):
        b = b if isinstance(b, Form) else Form(b)
        return Form(a.c + b.c, {k: (a.t.get(k, 0) + b.t.get(k, 0)) % P for k in a.t.keys() | b.t.keys()})
    def __mul__(a, x): return Form(a.c * x, {k: v * x % P for k, v in a.t.items()})
    def __sub__(a, b): return a + b * -1
    def __mod__(a, m): return a
    def on(a, cells, one): return (a.c * one + sum(v * cells[k] for k, v in a.t.items())) % P
    __radd__, __rmul__ = __add__, __mul__


def layout(kind, na, triples):
    """Places of all values. The mask of the key comes first and the sources last. Stack s reads the copies of triple s * triples // 3."""
    n, at, L = 48 if kind == 5 else DIM * na, 0, dict(kind=kind, na=na)
    for name, count in (("m", DIM), ("test", 12 * na), ("copy", 16 * triples), ("left", n), ("right", n), ("by", DIM * na), ("own", 2 * n), ("out", DIM * na), ("pt", 75 if kind == 5 else 5 * n)):
        L[name], at = list(range(at, at + count)), at + count
    L["serves"] = [16 * ((a // 2) * triples // 3 if kind == 5 else 0) + 8 * (a % 2) for a in range(na)]
    return L | dict(size=at)


def pairs(L):
    sources = L["pt"] + L["own"] + L["out"]
    copies = [(L["test"][12 * a + k], L["copy"][L["serves"][a] + k]) for a in range(L["na"]) for k in range(DIM)]
    return [(x, x) for x in sources], list(zip(L["left"], L["right"])) + list(zip(L["out"], L["by"])) + copies


class World(Net):
    """The ideal parts. runs[sid] holds what the parties gave to the engine."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.runs = {}

    def cells(n, sid): return total(list(n.runs[sid]["cells"].values()), P)

    def products(n, sid, S, L):
        R, x = n.runs[sid], n.cells(sid)
        if "hidden" not in R:
            split = lambda v, m: (lambda p: dict(zip(S, [(v - sum(p)) % m] + p)))([int(t) for t in n.rng.integers(m, size=len(S) - 1)])
            sq, hid = pairs(L)
            R["squares"], R["x"] = [x[a] * x[a] % P for a, _ in sq], x + [x[a] * x[b] % P for a, b in hid]
            R["hidden"] = [split(v, P) for v in R["x"][len(x):]]
            R["r"] = [int(t) for t in n.rng.integers(P, size=L["na"])]
            R["er"] = [split((13 * F.W // 10 + int(n.rng.integers(F.W)) + r) % P, P) for r in R["r"]]
        return R

    def bit(n, sid, a, v, g): return n.runs[sid]["r"][a] // F.W in F.admitted(v, F.window(*SETS[g]))


def reply(*fields):
    """A step of a session. Each refusal ends the session."""
    def mark(f):
        @functools.wraps(f)
        def run(s, **m):
            try:
                return f(s, **m)
            except Refused:
                s.run = s.run if not s.forms("a refusal ends the session") else None
                raise
        return step(*fields)(run)
    return mark


class Signer(Party):
    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.com, s.key, s.B, s.R, s.run, s.consents, s.ran, s.image = j, None, None, {}, {}, None, [], [], None
        s.held = [(k + 1, s.sum(k, k + 1)) for k in range(64)]      # a store of vectors with their hashes, which Table A does not admit; a number stands for the bytes, and 0 for zeros

    def forms(s, rule): return s.keeps(rule) or s.corrupt and rule not in s.net.drop      # a cheater forms values as the honest party does

    def sum(s, k, x): return H("held", k if s.forms("the hash names the number") else None, x)

    def holds(s, x):
        if not x:
            raise Refused("base")

    def pad(s, x, m, *label):
        for l in s.run["S"]:
            if l != s.j:
                x = add(x, times(1 if l > s.j else -1, draw(m, len(x), s.key["pairs"][l], label), m), m)
        return x

    # From the application.
    @step("byte", "T", "N", "key", "target")
    def join(s, byte, T, N, key, target): s.com, s.key, s.target = dict(byte=byte, T=T, N=N), key, target; return True

    @step("sid", "msg")
    def approve(s, sid, msg): s.consents.append((sid, msg)); return True

    def restart(s): s.B, s.R, s.run, s.consents = ({} if s.forms("a restart drops the block") else wire(s.image)), {}, None, []

    # C1.
    @step("kind", "na", "com", "S", "new?", "byte?", "set?", "triples?", "layout?")
    def task(s, kind, na, com, S, new=None, byte=None, set=None, triples=None, layout=None, make=layout):
        s.holds(com == H(s.com) and rising(S) and s.j in S and s.com["T"] <= len(S) and S[0] >= 1 and S[-1] <= s.com["N"] and kind in (1, 2, 3, 4, 5) and (kind == 3) == (new is not None))
        s.holds(s.com["T"] >= 2 and (kind != 1 or len(S) == s.com["N"]))
        s.need(one_byte_for_the_number=na <= 6)
        row, low = byte if byte and not s.forms("byte from the committee") else s.com["byte"]
        s.need(high_digit=row <= 5, low_digit=low <= 6, low_digits_of_rows_1_to_4=not (1 <= row <= 4 and 1 <= low <= 3),
               digit_4_in_row_0=(row, low) != (0, 4), digit_5_serves_no_block=not (row == 5 and low >= 4),
               block_at_4_to_6=kind != 5 or low >= 4, no_other_batch_at_4_to_6=kind not in (2, 4) or low < 4, no_kind_4=kind != 4 or row == 0 and low in (0, 3),
               number_of_a_block=kind != 5 or na == NA, number_of_a_batch=kind not in (2, 4) or na in (2, 4),
               threshold_at_5=low != 5 or max(s.com["T"], new["T"] if new else 0) <= SMALL, size_of_S=kind == 1 or len(S) <= (SMALL if low == 5 else LARGE))
        s.holds(na > 0 if kind in (2, 4, 5) else na == 0)
        if kind == 3:
            s.holds(H(new) == s.target)
            s.need(one_byte_in_a_resharing=new["byte"] == s.com["byte"])
        s.ran.append((kind, row, low, na, len(S)))
        if kind in (1, 3, 4):
            return True
        g = set if set in SETS and not s.forms("set from digit and size") else {4: 4 if len(S) <= SMALL else 5, 5: 5, 6: 6}.get(low, 5 if len(S) <= SMALL else 6)
        t = triples if triples in (1, 2) and not s.forms("triples from the row") else 2 if (row, kind) == (0, 5) else 1
        L = layout if layout and not s.forms("layout formed") else make(kind, na, t)
        s.run = dict(at=0, task=(kind, na, com, S), S=S, row=row, g=g, L=L, st=s.fresh(64), rank=S.index(s.j), opened=[])
        s.run["nonce"] = H("nonce", s.run["st"], s.run["task"])
        return s.run["nonce"]

    def turn(s, n, common):
        """Each step runs once and in order, and each reply enters the digest."""
        s.holds(s.run and s.run["at"] == n)
        s.run |= dict(at=n + 1, dg=H("view", s.run.get("dg"), common))
        return s.run

    def vec(s, x, n): s.holds(isinstance(x, list) and len(x) == n and all(isinstance(v, int) and 0 <= v < P for v in x))
    def commit(s, sid, l, k, rnd, x): g = flow(64, "commit", sid, l, k, rnd); return g[:32] + xor(g[32:], x)

    def toss(s, k, opens):
        R, t = s.run, 0
        s.holds(isinstance(opens, dict) and sorted(opens) == R["S"] and all(len(x) == 32 for x in opens.values()))
        s.need(own_opening=opens[s.j] == R["rnd"][k])
        for l, rnd in opens.items():
            g = flow(64, "commit", R["sid"], l, k, rnd)
            s.need(C5=g[:32] == R["coms"][l][k][:32])
            t += int.from_bytes(xor(g[32:], R["coms"][l][k][32:]), "little")
        return t % 2**256

    @reply("nonces")
    def upload(s, nonces):
        s.holds(s.run and sorted(nonces) == s.run["S"] and nonces[s.j] == s.run["nonce"])
        R = s.turn(0, nonces)
        sid = R["sid"] = H("sid", R["task"], nonces)
        R["cells"] = draw(P, R["L"]["size"], "cells", R["st"], sid)
        s.net.runs.setdefault(sid, dict(cells={}, lanes={}, y={}, claims={}))["cells"][s.j] = R["cells"]
        number = lambda i: (i // SLOTS % WRAP.get(R["row"], 1 << 16), i % SLOTS)
        R["piece"], R["rnd"] = ({k: flow(32, name, R["st"], sid, k) for k in (1, 2)} for name in ("piece", "rnd"))
        R["own"] = {k: s.commit(sid, s.j, k, R["rnd"][k], R["piece"][k]) for k in (1, 2)}
        store = not s.forms("no matrix is read from a store")
        s.need(held_matrices_are_tested=not store or all(h == s.sum(k, x) for k, (x, h) in enumerate(s.held)))
        bytes_of = lambda k: s.held[k][0] if store else k + 1
        vector = lambda k, slot: bytes_of(k) and draw(P, 1, "vector", R["st"], sid, R["row"], bytes_of(k), slot)[0]
        samples = [(x + vector(*number(i))) % P for i, x in enumerate(R["cells"])]
        return dict(coms=R["own"], samples=samples) | ({} if s.forms("toss 1 waits") else dict(early=R["piece"][1]))

    @reply("coms")
    def joint(s, coms):
        s.holds(s.run and sorted(coms) == s.run["S"] and all(sorted(c) == [1, 2] and all(len(x) == 64 for x in c.values()) for c in coms.values()))
        s.need(own_commitment=coms[s.j] == s.run.get("own"))
        R = s.turn(1, coms)
        R["coms"] = coms
        return R["rnd"][1]

    @reply("opens", "signs?")
    def multiply(s, opens, signs=None):
        R = s.turn(2, opens)
        t = s.toss(1, opens)
        R["pub"] = signs if signs and not s.forms("signs formed") else public(R["sid"], t) if s.forms("signs read the total") else public(R["sid"])
        s.holds(len(R["pub"]) == 150 and set(R["pub"]) <= {1, -1})
        E = s.net.products(R["sid"], R["S"], R["L"])
        R["cells"], R["er"] = R["cells"] + [h[s.j] for h in E["hidden"]], [e[s.j] for e in E["er"]]
        return True

    def send(s, *entries):
        R = s.run
        R["next"] = [(e, f) for e, fs in entries for f in fs]
        return s.pad([f.on(R["cells"], R["rank"] == 0) for _, f in R["next"]], P, "prep", R["at"], R["dg"])

    def take(s, n, sums):
        s.holds(s.run and s.run["at"] == n)
        s.vec(sums, len(s.run["next"]))
        R = s.turn(n, sums)
        R["opened"] += [(e, f, t) for (e, f), t in zip(R["next"], sums)]
        return R, R["L"], lambda i: Form(0, {i: 1})

    @reply("squares")
    def four(s, squares):
        s.holds(s.run and s.run["at"] == 3)
        sq = pairs(s.run["L"])[0]
        s.vec(squares, len(sq))
        R = s.turn(3, squares)
        L, var = R["L"], lambda i: Form(0, {i: 1})
        s.need(C7=all(F.root(x) for x in squares))
        R["squares"], R["inv"] = squares, {a: pow(F.root(x) or 1, -1, P) for (a, _), x in zip(sq, squares)}
        sg, n = [var(a) * R["inv"][a] for a in L["pt"] + L["own"]], len(L["left"])
        if L["kind"] == 5:
            short, long = Shape(True, L["na"]).factors(sg, R["pub"], P)
        else:
            short = [3 * sg[5 * n + l] + sg[5 * l] for l in range(n)]
            long = [7000 * sg[6 * n + l] + sum(w * sg[5 * l + k] for k, w in ((1, 4000), (2, 2000), (3, 1000), (4, 500))) for l in range(n)]
        sm = [f for b in (0, 4) for f in ntt([var(i) for i in L["m"][b:b + 4]])]
        used = sorted({u + k for u in L["serves"] for k in range(DIM)})
        R["used"] = used
        return s.send((11, [sm[u % 8 // 4 * 4 + 3 - u % 4] - var(L["copy"][u]) for u in used]), (12, [f for l in range(n) for f in (short[l] - var(L["left"][l]), long[l] - var(L["right"][l]))]))

    @reply("sums")
    def five(s, sums):
        R, L, var = s.take(4, sums)
        n, c = len(L["left"]), len(R["used"])
        R["tc"], t = dict(zip(R["used"], sums)), sums[c:]
        en = [var(L["size"] + l) + var(L["right"][l]) * t[2 * l] + var(L["left"][l]) * t[2 * l + 1] + t[2 * l] * t[2 * l + 1] for l in range(n)]
        mixed = [sum(a * e for a, e in zip(row, en)) for row in paley(n)[:DIM * L["na"]]] if L["kind"] == 5 else en
        return s.send((18, [x - var(r) for x, r in zip(mixed, L["by"])]))

    @reply("sums")
    def six(s, sums):
        R, L, var = s.take(5, sums)
        x = [(var(a) * t + var(L["size"] + len(L["left"]) + v)) * R["inv"][a] for v, (a, t) in enumerate(zip(L["out"], sums))]
        first = lambda a: DIM * (a if s.forms("a slice for each attempt") else a // 2 * 2)
        R["xf"] = [x[first(a):first(a) + DIM] for a in range(L["na"])]
        return s.send((19, [f - var(L["test"][12 * a + 4 * b + k]) for a in range(L["na"]) for b in (0, 1) for k, f in enumerate(ntt(R["xf"][a][4 * b:4 * b + 4]))]))

    @reply("sums")
    def seven(s, sums):
        R, L, var = s.take(6, sums)
        R["tx"], at, out = sums, L["size"] + len(L["left"]) + len(L["out"]), []
        for a in range(L["na"]):
            one = lambda k, t, c: var(at + DIM * a + k) + var(L["copy"][L["serves"][a] + k]) * t + var(L["test"][12 * a + k]) * c + t * c
            out += [R["g"] * sum(one(k + b, sums[DIM * a + k + b], R["tc"][L["serves"][a] + k + b]) for b in (0, 4)) - var(L["test"][12 * a + 8 + k]) for k in range(4)]
        return s.send((20, out))

    @reply("sums")
    def last(s, sums):
        R, _, _ = s.take(7, sums)
        R["tu"] = sums
        return R["rnd"][2]

    @reply("opens")
    def check(s, opens):
        """The lane goes to the ideal engine: a weight for each cell and each square, and the total."""
        R = s.turn(8, opens)
        w = draw(P, len(R["squares"]) + len(R["opened"]), "lane", R["sid"], s.toss(2, opens))
        ws = w[:len(R["squares"])] if s.forms("entry 1 is weighed") else [0] * len(R["squares"])
        lane, tot = Form(), dot(ws, R["squares"], P)
        for u, (e, f, t) in zip(w[len(ws):], R["opened"]):
            if e > 18 or s.forms("entry %d is weighed" % e):
                lane, tot = lane + f * u, tot + u * t
        s.net.runs[R["sid"]]["lanes"][s.j] = R["dg"], s.corrupt or (lane.on(s.net.runs[R["sid"]]["x"], 1) + dot(ws, s.net.runs[R["sid"]]["squares"], P) - tot) % P == 0
        return True

    @reply()
    def load(s):
        R = s.turn(9, "final")
        lanes = s.net.runs[R["sid"]]["lanes"]
        s.holds(s.corrupt or len(lanes) == len(R["S"]) and all(ok for _, ok in lanes.values()) and len({d for d, _ in lanes.values()}) == 1)
        L, c, wP, wq = R["L"], R["cells"], *(weights(tuple(R["S"]), 0, m)[R["rank"]] for m in (P, Q))
        x = [[f.on(c, R["rank"] == 0) for f in fs] for fs in R["xf"]]
        zero = s.pad([0] * DIM * L["na"], P, "nonce-pad", R["dg"])
        R["y"] = [F.lift(add(x[a], zero[DIM * a:DIM * a + DIM], P), F.dither(R["st"], R["dg"], a), R["g"]) for a in range(L["na"])]
        s.net.runs[R["sid"]]["y"][s.j] = R["y"]
        R["s1"], R["gram"] = s.pad(times(wq, s.key["q"], Q), Q, "share", R["dg"]), times(wP, s.key["gram"], P)
        return s.pad(sub(times(wP, s.key["P"], P), [c[i] for i in L["m"]], P), P, "load", R["dg"])

    @reply("D")
    def ready(s, D):
        s.holds(s.run and s.run["at"] == 10)
        s.vec(D, DIM)
        R = s.turn(10, D)
        x = s.net.runs[R["sid"]]["x"]
        s.holds(add(D, [x[i] for i in R["L"]["m"]], P) == [v % P for v in s.net.s])      # the check on the key rows, ideal
        sd, L, c, one, A = [ntt(D[b:b + 4])[::-1] for b in (0, 4)], R["L"], R["cells"], R["rank"] == 0, {}
        for a in range(L["na"]):
            at = lambda k, t: (c[L["test"][12 * a + k]] + one * t) % P
            A[a] = dict(y=R["y"][a], er=R["er"][a], um=[at(8 + k, R["tu"][4 * a + k]) for k in range(4)], ud=[sum(at(4 * b + k, R["tx"][DIM * a + 4 * b + k]) * sd[b][k] for b in (0, 1)) % P for k in range(4)])
        s.B[R["sid"]] = dict(S=R["S"], g=R["g"], A=A, s1=R["s1"], gram=R["gram"])
        s.image, s.run = wire(s.B), None
        return True

    # A request for one attempt. The MACs on w and v and the cover are ideal. The set gives the scale on the loaded part of u, the factor on the autocorrelation and the window.
    @step("sid", "a", "msg", "set?")
    def one(s, sid, a, msg, set=None):
        B = s.B.get(sid)
        s.holds(B and a in B["A"] and (s.corrupt or (sid, msg) in s.consents))
        s.corrupt or s.consents.remove((sid, msg))
        s.R[sid, a] = dict(B["A"].pop(a), B=B, msg=msg, g=set if set in SETS and not s.forms("the block keeps its set") else B["g"])
        return image(s.key["pk"][0], s.R[sid, a]["y"])

    @step("sid", "a", "w")
    def two(s, sid, a, w):
        R = s.R.pop((sid, a), None)
        s.holds(R and "c" not in R and w == image(s.key["pk"][0], total([y[a] for y in s.net.runs[sid]["y"].values()], Q)))
        c = R["c"] = challenge(digest(s.key["pk"], R["msg"]), high(w))
        u = [sum(x * pow(RT, -(2 * k + 1) * i, P) for k, x in enumerate(add(R["um"], times(R["g"], R["ud"], P), P))) * pow(4, -1, P) % P for i in range(4)]
        R["v"], s.R[sid, a] = F.scalar(c, u, times(R["g"] ** 2, R["B"]["gram"], P), R["er"]), R
        s.net.runs[sid].setdefault("v", {})[a, s.j] = R["v"]
        return R["v"]

    @step("sid", "a", "v")
    def respond(s, sid, a, v):
        R, E = s.R.pop((sid, a), None), s.net.runs[sid]
        s.holds(R and "c" in R and v == sum(E["v"][a, l] for l in R["B"]["S"]) % P)
        z = add(R["y"][:NR], mul(R["c"], R["B"]["s1"], Q), Q)
        return z if s.corrupt or s.net.bit(sid, a, v, R["g"]) else draw(Q, NR, "cover", s.fresh())
