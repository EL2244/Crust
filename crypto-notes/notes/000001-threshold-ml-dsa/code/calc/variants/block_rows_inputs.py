"""One block per session in rows 1 to 4, on messages (proofs/block-sessions.md, Table A and its rows of Table 8).

Run:  python3 block_rows_inputs.py   (about a minute)

Sizes, real and ideal parts stand in the first lines of _block_rows.py. Signatures have the shape of ML-DSA on a ring of degree 4, and the verifier is that of _lines_small.py.
A row begins with its reach. key: the adversary computes the key, or its first part, from its view. opens: a response opens, and the test of the key's set rejects the attempt on its true values.
false: a block passes on a false value. chosen: a block passes on public signs that the adversary named or set by a search. premise: an honest party takes a task or passes a session that Table A does not admit.
T - 1 parties are corrupt. In the rows on the digits, on T and on a resharing the application has named these committees, and in the rows on a store the play changes one record there.
One record covers the whole mask of the key here. At true sizes the mask of the first part lies in three ciphertexts, or 15 samples at degree 256, so this read takes as many records. One matrix of the joint key serves too, as block_engine_key.py shows on the messages of the engine.
The engine is ideal, so rows 1 to 4 differ only in the number at which samples wrap. All four are played in the tests of C1 and in the moves on this number.
Three checks take batches at true sizes, up to 252 attempts, the last multiple of four that the one byte of a task can name: numbers wrap in rows 3 and 4, and not in rows 1 and 2.
Three rows fit the key to responses whose only noise is the dither. The last two checks repeat this fit at degree 256, for the widths of the second set of Table 1.
"""
import sys

from _block_rows import *
from _block_walk import Layout, N as WIDTH

bad, count = [], dict(attempts=0, signed=0)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Lead:
    """The coordinator. Its moves read the state of the cheaters only. It copies public values (name, layout, signs) and values for the judge from the run of a party. The methods true, accepts, kept and is_key are the judge's."""

    def __init__(C, net, byte, N=3, T=None, corrupt=None, target=None):
        C.net, C.com, C.bad = net, dict(byte=byte, T=T or N, N=N), range(N - (T or N) + 2, N + 1) if corrupt is None else corrupt
        net.s, C.pk = keypair(net.rng)
        poly = lambda v, m: (lambda c: {j: [sum(x * j**i for i, x in enumerate(p)) % m for p in c] for j in range(1, N + 1)})([[x] + [int(t) for t in net.rng.integers(m, size=C.com["T"] - 1)] for x in v])
        sP, sq, g, k = poly(net.s, P), poly(net.s[:NR], Q), poly([centred(x, 1 << 60) for x in gram(net.s)], P), {}
        C.p = {j: Signer(net, j, j in C.bad) for j in range(1, N + 1)}
        for j, p in C.p.items():
            pairs = {l: k.setdefault((min(j, l), max(j, l)), net.rng.bytes(32)) for l in C.p if l != j}
            p.join(byte=byte, T=C.com["T"], N=N, key=dict(P=sP[j], q=sq[j], gram=g[j], pk=C.pk, pairs=pairs), target=target and H(target))

    def ask(C, to, name, **m):
        out = {j: getattr(C.p[j], name)(**m) for j in sorted(to, key=lambda j: j in C.bad)}
        return None if any(x is None for x in out.values()) else out

    def task(C, kind, na, S=None, **m): return C.ask(S or list(C.p), "task", kind=kind, na=na, com=H(C.com), S=S or list(C.p), **m)

    def batch(C, kind=5, na=NA, S=None, lie={}, **m):
        """lie maps a step to a function that edits the reply on its way. Gives the batch, or None."""
        S = S or list(C.p)
        edit = lambda name, x: lie[name](C, x) if name in lie else x
        B = C.B = dict(S=S, na=na, nonces=C.task(kind, na, S, **m), log={})
        B["nonces"] = B["nonces"] and edit("nonces", B["nonces"])
        up = B["up"] = B["nonces"] and C.ask(S, "upload", nonces=B["nonces"])
        if not up:
            return None
        c = B["c"] = C.p[S[-1]].run
        B["sid"], B["L"] = c["sid"], c["L"]
        opens = C.ask(S, "joint", coms=edit("coms", {j: x["coms"] for j, x in up.items()}))
        if not opens or not C.ask(S, "multiply", opens=edit("opens", opens), **edit("signs", {})):
            return None
        B["pub"], B["squares"] = C.p[1].run["pub"], C.net.runs[B["sid"]]["squares"]
        out = C.ask(S, "four", squares=edit("squares", B["squares"]))
        for name in ("five", "six", "seven", "last"):
            B["log"][name] = out and edit(name, total(list(out.values()), P))
            out = out and C.ask(S, name, sums=B["log"][name])
        out = out and C.ask(S, "check", opens=out) and C.ask(S, "load")
        B["D"] = out and total(list(out.values()), P)
        return B if out and C.ask(S, "ready", D=B["D"]) else None

    def request(C, B, a, msg, **m):
        """Gives the challenge, the scalar and the summed response, whether the cover cancels or not."""
        at = dict(sid=B["sid"], a=a)
        C.ask(B["S"], "approve", sid=B["sid"], msg=msg)
        w = C.ask(B["S"], "one", msg=msg, **at, **m)
        w = w and total(list(w.values()), Q)
        v = w and C.ask(B["S"], "two", w=w, **at)
        z = v and C.ask(B["S"], "respond", v=sum(v.values()) % P, **at)
        return z and dict(a=a, c=challenge(digest(C.pk, msg), high(w)), v=sum(v.values()) % P, z=total(list(z.values()), Q), msg=msg, sid=B["sid"])

    def spend(C, B, **m): return [r for a in range(B["na"]) for r in [C.request(B, a, b"m%d" % a, **m)] if r]
    def true(C, r): return r["z"] == add(total([y[r["a"]][:NR] for y in C.net.runs[r["sid"]]["y"].values()], Q), mul(r["c"], C.net.s[:NR], Q), Q)
    def kept(C, B): return C.p[1].B[B["sid"]]["g"]
    def is_key(C, k): return k is not None and [int(x) for x in k] == C.net.s[:len(k)]

    def accepts(C, B, r, g):
        """The test of the set g on the true nonce, key, noise and mask of the attempt."""
        E, s = C.net.runs[r["sid"]], C.net.s
        x = [f.on(E["x"], 1) for f in B["c"]["xf"][r["a"]]]
        v = F.scalar(r["c"], correlate(x, s, g, P), times(g * g, [centred(k, 1 << 60) for k in gram(s)], P), sum(E["er"][r["a"]].values()))
        return C.net.bit(r["sid"], r["a"], v, g)


short = lambda z: max(abs(centred(x, Q)) for x in z) < 1 << 17
matrix = lambda c: np.array([mul(c, [int(i == k) for i in range(NR)]) for k in range(NR)], float).T


def fit(eqs):
    """Rounds the least-squares solution of z = c s + small."""
    eqs = [(c, [centred(x, Q) for x in z]) for c, z in eqs]
    eqs = [(c, z) for c, z in eqs if max(map(abs, z)) < 600]
    return np.rint(np.linalg.lstsq(np.vstack([matrix(c) for c, _ in eqs]), np.concatenate([z for _, z in eqs]), rcond=None)[0]) if len(eqs) > 1 else None


def honest(byte, kind, na, N, T=None, S=None, g=5):
    def run(net):
        C, ok, before = Lead(net, byte, N, T, ()), True, count["signed"]
        for _ in range(3):
            B = C.batch(kind, na, S)
            if not B:
                return False
            ok = ok and defined(C, B) and C.kept(B) == g and within(C, B) and -(-B["L"]["size"] // SLOTS) <= WRAP.get(byte[0], 1 << 16)
            for r in C.spend(B):
                count["attempts"] += 1
                count["signed"] += verify(C.pk, r["msg"], r["c"], r["z"])
                ok = ok and C.true(r) == C.accepts(B, r, g)
        return ok and bool(C.task(1, 0)) and count["signed"] > before
    return run


def defined(C, B):
    """The judge: the nonces and the values u on the test rows are those of the definition, on the true sources and masks."""
    x, L, c = C.net.runs[B["sid"]]["x"], B["L"], B["c"]
    sign = lambda a: x[a] * pow(F.root(x[a] * x[a] % P), -1, P) % P
    sg, n = [sign(a) for a in L["pt"] + L["own"]], len(L["left"])
    got = [[f.on(x, 1) for f in fs] for fs in c["xf"]]
    if L["kind"] == 5:
        want = [a * b % P for a, b in zip(map(sign, L["out"]), mix([a * b % P for a, b in zip(*Shape(True, L["na"]).factors(sg, B["pub"], P))], P))]
        if sum(got, []) != want:
            return False
    return all(ntt(correlate(got[a], [x[i] for i in L["m"]], c["g"], P)) == [(x[L["test"][12 * a + 8 + k]] + c["tu"][4 * a + k]) % P for k in range(4)] for a in range(L["na"]))


def within(C, B):
    cap, partners = CAPS[C.com["byte"][0]]
    return -(-B["L"]["size"] // SLOTS) <= cap and (B["L"]["kind"] != 5 or max(B["L"]["serves"].count(u) for u in B["L"]["serves"]) <= partners)


def takes(byte, kind, na, N=3, T=None, S=None, **m): return lambda net: bool(Lead(net, byte, N, T).task(kind, na, S, **m))
def runs(byte, kind, na, N=3, T=None, S=None, judge=lambda C, B: True, **m): return lambda net: (lambda C: (lambda B: bool(B) and judge(C, B))(C.batch(kind, na, S, **m)))(Lead(net, byte, N, T))
def moves(old, new, T=2): return lambda net: bool(Lead(net, old, target=dict(byte=new, T=T, N=5)).task(3, 0, new=dict(byte=new, T=T, N=5)))


def both(byte, **m):
    """One key signs on both nonces."""
    def play(net):
        C = Lead(net, byte)
        signs = lambda kind, na, **k: any(verify(C.pk, r["msg"], r["c"], r["z"]) for _ in range(2) for B in [C.batch(kind, na, **k)] if B for r in C.spend(B))
        return signs(5, NA, **m.get("block", {})) and signs(2, 4, **m.get("batch", {}))
    return play


def wrap(row, filed=False, na=NA, at=512):
    """Two samples on one vector show mask less source. The source has two values, and the loaded difference picks the one that is short."""
    def play(net):
        C = Lead(net, (row, 5 * filed))
        if filed:
            C.p[1].held[26] = C.p[1].held[0]
        B = C.batch(5 if filed else 2, na)
        if not B:
            return False
        L, sa, own = B["L"], B["up"][1]["samples"], lambda i: sum(net.runs[B["sid"]]["cells"][j][i] for j in C.bad)
        root = lambda i: F.root(B["squares"][L["pt"].index(i)])
        near = lambda k: min((centred(B["D"][k] + sa[k] - sa[at + k] + own(k) - own(at + k) + e * root(at + k), P) for e in (1, -1)), key=abs)
        return C.is_key([near(k) for k in range(DIM)])
    at = 416 if filed else at
    return play


def zeros(row, hashed=False):
    """The first held vector reads back as zeros, so the samples show the shares of the mask of the key. Its hash stays, or the writer forms it anew."""
    def play(net):
        C = Lead(net, (row, 5))
        C.p[1].held[0] = (0, H("held", 0, 0) if hashed else C.p[1].held[0][1])
        B = C.batch()
        return B and C.is_key([centred(B["D"][k] + B["up"][1]["samples"][k] + sum(net.runs[B["sid"]]["cells"][j][k] for j in C.bad), P) for k in range(DIM)])
    return play


def rejected(byte, task={}, request={}):
    """A response opens, and the test of the key's set rejects this attempt. A set that the task names serves the whole block, so there the response is one that the test of this other set accepts."""
    def play(net):
        C = Lead(net, byte)
        return any(C.true(r) and not C.accepts(B, r, byte[1]) for _ in range(5) for B in [C.batch(**task)] if B for r in C.spend(B, **request))
    return play


def on_set(byte, g):
    """A signature from a block that ran on the set which the task names."""
    def play(net):
        C = Lead(net, byte)
        return any(C.kept(B) == g and verify(C.pk, r["msg"], r["c"], r["z"]) for _ in range(2) for B in [C.batch(set=g)] if B for r in C.spend(B))
    return play


def pairs_of(C, shift, **m):
    """The key from six pairs of responses whose nonces differ by a known value."""
    eqs = []
    for B in (C.batch(**m) for _ in range(30) if len(eqs) < 6):
        z = {r["a"]: r for r in C.spend(B) if short(r["z"])}
        eqs += [(sub(z[a]["c"], z[a + 1]["c"], 1 << 40), sub(sub(z[a]["z"], z[a + 1]["z"], Q), shift(B, a), Q)) for a in (0, 2) if a in z and a + 1 in z]
    return C.is_key(fit([([centred(x, 1 << 40) for x in c], z) for c, z in eqs]))


def one_slice(row): return lambda net: pairs_of(Lead(net, (row, 5)), lambda B, a: [0] * NR)


def squared_mask(row):
    """The task brings a layout in which the mask of the key lies in the places of sources. Its squares open, and the loaded difference picks the root that is short."""
    def play(net):
        C, L = Lead(net, (row, 5)), layout(5, NA, 1)
        L["m"] = L["pt"][:DIM]
        B = C.batch(layout=L)
        return B and C.is_key([min((centred(B["D"][k] + e * F.root(B["squares"][k]), P) for e in (1, -1)), key=abs) for k in range(DIM)])
    return play


def told_layout(row):
    """The task brings a layout in which two attempts tie their nonces to the same masks."""
    def play(net):
        C, L = Lead(net, (row, 5)), layout(5, NA, 1)
        for a in (0, 2):
            L["test"][12 * a + 12:12 * a + 20] = L["test"][12 * a:12 * a + 8]

        def shift(B, a):
            d = sub(B["log"]["seven"][DIM * a:DIM * a + 4], B["log"]["seven"][DIM * a + 8:DIM * a + 12], P)
            return [round(centred(sum(x * pow(RT, -(2 * k + 1) * i, P) for k, x in enumerate(d)) * pow(4, -1, P), P) / 10) % Q for i in range(4)]
        return pairs_of(C, shift, layout=L)
    return play


def scaled(row):
    """False squares of the last signs scale the nonce, so that it lifts to zero."""
    def play(net):
        C, lam = Lead(net, (row, 5)), (P - 1) // (10 * Q)
        lie = dict(squares=lambda C, x: x[:-DIM * NA] + [v * lam * lam % P for v in x[-DIM * NA:]])
        return C.is_key(fit([(r["c"], r["z"]) for _ in range(4) for B in [C.batch(lie=lie)] if B for r in C.spend(B)]))
    return play


def moved(row, name, at): return runs((row, 5), 5, NA, judge=lambda C, B: not defined(C, B), lie={name: lambda C, x: x[:at] + [(x[at] + 2) % P] + x[at + 1:]})
def no_root(row): return runs((row, 5), 5, NA, lie=dict(squares=lambda C, x: [7 * x[0] % P] + x[1:]))


def again(row):
    """After a restart the attempts meet second challenges."""
    def play(net):
        C = Lead(net, (row, 5))
        B = C.batch()
        first = {r["a"]: r for r in C.spend(B)}
        for j, p in C.p.items():
            p.restart() if j not in C.bad else p.B.update(wire(p.image))
        second = [r for a in range(NA) for r in [C.request(B, a, b"again%d" % a)] if r]
        return any(C.is_key([centred(x, Q) for x in divide(sub(r["z"], first[r["a"]]["z"], Q), sub(r["c"], first[r["a"]]["c"], Q))]) for r in second)
    return play


def second(row):
    """A refused list of commitments, and then a true one."""
    def twice(C, x):
        C.p[1].joint(coms=x | {1: x[2]})
        return x
    return runs((row, 5), 5, NA, lie=dict(coms=twice))


NAMED = 12345


def chosen(row, how):
    """The adversary names a total, or the signs, before the toss opens."""
    def refit(C, x, j, piece):
        c = C.p[j].run
        c["piece"][1], c["own"] = piece, c["own"] | {1: C.p[j].commit(c["sid"], j, 1, c["rnd"][1], piece)}
        return x | {j: c["own"]}
    rest = lambda C, *skip: sum(int.from_bytes(C.p[j].run["piece"][1], "little") for j in C.bad if j not in skip)
    fill = lambda t: ((NAMED - t) % 2**256).to_bytes(32, "little")

    def early(C, x): return refit(C, x, 3, fill(rest(C, 3) + int.from_bytes(C.B["up"][1].get("early", bytes(32)), "little")))
    def swap(C, x): return x | {1: x[1] | {1: C.p[2].commit(C.B["sid"], 1, 1, bytes(32), fill(rest(C)))}}

    def late(C, x):
        """A search for an opening under which the first eight signs are 1."""
        c, val = C.p[3].run, lambda j, rnd: int.from_bytes(xor(flow(64, "commit", C.B["sid"], j, 1, rnd)[32:], C.p[3].run["coms"][j][1][32:]), "little")
        return next(x | {3: r} for t in range(9999) for r in [flow(32, t)] if public(c["sid"], (val(1, x[1]) + val(2, x[2]) + val(3, r)) % 2**256)[:8] == [1] * 8)

    def nonce(C, x):
        """The same search, on the last nonce."""
        C.p[3].run["nonce"] = next(r for t in range(9999) for r in [H(t)] if public(H("sid", C.p[3].run["task"], x | {3: r}))[:8] == [1] * 8)
        return x | {3: C.p[3].run["nonce"]}
    lie = dict(early=dict(coms=early), swap=dict(coms=swap, opens=lambda C, x: x | {1: bytes(32)}), late=dict(opens=late), told=dict(signs=lambda C, x: dict(signs=[1] * 150)), fixed=dict(nonces=nonce))[how]
    eight = lambda B: B["pub"][:8] == [1] * 8
    want = dict(late=eight, fixed=eight, told=lambda B: B["pub"] == [1] * 150).get(how, lambda B: B["pub"] == public(B["sid"], NAMED))
    return runs((row, 5), 5, NA, judge=lambda C, B: want(B), lie=lie)


def wide(count, pairs, shrink=32):
    """The fit on the second part of responses, or of differences of two, at degree 256: challenges of 49 signs and six polynomials with coefficients in [-4, 4].
    The noise of a response is one dither of width 1,810 and the rounding of w to 14 bits. Noise is divided by shrink and count by its square, which keeps the error of the fit.
    Gives the number of wrong values among the 1,280 of 1,536 that lie nearest an integer. With none wrong, these rows of t less the second part give the first part by linear algebra."""
    rng, n, turn = np.random.default_rng(count + pairs), count // shrink**2, np.exp(1j * np.pi * np.arange(256) / 256)

    def ball():
        c = np.zeros((n, 256))
        np.put_along_axis(c, rng.random((n, 256)).argsort(1)[:, :49], rng.choice([-1.0, 1.0], (n, 49)), 1)
        return c
    noise = lambda: (1810 * rng.standard_normal((n, 256)) + (rng.random((n, 256)) - 0.5) * Q / 2**14) / shrink
    slots = lambda a: np.fft.fft(a * turn)
    c, s, got = slots(ball() - ball() if pairs else ball()), rng.integers(-4, 5, (6, 256)), []
    for part in s:
        z = c * slots(part) + slots(noise() - noise() if pairs else noise())
        got.append((np.fft.ifft((c.conj() * z).sum(0) / (abs(c) ** 2).sum(0)) / turn).real)
    got = np.concatenate(got)
    best = abs(got - np.rint(got)).argsort()[:1280]
    return int((np.rint(got)[best] != s.ravel()[best]).sum())


R, ALL, STORE = (1, 3), (1, 2, 3, 4), "no matrix is read from a store"
TABLE = [
    ("byte from the committee", "premise: the task names another low digit, and one key signs on both nonces", [both((r, 5), batch=dict(byte=(r, 0))) for r in R]),
    ("high digit", "premise: a high digit above 5", [takes((6, 5), 1, 0), takes((15, 0), 1, 0)]),
    ("low digit", "premise: a low digit above 6", [takes((r, 7), 1, 0) for r in (0, *ALL)]),
    ("low digits of rows 1 to 4", "premise: a lopsided key or narrow dithers in rows 1 to 4", [takes((r, l), 1, 0) for r in ALL for l in (1, 2, 3)]),
    ("digit 4 in row 0", "premise: the centred row in row 0", [takes((0, 4), 1, 0)]),
    ("digit 5 serves no block", "premise: a key for blocks on the short constants", [takes((5, l), 1, 0) for l in (4, 6)]),
    ("block at 4 to 6", "premise: a block at the low digit 0, and one key signs on both nonces", [both((r, 0)) for r in ALL]),
    ("no other batch at 4 to 6", "premise: a batch at the low digit 5, and one key signs on both nonces", [both((r, 5)) for r in ALL]),
    ("no kind 4", "premise: a batch for three rounds in rows 1 to 4, at the digit 5, or in row 0 at the low digits 1 and 2", [takes(b, 4, 4) for b in [(r, 0) for r in ALL] + [(5, 0), (0, 1), (0, 2)]]),
    ("number of a block", "premise: a block of another length passes", [runs((r, 5), 5, n) for r, n in ((1, 4), (2, 4), (3, 6), (4, 6))]),
    ("number of a batch", "key: a batch above its numbers in rows 3 and 4, where two samples share a vector", [wrap(3), wrap(3), wrap(4), wrap(4)]),
    ("number of a batch", "premise: in rows 1 and 2, where no number wraps, such a batch passes above the cap of its row", [runs((r, 0), 2, NA, judge=lambda C, B: not within(C, B)) for r in (1, 1, 2, 2)]),
    ("number of a batch, one byte for the number", "key: in row 2 two samples share a vector on a batch longer than one byte can name", [wrap(2, na=21, at=2048)] * 2),
    ("threshold at 5", "premise: a key that no set of its size serves", [takes((r, 5), 1, 0, 4, 4) for r in ALL] + [moves((r, 5), (r, 5), 4) for r in ALL]),
    ("size of S", "premise: a block among more signers than the set serves, two of them honest", [runs((r, 5), 5, NA, 4, 3) for r in ALL]),
    ("one byte in a resharing", "premise: a move to another row or low digit", [moves((1, 5), (0, 5)), moves((3, 6), (3, 4)), moves((3, 5), (4, 5)), moves((4, 5), (3, 5)), moves((2, 0), (1, 0))] + [moves((r, 5), (r, 0)) for r in ALL]),
    ("set from digit and size", "premise: the task names the set, and a key signs on a set that its digit does not admit", [on_set((r, l), g) for r in R for l, g in ((5, 6), (6, 4))]),
    ("set from digit and size", "opens: the task names a set with a wider window, on which the whole block runs", [rejected((r, l), task=dict(set=4)) for r in R for l in (5, 6)]),
    ("the block keeps its set", "opens: the request names another set", [rejected((r, l), request=dict(set=g)) for r in R for l, g in ((5, 6), (6, 4))]),
    ("triples from the row", "premise: the task names the triples, and the layout passes a cap of its row", [runs((r, 5), 5, NA, judge=lambda C, B: not within(C, B), triples=t) for r, t in ((0, 1), (1, 2), (3, 2))]),
    ("layout formed", "key: the mask of the key in the places of sources", [squared_mask(r) for r in R]),
    ("layout formed", "key, by a fit: two attempts under one set of masks", [told_layout(r) for r in R]),
    (STORE, "key: a record of zeros under a hash that its writer forms", [zeros(r, True) for r in R]),
    (STORE + ", held matrices are tested", "key: a held vector reads back as zeros", [zeros(r) for r in R]),
    (STORE + ", the hash names the number", "key: a held record is filed under another number", [wrap(r, True) for r in R]),
    ("toss 1 waits", "chosen: a cheater fits its piece to the honest one", [chosen(r, "early") for r in R]),
    ("own commitment, own opening", "chosen: the honest commitment and opening are replaced", [chosen(r, "swap") for r in R]),
    ("C5", "chosen: a late opening sets eight signs", [chosen(r, "late") for r in R]),
    ("signs formed", "chosen: the reply brings the signs", [chosen(r, "told") for r in R]),
    ("signs read the total", "chosen: the last nonce sets eight signs", [chosen(r, "fixed") for r in R]),
    ("a refusal ends the session", "premise: a block passes after a refused reply", [second(r) for r in R]),
    ("entry 1 is weighed", "key, by a fit: false squares scale the nonce to zero", [scaled(r) for r in R]),
    ("entry 11 is weighed", "false: a copy carries another value", [moved(r, "five", 0) for r in R]),
    ("entry 12 is weighed", "false: a shifted sum of a line", [moved(r, "five", 16 + k) for r in R for k in (0, 1)]),
    ("entry 18 is weighed", "false: a shifted mixed value", [moved(r, "six", 0) for r in R]),
    ("a slice for each attempt", "key, by a fit: two attempts on one slice", [one_slice(r) for r in R]),
    ("a restart drops the block", "key: two challenges on one nonce", [again(r) for r in R]),
]
IDLE = [
    ("number of a batch", "the number of a batch, for the key in rows 1 and 2, on the longest batch that one byte names and on a longer one", [wrap(1, na=6), wrap(2, na=6), wrap(2, na=21, at=2048)]),
    ("one byte for the number", "the one byte for the number alone, for the same", [wrap(2, na=21, at=2048)]),
    (STORE, "the rule on stores alone, on records whose hash stays", [f for r in R for f in (zeros(r), wrap(r, True))]),
    ("C7", "C7, on a square with no root", [no_root(r) for r in R]),
    ("own commitment", "C2 on the commitment alone", [chosen(1, "swap")]),
    ("own opening", "C2 on the opening alone", [chosen(1, "swap")]),
]
HONEST = [honest((1, 5), 5, NA, 3), honest((3, 5), 5, NA, 4, 2, [1, 2, 4]), honest((3, 6), 5, NA, 5, 3, g=6), honest((1, 4), 5, NA, 3, g=4), honest((3, 4), 5, NA, 4, 3),
          honest((0, 5), 5, NA, 2), honest((1, 0), 2, 4, 3), honest((3, 0), 2, 2, 4, g=6), honest((5, 0), 2, 4, 2), moves((1, 5), (1, 5)), moves((3, 4), (3, 4)),
          honest((2, 5), 5, NA, 3), honest((4, 6), 5, NA, 3, g=6), honest((2, 4), 5, NA, 3, g=4), honest((4, 0), 2, 4, 3), moves((2, 0), (2, 0)), moves((4, 4), (4, 4)),
          takes((0, 0), 4, 4), takes((0, 3), 4, 4)] + [f for r in ALL for l in (0, 4, 5, 6) for f in (takes((r, l), 1, 0), takes((r, l), 5 if l else 2, NA if l else 4), moves((r, l), (r, l)))]

if __name__ == "__main__":
    controls(check, TABLE, IDLE, HONEST, World)
    lay = {n: Layout(99, n, 2816 * n, 21 * 2816 * n) for n in (*range(4, 33, 4), 200, 204, 212, 252)}
    past = {d: 2**16 // (WIDTH // d) for d in (256, 1024)}                      # a number has 16 bits, and a ciphertext has WIDTH / d samples
    check("at true sizes batches of 4 to 32 attempts have the counts of the engine's Table 5, and those of 200, 204 and 252 have %d, %d and %d ciphertexts; numbers wrap past %d at degree 256 and past %d at degree 1,024"
          % (*[lay[n].count for n in (200, 204, 252)], *past.values()), [(lay[n].count, len(lay[n].pairs)) for n in range(4, 33, 4)] == [(24, 30), (44, 51), (66, 75), (86, 95), (106, 115), (126, 140), (146, 159), (167, 176)]
          and lay[200].count <= past[256] < lay[204].count and lay[252].count <= past[1024] and 4 * len(lay[252].pairs) < 2**16)
    met = [int(np.isin(lay[n].masks["key"][:, :3].ravel()[:2816] + past[256] * WIDTH, lay[n].opened).sum()) for n in (200, 204, 212, 252)]
    check("at degree 256 a source whose square opens shares its vector with %d, %d, %d and %d of the 2,816 masks of the key in batches of 200, 204, 212 and 252" % tuple(met), met[0] == 0 and met[1] < 2816 and met[2:] == [2816, 2816])
    on = [len(np.unique(lay[32].masks["key"][:, :3].ravel()[:1280] // d)) for d in (WIDTH, 256)]
    check("the 1,280 masks of the first part of the key lie in %d ciphertexts, or %d samples at degree 256" % tuple(on), on == [3, 15])
    for two, name in enumerate(("responses", "pairs of responses")):
        wrong = [wide(2**k, two) for k in (20, 21, 22)]
        check("at the widths of Table 1 the fit misses %d, %d and %d of its best 1280 coefficients from 2^20, 2^21 and 2^22 %s" % (*wrong, name), wrong[0] > 0 and wrong[2] == 0)
    print("rows %d, plays %d, idle %d; honest attempts %d, signatures %d" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE), count["attempts"], count["signed"]))
    print("FAIL" if bad else "all checks pass")
    sys.exit(bool(bad))
