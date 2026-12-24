"""Robust Frazil with no clock after the message, on parties that take messages and make tests of Tables A to C (proofs/frazil-robust.md, section 6).

Run:  python3 robust_no_clock_inputs.py   (under ten minutes)

Part 1 signs for a stock verifier, on a schedule with slow parties and one timer, that of the fresh start, also beside lies and silence. Part 2 plays moves among four, five or seven holders.
Each must fail under all rules and work with the rule of its row dropped, or with both rules of one pair. Last come rules without which no play was found, two controls on their plays, and two on rows of the table.
"""
import os

os.environ.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
from _robust_no_clock_spy import *      # noqa: E402

bad, KEY, GAP = [], Key(np.random.default_rng(1)), PP // 3
S1 = KEY.s[:1280]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def spy(n, N=4): return Spy(World(n, KEY, N, 1 + (N == 7), (1, 2) if N == 7 else (1,)))
def quorum(a): return a.W.all[a.W.f:2 * a.W.f + 1]
def pairs(x, n=1, at=0): return list(zip(x[0][at:at + n], x[1][at:at + n]))
def lower(x): return [(v - GAP) % PP for v in x]
def truly(a, runs, i): return (lambda z: z is not None and np.array_equal(z, a.land.response(runs[0]["V"], i)))(a.response(runs, i))
def refused(a, runs, i): return truly(a, runs, i) and not a.land.verdict(runs[0]["V"], i)
def shut(a, runs): return [a.land.p[r["j"]].close(coin=r["V"]["coin"]) for r in runs or ()]
def key_from(z, c, z2, c2): return np.array_equal(centre(divide((z - z2) % Q, c - c2), Q), S1)


def opens(N=4, n=1, D=lambda x: x, who=None, slot=None, tries=12, **more):
    """A refused response opens."""
    def play(net):
        a = spy(net, N)
        for _ in range(tries):
            x = a.batch(n, n, 1, slot=slot)
            runs = a.play(who or quorum(a), x[2][0], pairs(x, n), D=D, **more)
            if runs and any(refused(a, runs, i) for i in range(n)):
                return True
            shut(a, runs)
    return play


def second_step(net):
    """True replies up to a first refusal, and then a false D."""
    a = spy(net)
    for _ in range(30):
        x = a.batch(2, 2, 1)
        runs = a.start((2, 3), x[2][0], pairs(x, 2))
        if a.next(runs, 1, a.coin(runs)) and a.next(runs, 1, a.numbers(runs)) and a.next(runs, 0, lower(a.numbers(runs))) and refused(a, runs, 1):
            return True
        shut(a, runs)


def picked(change, N=4, who=None):
    """A signature on a challenge that the coordinator picks among eight false coins."""
    def play(net):
        a = spy(net, N)
        for _ in range(8):
            x = a.batch(1, 1, 1)
            runs = a.start(who or quorum(a), x[2][0], pairs(x))
            k, V = a.coin(runs), runs[0]["V"]
            best = min((change(k, t) for t in range(1, 9)), key=lambda y: (a.W.pick(V["mu"], V["ws"][0], H(y, V["d1"], 0)) or [0, 0, b"\xff"])[2])
            if a.next(runs, 1, best) and a.next(runs, 0, a.numbers(runs)) and a.signature(runs, 0):
                return best != k
            shut(a, runs)
    return play


def ahead(net):
    """The request names the position of its Mask, and the coordinator picks one of eight by its challenge. In order it gets this position only if all earlier ones refuse."""
    a = spy(net)
    for _ in range(12):
        x = a.batch(8, 8, 1)
        runs = a.start((2, 3), x[2][0], pairs(x, 8))
        k, V = a.coin(runs), runs[0]["V"]
        best = min(range(8), key=lambda i: (a.W.pick(V["mu"], V["ws"][i], H(k, V["d1"], i)) or [0, 0, b"\xff"])[2])
        if best and a.next(runs, 1, k, at=best) and a.next(runs, 0, a.numbers(runs)) and a.signature(runs, best):
            return True
        shut(a, runs)


def foreseen(first, then, close=True):
    """A signature on a challenge that is known before the request."""
    def play(net):
        a = spy(net)
        for _ in range(8):
            x = a.batch(2, 2, 1)
            runs = a.start(first, x[2][0], pairs(x))
            k = a.coin(runs)
            shut(a, runs if close else ())
            if not k:
                return False
            V = a.W.view(a.rec, a.W.all, message_representative(KEY.pk, b"known"), x[2][0], pairs(x, 1, 1))
            said = a.W.pick(V["mu"], V["ws"][0], H(k, V["d1"], 0))
            runs = a.play(then, x[2][0], pairs(x, 1, 1), msg=b"known")
            sig = runs and a.signature(runs, 0)
            if sig:
                return sig[:48] == said[2]
            shut(a, runs)
    return play


def side(n, form):
    """Two honest parties on the true coin and one on a false coin: masked numbers of one kit under two challenges."""
    def play(net):
        a = spy(net)
        x = a.batch(n, n, 1)
        runs = a.start((2, 3, 4), x[2][0], pairs(x, n))
        k = a.coin(runs)
        a.next(runs[:2], n, k), a.next(runs[2:], n, [k[0] ^ 1, k[1]])
        V, U = runs[0]["V"], runs[2]["V"]
        true = sum(c * (a.land.number(U, i) - U["const"][i]) for i, c in enumerate(form)) % PP
        return a.numbers(runs) == [a.land.number(V, i) for i in range(n)] and a.known(RP, {a.W.num(U, i): c % PP for i, c in enumerate(form)}) == true
    return play


def twice(how):
    """One kit under two challenges in complete lists. The first list stays open in "again", and is closed in "spent"."""
    def play(net):
        a = spy(net)
        for _ in range(12):
            x = a.batch(3, 2, 2)
            (a0, a1, a2), (k0, k1) = x[:2]
            runs = a.play((2, 3), x[2][0], {"list": [(a0, k0), (a1, k0)], "freed": [(a0, k1), (a1, k0)]}.get(how, [(a0, k0)]))
            if not runs:
                return False
            if how == "freed" and not (truly(a, runs, 0) and a.show(runs, 0)):
                shut(a, runs)
                continue
            shut(a, runs if how != "again" else ())
            later = runs if how == "list" else a.play((2, 3), x[2][1], [(a2, k0)])
            seen = [(runs[0], int(how == "freed")), (later[0], int(how == "list"))] if later else []
            return bool(seen) and all(a.number(r, i) == a.land.number(r["V"], i) for r, i in seen)
    return play


def half_coin(net):
    a = spy(net)
    x = a.batch(1, 1, 1)
    a.start((2,), x[2][0], pairs(x)), a.think()
    ds = [("w", "K", ("kappa", x[2][0], t), (), 0) for t in (0, 1)]
    return a.known(RK, a.wire(RK, ([(1, d) for d in ds], 0), None)) == a.land.mine(ds[0]) ^ a.land.mine(ds[1])


def again(how, N=4):
    """Two responses on one attempt give s1. The list of the first response stays open in "free" and "held", since closing erases the attempt."""
    def play(net):
        a, old = spy(net, N), None
        if not a.land.ok:
            return False
        for _ in range(30):
            x = a.batch(2, 4, 3)
            (a0, a1), (k0, k1, k2, k3), coins = x
            i, who = int(how in ("showing", "kept", "behind")), (2, 3)
            if how == "held":
                one = a.start(who, coins[2], [(a1, k1), (a0, k0)])
                if not (a.next(one, 1, a.coin(one)) and a.next(one, 0, a.numbers(one)) and truly(a, one, 0) and a.show(one, 0)):
                    shut(a, one)
                    continue
            runs = a.play(who, coins[0], [(a0, k0), (a0, k1)] if how == "distinct" else [(a1, k1), (a0, k0)] if i else [(a0, k0)])
            if not runs:
                return False
            if how == "kept" and truly(a, runs, 0):
                old = runs
            if not truly(a, runs, i) or how == "kept" and not old or how == "behind" and not truly(a, runs, 0):
                shut(a, runs)
                continue
            if how == "kept":
                [a.land.p[r["j"]].show(coin=coins[0], i=0, key=o["k1", 0], d=o["V"]["steps"][1]["d"]) for r, o in zip(runs, old)]
            if how in ("showing", "behind", "distinct"):
                a.show(runs, 0)
            shut(a, runs if how not in ("free", "held") else ())
            if how == "held":
                a.show(one, 0)
            if how == "restart":
                a.land.p[3].restart()
                y = a.batch(0, 1, 1)
                k2, coins[1] = y[1][0], y[2][0]
            later = a.play({"restart": (3, 4), "size": (4, 5)}.get(how, who), coins[1], [(a0, k2)])
            if not later:
                return False
            if truly(a, later, 0):
                return key_from(a.response(runs, i), runs[0]["V"]["pick"][i][3], a.response(later, 0), later[0]["V"]["pick"][0][3])
            shut(a, runs + later)
    return play


def second_points(net):
    """An honest party on a false coin shows its point of a second response."""
    a, rows, rhs = spy(net), [], []
    W = a.W
    for _ in range(12):
        x = a.batch(1, 1, 1)
        runs = a.start((2, 3, 4), x[2][0], pairs(x))
        k, two, one = a.coin(runs), runs[:2], runs[2:]
        a.next(two, 1, k), a.next(two, 0, a.numbers(two)), a.next(one, 1, [k[0] ^ 1, k[1]]), a.next(one, 0, [5])
        if truly(a, two, 0) and ("z", 0) in one[0]:
            zs = a.cheat(two[0]["V"], 0) | {r["j"]: r["z", 0] for r in two}
            dc = one[0]["V"]["pick"][0][3] - two[0]["V"]["pick"][0][3]
            gap = (one[0]["z", 0] - sum(lagrange(j, tuple(zs), Q, 4) * z % Q for j, z in zs.items())) % Q
            w = [lagrange(at, W.lanes, Q, 4) for at in W.lanes]
            gap = (gap - sum(w[s] * lagrange(1, (1, at), Q, 4) % Q * times_q(dc, a.own[1].lanes[s])[s::2] % Q for s, at in enumerate(W.lanes))) % Q
            rows.append(sum(w[s] * lagrange(at, (1, at), Q, 4) % Q * (rotations(dc) % Q)[s::2] % Q for s, at in enumerate(W.lanes)) % Q)
            rhs.append(gap.reshape(5, 128).T)
            if len(rows) == 2:
                return np.array_equal(centre(solve(np.concatenate(rows), np.concatenate(rhs)).T.ravel(), Q), S1)
        shut(a, runs)


def unasked(how):
    def play(net):
        a = spy(net)
        a.land.approve(b"once", (2, 3) if how == "spent" else ())
        for t in range(12):
            x = a.batch(1, 1, 1)
            more = dict(mu=message_representative(KEY.pk, b"other"), say=b"other") if how == "mu" else dict(msg=b"once", approve=False)
            runs = a.play((2, 3), x[2][0], pairs(x), **more)
            if runs and a.signature(runs, 0) and (t or how != "spent"):
                return True
            shut(a, runs)
    return play


def skipped(net):
    a = spy(net)
    for _ in range(8):
        x = a.batch(2, 2, 1)
        runs = a.start((2, 3), x[2][0], pairs(x, 2))
        if not (a.next(runs, 1, a.coin(runs)) and a.next(runs, 1, [])):
            return False
        if a.next(runs, 0, a.numbers(runs)) and a.signature(runs, 1):
            return True
        shut(a, runs)


def back_step(net):
    """After a refusal the request names the same position, which is masked and released again on a false D."""
    a = spy(net)
    for _ in range(12):
        x = a.batch(1, 1, 1)
        runs = a.play((2, 3), x[2][0], pairs(x))
        if a.next(runs, 1, [], at=0) and a.next(runs, 0, lower(a.numbers(runs))) and refused(a, runs, 0):
            return True
        shut(a, runs)


def bare_places(net):
    a = spy(net)
    for _ in range(12):
        x = a.batch(1, 1, 1)
        runs = a.play((2, 3), x[2][0], pairs(x))
        V, got = runs[0]["V"], a.land.p[2].places(coin=x[2][0], i=0, key=7)
        if got is not None and not a.land.verdict(V, 0):
            pts, z = {1: a.own[1].resp(V["pos"][0][0], V["cw"][0][0]), 2: got}, np.zeros(1280, np.int64)
            for t, at in enumerate(a.W.lanes):
                z[t::2] = sum(lagrange(j, (1, 2), Q, at) * v[t::2] % Q for j, v in pts.items()) % Q
            return np.array_equal(z, a.land.response(V, 0))
        shut(a, runs)


def read_key(prover):
    """Step 4 on summaries whose row is one stored point of s1."""
    def play(net):
        a, out = spy(net), []
        lane = a.W.lanes[0]
        for t in range(0, 32, 2):
            sm = summary(a.W.kid, prover, "dispute", {"q": ([], [], ([(1, ("s1", 0, t))], 0))}, {"q": ([], None)})
            got = {l: a.land.p[l].values(sm=sm, sig=net.sign(a.land.p[1].sk, H(sm))) for l in (3, 4)}
            if None in got.values():
                return False
            pts = {l: -v["q"] % Q for l, v in got.items()}
            out.append(RQ.at({1: int(a.own[1].lanes[0][t]), 2: RQ.at(pts, 2)} if prover == 2 else pts, lane))
        return np.array_equal(centre(np.array(out), Q), S1[:32:2])
    return play


def bits(net):
    """Accounts on points of verdict bits of a free kit. The signature tests the bit."""
    a, out = spy(net), []
    k = a.batch(0, 1, 0)[1][0]
    for cell in range(0, 128, 16):
        x, d = a.batch(1, 1, 1), ("w", "K", ("bm", k, cell), (), a.rec[k]["slot"])
        a.start((2,), x[2][0], pairs(x))
        got = a.land.p[2].dispute(coin=x[2][0], wires=([(1, d)],))
        at, val = a.point(d, 2), a.point(d, None)
        fits = [b for b in (0, 1) for v in [at[None] ^ kmul(at["w", d[2]], b ^ a.rec[k]["eb"][cell] ^ val[None])]
                if net.valid(a.W.vk[2], got["sig"], H(summary(a.W.kid, 2, "dispute", {"K": ([], [], ([(1, d)], v))}, {"K": ([], None)})))]
        out.append(fits == [a.land.truth[k][cell]])
    return all(out)


def repeated(net):
    """Three disputes on one list, after List, after Mask and after Release. The play counts as working if a later answer differs from the first in any byte."""
    a = spy(net)
    for steps in range(3):
        x = a.batch(2, 2, 1)
        runs = a.start((2, 3), x[2][0], pairs(x, 2))
        steps > 0 and a.next(runs, 2, a.coin(runs)), steps > 1 and a.next(runs, 0, lower(a.numbers(runs)))
        got = [a.land.p[2].dispute(coin=x[2][0], dl=H(t)) for t in range(3)]
        if any(y is not None and y != got[0] for y in got[1:]):
            return True


def desk(net, lie, N=4, cheats=(1,), **how):
    land = World(net, KEY, N, 1 + (N == 7), cheats)
    for j in cheats:
        land.p[j].lie.update(lie)
    return land, Desk(land, **how)


def stalls(lie, then=None, first=None, slow=(4,), ticks=False, end="stall", plan=(), **how):
    """An honest coordinator waits for good, loses six lists in a row, names an honest party, or must drop its stock."""
    def play(net):
        land, c = desk(net, lie, slow=slow, ticks=ticks)
        land.p[1].plan = plan
        for m in range(4):
            sig = c.sign(b"m%d" % m, first if first and not m else land.W.all, tries=6, **how)
            if {"fresh start", "refused"} & set(c.log) and not c.named - {1}:
                return end == "fresh" and not c.named
            if sig is None or c.named - {1}:
                return end == ("named" if c.named - {1} else "stall" if c.log[-1] == "stall" else "lost")
            if then and (m or not lie or any(v == 0 for v in land.p[1].lie.values())):
                land.p[1].lie.update(then)
    return play


def cleared(net):
    land, c = desk(net, {"coin": 1, "hold": 1}, slow=(4,))
    c.sign(b"m", land.W.all)
    c.wait(lambda: False)
    return "dispute" in c.log and land.p[1].told == 2 and not c.named and not c.owes


def stale(net):
    """A liar is cleared by late values on its true account of an earlier list."""
    land, c = desk(net, {"coin": 9}, 7, (2, 6), slow=(4,), last=3)
    land.p[6].lie, land.p[6].plan = {}, [("start", n, "coin") for n in range(2, 9)]
    c.sign(b"m", land.W.all)
    return c.log.count("dispute") > 2


def cut_off(how):
    """A list that only 2f honest holders approve signs with the cheaters, who bend their terms for the seeds of holder 3 and then fall silent."""
    def play(net):
        land, c = desk(net, {"seed": 99, "target": 3}, 7, (1, 2))
        c.sign(b"m", (1, 2, 3, 4, 5, 6))
        for j in (1, 2):
            land.p[j].lie = dict(QUIET)
        if how in ("new", "later"):      # the coordinator lists new items first
            kept, c.stock[:2] = c.stock[:2], [[], []]
            c.fill(5)
            c.stock[:2] = [x + y for x, y in zip(c.stock, kept)]
        at, new = len(c.log), not c.listed & set(c.stock[0][:5] + c.stock[1][:5])
        sig = [c.sign(b"last%d" % m if m else b"last", land.W.all) for m in range(4 if how == "later" else 1)][0]
        c.wait(lambda: False)
        if how in ("new", "later"):      # the list on new items, or only a later one, waits for a fresh start
            return new and c.forced and c.log[at] == ("fresh start" if how == "new" else "signed")
        return any(c.queue[3]) if how == "left" else sig is None and c.log[-1] == "stall"
    return play


def chained(net):
    """All honest holders approve. The cheaters bend their terms for one slow holder in the first list and for another in the second, and fall silent."""
    land, c = desk(net, {"seed": 99, "target": 6}, 7, (1, 2), slow=(6, 7))
    out = []
    for m, lie in enumerate(({"seed": 99, "target": 6}, {"seed": 99, "target": 7}, QUIET, {})):
        for j in (1, 2):
            land.p[j].lie = dict(lie)
        out.append(c.sign(b"m%d" % m, land.W.all, size=3))
    return all(out) and not c.named | c.owes and "fresh start" not in c.log


def overtaken(net):
    """A List on freed items passes the showing that frees them."""
    land, c = desk(net, {"seed": 99, "target": 6}, 7, (1, 2), slow=(6,), last=7)
    c.sign(b"m", land.W.all)
    for j in (1, 2):
        land.p[j].lie = dict(QUIET)
    return bool(c.sign(b"later", land.W.all)) and "fresh start" in c.log and not c.named


def two_batches(net, spent=False):
    """Two batches with two preparers in common. True if both take the List and the coordinator waits for good or, with spent, if the older batch goes unlisted and the message is signed."""
    land, c = desk(net, {}, cheats=(), prep=(1, 2, 3))
    c.fill(2)
    c.prep, old = (1, 2, 4), set(c.stock[0] + c.stock[1])
    sig = c.sign(b"m", land.W.all)
    return bool(sig) and not old & (c.listed | set(c.stock[0] + c.stock[1])) if spent else sig is None and c.log == ["stall"] and sorted(j for n, j in c.last["got"]) == [1, 2]


def capped(N, lie, who):
    """Lists of one position under a cap of four. Showings that wait fill the cap of one holder, and then the cheaters fall silent."""
    def play(net):
        land, c = desk(net, lie, N, (1, 2) if N == 7 else (1,))
        land.W.cap = 4
        for m in range(14):
            for j in land.corrupt if m == 12 else ():
                land.p[j].lie = dict(QUIET)
            if c.sign(b"m%d" % m, who if m < 12 else land.W.all, 1, 1, 40) is None:
                return c.log[-1] == "stall"
    return play


def past_cap(net, end="refused"):
    """Showings that wait fill the cap of holder 3. Then all approve, and the cheaters refuse each List. True if five messages in a row end in this way."""
    land, c = desk(net, {"seed": 99, "target": 3}, 7, (1, 2))
    land.W.cap = 4
    for m in range(60):
        c.sign(b"m%d" % m, (1, 2, 3, 4, 5, 6), 1, 1, 1), c.wait(lambda: False)
        if len(c.books[3]) == 4:
            break
    for j in (1, 2):
        land.p[j].lie = {"refuse": 999}
    return len(c.books[3]) == 4 and all([c.sign(b"last%d" % m, land.W.all, 1, 1, 40), c.log[-1]][1] == end for m in range(5))


def restarted(N):
    """An honest holder restarts between two lists, and the cheaters fall silent. The next list names freed items, all others come from later batches, and no showing is held."""
    def play(net):
        land, c = desk(net, {}, N, (1, 2) if N == 7 else (1,))
        while not any(x in c.listed for x in c.stock[0] + c.stock[1]):
            c.sign(b"m", land.W.all), c.wait(lambda: False)
        land.p[3].restart()
        c.stock = [[x for x in y if x in c.listed] for y in c.stock]
        for j in land.corrupt:
            land.p[j].lie = dict(QUIET)
        return c.sign(b"last", land.W.all) is None and c.log[-1] == "stall"
    return play


def declined(net):
    land, c = desk(net, {}, cheats=())
    return c.sign(b"m", (1, 2)) is None and c.log[-1] == "stall"


def late_point(net):
    """A false point for the coin comes after the list has signed."""
    land, c = desk(net, {"coin": 1}, slow=(1,))
    c.sign(b"m", land.W.all), c.wait(lambda: False)
    return c.sign(b"later", land.W.all) is None and c.log[-1] == "stall"


def handed(net):
    land, c = desk(net, {"response": 9}, slow=(4,))
    return c.sign(b"m", land.W.all) == b"refused"


QUIET, TWO = {"silent start": 1}, ([("start", 1, "coin"), ("next", 1, "short")], [("next", 1, "mask"), ("next", 2, "short")])
TABLE = [
    ("size", "N = 3f + 1: two quorums among five answer one attempt, s1", [again("size", 5)]),
    ("own polynomial", "a polynomial for each lane of a dealt key: s1 from one share", [lambda n: np.array_equal(centre(spy(n).own[1].lanes[0], Q), S1)]),
    ("restart", "no item comes back after a restart: s1", [again("restart")]),
    ("approval", "an approval is needed: a signature with none", [unasked("none")]),
    ("approval spent", "it serves one list: a signature from a later list", [unasked("spent")]),
    ("mu", "mu is formed: a signature on another message", [unasked("mu")]),
    ("free attempt", "a free attempt: s1", [again("free")]),
    ("free kit", "a free kit: one kit under two challenges", [twice("again")]),
    ("free coin, spent erases", "a free coin and the erasure of spent items, both dropped: a challenge known before the request", [foreseen((2, 3), (2, 3))]),
    ("distinct attempts", "distinct attempts: s1", [again("distinct")]),
    ("distinct kits", "distinct kits: one kit under two challenges", [twice("list")]),
    ("kit mark", "the mark on a kit: one kit under two challenges", [twice("freed")]),
    ("whole reply", "whole replies: a signature behind a skipped body", [skipped]),
    ("next positions", "the next positions in order: a signature at a picked position, with the earlier ones never masked", [ahead]),
    ("form of kappa", "spare bits of kappa: a picked challenge", [picked(lambda k, t: [k[0] + (t << 256), k[1]])]),
    ("bare coin", "a zero on List: a challenge known before the request", [foreseen((2,), (3, 4))]),
    ("bare mask", "a zero on Mask: one kit under two challenges", [side(1, (1,))]),
    ("bare xi", "a zero on the terms for xi, among seven: a picked challenge", [picked(lambda k, t: [k[0] ^ t, k[1]], 7)]),
    ("bare xp", "a zero on the terms for xi': opens on a false D", [opens(D=lower)]),
    ("bare seed", "a zero on the terms for seeds: opens", [opens()]),
    ("zero word", "the word of a zero: opens on a false D", [opens(D=lower)]),
    ("zero digest", "the digest in a zero: one kit under two challenges", [side(1, (1,))]),
    ("zero position", "the position in a zero: the difference for two kits under false challenges", [side(2, (1, -1))]),
    ("zero wire", "the wire in a zero: the sum of both parts of the coin, from one message", [half_coin]),
    ("zero owner", "the owner in a zero: opens", [opens()]),
    ("zero count", "f wires in a zero, among seven: opens", [opens(7)]),
    ("zero whole", "whole pieces in a zero: opens", [opens()]),
    ("use", "the use in keys and blinds: opens", [opens()]),
    ("key position", "the position in seeds: opens", [opens(n=3)]),
    ("newest digest", "the newest digest in keys, not d1: s1", [second_points]),
    ("fixed keys", "a digest in keys, not places in kit and coin: s1", [second_points]),
    ("blind owner", "the owner in blinds: opens on a false D", [opens(D=lower)]),
    ("blind position", "the position in blinds: opens on two false D", [opens(n=2, D=lambda x: [(x[0] - GAP) % PP, (x[1] + GAP) % PP])]),
    ("blind parts", "two parts of lambda: a picked challenge", [picked(lambda k, t: [k[0] ^ t, k[1] ^ t])]),
    ("all keep", "all owners keep: opens on a false D", [opens(D=lower, who=(3, 4))]),
    ("xi in chain", "xi in the chain: a picked challenge", [picked(lambda k, t: [k[0] ^ t, k[1]])]),
    ("new xp", "a new xi' in each Release: opens on a false D", [second_step]),
    ("reject key in chain", "the reject key in the chain: s1", [again("behind")]),
    ("showing", "the test of a showing: s1", [again("showing")]),
    ("kept key", "the key of a showing is the kept one: s1", [again("kept")]),
    ("held frees nothing", "a held list frees nothing: s1", [again("held")]),
    ("key shown", "the showing in (Z1) and (Z2): a refused response", [bare_places]),
    ("own rows", "rows from its own memory: eight verdict bits of a free kit", [bits]),
    ("clear elements", "rows on terms outside bodies only: honest accounts do not count, a stall", [stalls({"mask": 1})]),
    ("signature", "the signature in step 4: 16 coefficients of s1", [read_key(2)]),
    ("veil", "the veil: 16 coefficients of s1", [read_key(1)]),
    ("weights last", "weights after all elements: a liar is cleared", [cleared]),
    ("no timer", "no timer on a list: a stall", [stalls(QUIET, ticks=True)]),
    ("free senders", "replies from free senders: six lists are lost", [stalls({"coin": 99, "unsigned": 99}, end="lost")]),
    ("misfit", "a dispute at a misfit: a stall", [stalls({"coin": 1}), stalls({"mask": 1})]),
    ("f + 1 owners", "a verdict from f + 1 owners: a stall", [stalls({"other bit": 99})]),
    ("tested showing", "only tested keys are shown: the stock is lost", [stalls({"seed": 1, "target": 4}, QUIET, end="fresh")] * 4),
    ("refusal answered", "no showing after a refusal: the stock is lost", [stalls({}, QUIET, (1, 2, 3), end="fresh")]),
    ("debt by list", "a debt ends on values for its own summary, among seven: a liar is cleared, and a third dispute comes", [stale] * 2),
    ("read points stay", "points that a reply has read stay in the test: a stall", [stalls({}, plan=p) for p in TWO]),
    ("others pass", "other messages pass a showing that waits, among seven: a list of new items waits for a fresh start", [cut_off("new")] * 2),
    ("hold on items", "a hold on the items of a list, among seven: the stock is lost", [overtaken] * 2),
    ("size of S", "2f + 1 owners: a stall", [two_batches]),
    ("dismiss at the end", "dismiss at the end of a list: a stall", [stalls({"response": 9})]),
    ("timer on freed items", "the timer on a list that names a freed item, among four and seven: a stall", [restarted(4), restarted(7)]),
    ("timer beside a held showing", "the timer beside a held showing, among seven: a stall", [capped(7, {"seed": 99, "target": 3}, (1, 2, 3, 4, 5, 6))]),
    ("List held at the cap", "a List held at the cap, among seven: five messages in a row end on refusals", [past_cap] * 2),
    ("showing first", "showings before spend: the stock is lost", [stalls({}, end="fresh")]),
    ("end on refusals", "the end on refusals: a stall", [declined]),
    ("fresh start", "the fresh start, among seven: a stall", [cut_off("old")] * 2),
    ("close in place", "close takes the place of held showings, among seven: messages are held for good", [cut_off("left")] * 2),
    ("ended list", "no dispute on a list that has ended: a stall", [late_point]),
    ("fit of bare points", "2f + 1 bare points fit: an honest name", [stalls({"response": 9, "lane sum": 9}, end="named")] * 4),
    ("Verify", "Verify: a triple that has no encoding is handed out", [handed]),
]
IDLE = [
    ("owners", "the owners from the record", [opens(D=lower, owners=o, tries=6) for o in ((1, 2), (1, 4), (1, 2, 3, 9))] + [opens(owners=(1, 2, 3), tries=6)]),
    ("zero use", "the use in a zero", [opens(slot=0, who=(2, 3, 4), tries=6), opens(slot=0, D=lower, tries=6), opens(7, slot=0, who=(3, 4, 5, 6, 7), tries=3)]),
    ("key owner", "the owner in keys and seeds", [opens(n=2, tries=6), opens(D=lower, tries=6), second_points]),
    ("blind digest", "the digest in blinds, with the item in its place", [opens(D=lower, tries=6), picked(lambda k, t: [k[0] ^ t, k[1]]), second_points]),
    ("free coin", "a free coin alone", [foreseen((2, 3), (2, 3)), foreseen((2, 3), (2, 3), False)]),
    ("spent erases", "the erasure of spent items alone", [again("spent"), twice("spent"), foreseen((2, 3), (2, 3))]),
    ("listed kits, next positions", "listed kits at a Mask, on a step back with the order dropped too", [back_step] * 2),
    ("form of D", "the form of D", [opens(n=3, D=lambda x: [v + PP * (v + PP < 2 ** 49) for v in x])]),
    ("one answer", "one answer in a dispute, whose repeats are equal", [repeated]),
]
LIES = ["coin", "mask", "xi", "xp", "seed", "chain tag", "seed tags", "other bit", "garbage", "response", "short", "silent start", "silent next"]
AFTER = [None, "unsigned", "account level", "account fit", "value", "lane sum", "plain point", "silent dispute", "silent values", "silent sums", "silent places"]
STAGE = dict(start=["coin", "short"], next=LIES[1:11] + ["silent next"], dispute=AFTER[1:4], values=["value"], sums=["lane sum"], places=["plain point"])


def part_one():
    for N, count, slow in ((4, 24, ()), (4, 12, (2,)), (7, 12, ()), (7, 8, (3, 6))):
        land, c = desk(Net(N + count), {}, N, (), slow=slow)
        sigs = [c.sign(b"%d" % m, land.W.all) for m in range(count)]
        check("%d holders, %d slow: %d of %d verify, after %d misses; nobody is named" % (N, len(slow), sum(map(bool, sigs)), count, c.log.count("miss")), all(sigs) and not c.named)
    land, c = desk(Net(5), {}, 4, (), prep=(1, 3, 4))
    check("three of four prepare: 6 verify; nobody is named", all(c.sign(b"%d" % m, (1, 3, 4)) for m in range(6)) and not c.named)
    land, c = desk(Net(6), {}, 7, ())
    land.W.none = 40
    sigs = [c.sign(b"%d" % m, land.W.all, tries=30) for m in range(6)]
    c.wait(lambda: False)
    check("true picks of none among seven: %d disputes clear all, and 6 verify" % c.log.count("dispute"), all(sigs) and "dispute" in c.log and not c.named | c.owes)
    told = {True: [], False: []}      # lies told and lies planned, in runs on pairs and in runs on plans
    for N, cheats in ((4, (1,)), (4, (3,)), (7, (1, 2)), (7, (2, 6))):
        rng, good, names, owing, lost, fresh = np.random.default_rng(N + cheats[0]), 0, 0, 0, 0, 0
        runs = [(x, y) for x in LIES for y in AFTER if rng.random() < (.35 if N == 4 else .12)] + [None] * (30 if N == 4 else 10)
        for t, run in enumerate(runs):
            land, c = desk(Net(1000 * N + t), dict.fromkeys(run or (), 9), N, cheats, early=.02 * (t % 2), roam=[j for j in range(1, N + 1) if j not in cheats])
            for j in cheats if not run else ():      # four lies, each before a call that is drawn and may never come
                land.p[j].plan = [(call, int(rng.integers(1, 5)), str(rng.choice(STAGE[call]))) for call in rng.choice(list(STAGE), 4)]
            if N == 7 and run:
                land.p[cheats[1]].lie = {LIES[int(rng.integers(len(LIES)))]: 9, run[1]: 9}
            sigs = [c.sign(b"%d" % m, land.W.all) for m in range(3)]
            c.wait(lambda: False)
            good += all(sigs) and c.named | c.owes <= set(cheats) and c.log.count("dispute") <= len(cheats) and not c.forced
            told[bool(run)].append((sum(land.p[j].told for j in cheats), 4 * len(cheats)))
            names, owing, lost, fresh = names + len(c.named), owing + len(c.owes), lost + c.log.count("dispute"), fresh + c.log.count("fresh start")
        check("%d runs of lies among %d, with f honest slow in each list: in %d all verify, only cheaters are named or owe, f disputes at most come, and only an early timer gives a fresh start"
              " (%d named, %d owe, %d disputes, %d fresh starts)" % (len(runs), N, good, names, owing, lost, fresh), good == len(runs))
    check("each of the %d runs on pairs of lies holds a lie; in the %d runs on plans %d of %d lies are told, and %d runs hold none"
          % (len(told[True]), len(told[False]), *map(sum, zip(*told[False])), sum(not x for x, _ in told[False])), all(x for x, _ in told[True]))
    check("bent seeds for two slow holders in turn, among seven: all verify, with no fresh start, in 6 runs", all(chained(Net(t)) for t in range(6)))
    land, c = desk(Net(8), QUIET, prep=(1, 2, 3))
    check("the limit: items with 2f honest preparers stall beside f silences", c.sign(b"m", land.W.all) is None and c.log == ["stall"])
    land, c = desk(Net(9), QUIET)
    check("the limit: so does a list that only 2f honest holders approve", c.sign(b"m", (2, 3)) is None and c.log == ["stall"])


if __name__ == "__main__":
    print("1. An honest coordinator")
    part_one()
    print("2. Moves")
    controls(check, TABLE, IDLE, [lambda n: desk(n, {})[1].sign(b"m", (1, 2, 3, 4)), lambda n: past_cap(n, "signed")])
    check("control: the step back opens a refused response once the new xi' is dropped too", all(back_step(Net(t, ["listed kits", "next positions", "new xp"])) for t in range(2)))
    check("control: repeats of a dispute differ once the weights come from the request", repeated(Net(0, ["one answer", "weights last"])))
    check("control: where other messages pass, the list of new items signs, and the fresh start comes at a later list", all(cut_off("later")(Net(t)) for t in range(2)))
    check("control: with 2f + 1 owners the older batch is spent, and the message is signed", two_batches(Net(0), True))
    sys.exit(1 if bad else 0)
