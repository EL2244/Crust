"""A small model of links on trees and rows (proofs/glaze-lasting-links.md, sections 2 and 3), on the session of _lasting_session.py in its late form.

A process holds a store that it only reads, and in memory its meetings, counts, holder's halves and ends. Frames are ideal, and so is the set-up of transfers.
A call gives rows and bits that are a hidden function of the owner's half and the label, so that a repeated label repeats them. The string that the owner lacks
hashes the holder's key of four digits, and the holder's check tests one digit if the owner bets on it. A lost bet moves the holder's rows by this digit.
A turn grows four trees on such a call. The missing leaves give the new key, and a hash of all leaves stands for the new roots. Trees, rows, the test of a link, pins, ends, restarts,
the anchor run and the anchored test are real. Key and shares are dealt, and so is a first anchor. A link commits to all ten rows of a share, of which the late form reads four.
The names of the ends that a prover is to use come with the request of step 0. An ended end stands for a mark where ends are stored.
"""
import numpy as np

from _inputs_kit import H, Party, Refused, flow, step, xor
from _lasting_session import *

MA, ROWS, X = 5, 5 * DEG // K, RANK * DEG  # samples of the anchor, rows of a share, entries of a share of sk
KD, KB = 4, 3  # digits of a holder's key, and their bits
DEC = np.array([lag(COL[:K], a) for a in MSG], object)
def gmat2(seed): return np.rint(np.random.default_rng(list(H("anchor", seed))).normal(0, S_G, (M, MA * DEG))).astype(int).astype(object)
def kids(node, *tweak): x = flow(32, "node", node, tweak); return x[:16], x[16:]
def total(xs): return functools.reduce(xor, xs, bytes(16))


def grow(root, *tweak, depth=B):
    """The leaves of a tree, and for each level the sums of its left and of its right nodes."""
    level, sums = [root], []
    for l in range(depth):
        level = [x for i, n in enumerate(level) for x in kids(n, tweak, l, i)]
        sums.append((total(level[0::2]), total(level[1::2])))
    return level, sums


def puncture(bits, got, *tweak):
    """All leaves but the one at the complements of the bits."""
    level, at = [None], 0
    for l, (r, s) in enumerate(zip(bits, got)):
        level = [x for i, n in enumerate(level) for x in (kids(n, tweak, l, i) if n else (None, None))]
        level[2 * at + r] = xor(s, total(x for x in level[r::2] if x))
        at = 2 * at + 1 - r
    return level, at


def world(net):
    st, sk = deal(net)
    name = st[0]["name"]
    A = matrix(lambda x: inner([cut(res(X, Q, "anchor", name, j)) for j in range(MA)], x), X)
    t = (A.dot(sk) + O(np.rint(net.rng.normal(0, 3, MA * DEG)))) % Q
    return [dict({k: s[k] for k in ("key", "name", "f", "k", "seal")}, A=A, t=t) for s in st], sk


def transfers(a, b):
    """A set-up of transfers between two processes. Each keeps a holder's half in memory and writes an owner's half."""
    lid, a.net.setups = a.net.rng.bytes(32), getattr(a.net, "setups", 0) + 1
    for x, y in ((a, b), (b, a)):
        roots = a.net.rng.bytes(32)
        x.hold[lid] = dict(roots=roots, key=[int(v) for v in a.net.rng.integers(0, 2**KB, KD)], partner=y.i, alive=True)
        y.own[x.i] = y.disk["o"][x.i] = dict(lid=lid, roots=roots)
        if not x.keeps("holder in memory"):
            x.disk["h"][lid] = dict(x.hold[lid])


def strings(roots, key, label, at, off=0):
    """The bit of the owner, and the pair of the holder. With no key the string at the other bit is missing."""
    bit, row = flow(1, "bit", roots, label, at)[0] & 1, flow(16, "row", roots, label, at, off)
    out = [flow(16, "string", row), flow(16, "string", row, key) if key else None]
    return bit, out[::1 - 2 * bit]


def fits(built, check):
    """The check of trees, on all leaves but one of each."""
    for (lv, at), (sm, dg) in zip(built, check):
        m = [flow(16, "check", x) if x else None for x in lv]
        m[at] = xor(sm, total(x for x in m if x))
        if H(m) != dg:
            return False
    return True


class Proc(Party):
    """A process of party i. disk holds what outlives it: prover's ends, and verifier's ends if they are put away (takeout) or stored beside marks in memory (stored)."""

    TREES, DEPTH = COLS, B

    def __init__(s, net, i, store, corrupt=False, takeout=False, stored=False):
        super().__init__(net, i, corrupt)
        s.i, s.st, s.disk, s.takeout, s.stored = i, store, {"p": {}, "v": {}, "o": {}, "h": {}, "m": {}, "t": {}}, takeout, stored
        s.load()

    def uses(s, rule): return s.net.met.add(rule) or rule not in s.net.drop

    def load(s):
        s.tr, s.v, s.waiting, s.pending, s.at_once = {}, {}, {}, [], False
        s.p, s.own, s.making, s.hold = dict(s.disk["p"]), dict(s.disk["o"]), dict(s.disk["m"]), {k: dict(e) for k, e in s.disk["h"].items()}
        s.turning = dict(s.disk["t"])
        if s.takeout or s.stored or not s.keeps("memory"):
            s.v = {j: dict(e) for j, e in s.disk["v"].items()}
            if s.takeout and s.keeps("erase at load"):
                s.disk["v"] = {}

    def kill(s):
        for e in s.v.values():
            e["alive"] = False

    def crash(s): s.kill(); s.load()

    def put_away(s):
        s.disk["v"] = {j: dict(e, alive=True) for j, e in s.v.items() if e["alive"] or not s.keeps("live ends only")}
        if s.keeps("ends leave memory"):
            s.kill()
            s.v = {}

    def stop(s): s.put_away(); s.crash()

    def end(s, e):
        if s.keeps("a failure ends"):
            if s.at_once and not s.keeps("lock"):
                s.pending.append(e)
            else:
                e["alive"] = False

    def together(s, jobs):
        """Replies that come at one time. With no lock all of them read their ends before the first failure ends one."""
        s.at_once = True
        out = [job() for job in jobs]
        for e in s.pending:
            e["alive"] = False
        s.at_once, s.pending = False, []
        return out

    @step("j")
    def hello(s, j):
        s.waiting[j] = s.fresh() if s.keeps("own value in the meeting") else b"the same value"
        return s.waiting[j]

    @step("j", "value")
    def met(s, j, value):
        if j not in s.waiting:
            raise Refused("fields")
        s.tr[j] = dict(name=H("meeting", s.st["key"], s.st["name"], {s.i: s.waiting.pop(j), j: value}))
        return True

    def called(s, j, h, lid, count, word="columns"):
        """The label of a call, and the name of its link or of the new halves."""
        label = word if s.uses("word in the label") else 0, s.tr[h if j == s.i else j]["name"] if s.uses("meeting in the label") else 0, count
        return label, H(word, lid, j, h, label)

    def call(s, half, label, shape=None, off=0):
        (trees, depth), at = shape or (s.TREES, s.DEPTH), lambda c, l: (c if s.uses("a transfer for a level") else 0, l)
        x = [[strings(half["roots"], half.get("key"), label, at(c, l), off) for l in range(depth)] for c in range(trees)]
        return [[p for _, p in col] for col in x] if "key" in half else ([[b for b, _ in col] for col in x], [[p[b] for b, p in col] for col in x])

    def counter(s, name, word): return name if s.uses("one count for links and turns") else name + word

    def first(s, j, word):
        """The first message of an owner."""
        if j not in s.tr or j not in s.own:
            raise Refused("fields")
        c = s.counter("sent", word)
        s.tr[j][c] = s.tr[j].get(c, -1) + (1 if s.uses("count at the verifier") or s.corrupt or s.tr[j].get(c, -1) < 0 else 0)
        return dict(lid=s.own[j]["lid"], count=s.tr[j][c])

    def allow(s, h, word="columns"): s.tr[h]["waits"] = word

    def held(s, h, lid, count, bet, word):
        """The holder takes a first message. It gives the half and the shift of its rows."""
        half = s.hold.get(lid)
        if h not in s.tr or half is None or not half["alive"]:
            raise Refused("fields")
        c = s.counter("took", word)
        s.need(half_for_this_partner=half["partner"] == h, a_start_of_the_caller=s.tr[h].get("waits") == word, count_at_the_prover=count > s.tr[h].get(c, -1))
        s.tr[h]["waits"], s.tr[h][c] = None, max(count, s.tr[h].get(c, -1))
        off = 1 if half["partner"] != h else 0 if bet is None else (half["key"][bet[0]] - bet[1]) % 2**KB
        if s.keeps("output after the pass") and off:
            half["alive"] = not s.keeps("a failed call ends the half")
            raise Refused("check of a call")
        return half, off

    @step("h")
    def turn(s, h):
        """The owner starts a turn on a word of its caller."""
        out = s.first(h, "turn")
        label, new = s.called(h, s.i, **out, word="turn")
        s.turning[new] = dict(h=h, label=label, call=s.call(s.own[h], label, (KD, KB)))
        if not s.keeps("no turn is taken up again"):
            s.disk["t"][new] = s.turning[new]
        return out

    def twig(s, new, grower): return lambda c: (new if s.uses("name in tweaks of a turn") else grower, "half", c)

    @staticmethod
    def root(own, new, name, *at): return flow(16, "root", own, (name if new else 0, *at))  # a root that is not new hashes a lasting secret and no name

    @step("j", "lid", "count", "bet?")
    def sprout(s, j, lid, count, bet=None):
        half, off = s.held(j, lid, count, bet, "turn")
        label, new = s.called(s.i, j, lid, count, "turn")
        pair, tw, fresh = s.call(half, label, (KD, KB), off), s.twig(new, s.i), s.uses("new roots for a turn")
        own = s.fresh() if fresh else H(s.st["seal"], j)
        trees = [grow(s.root(own, fresh, new, "half", c), tw(c), depth=KB) for c in range(KD)]
        s.own[j] = s.disk["o"][j] = dict(lid=new, roots=H("roots", [t[0] for t in trees]))
        s.net.__dict__.setdefault("grown", {})[new], s.grew = s.own[j]["roots"], [t[0] for t in trees]  # no step reads grew, which serves the judge of a play
        marks = [[flow(16, "check", x) for x in t[0]] for t in trees]
        return dict(name=new, sums=[[[xor(x, y) for x, y in zip(sm, pr)] for sm, pr in zip(t[1], pair[c])] for c, t in enumerate(trees)], check=[(total(m), H(m)) for m in marks])

    @step("h", "name", "sums", "check")
    def prune(s, h, name, sums, check):
        e = s.turning.get(name)
        if e is None or e["h"] != h or len(check) != KD:
            raise Refused("fields")
        (bits, got), tw = e["call"], s.twig(name, h)
        built = [puncture(bits[c], [xor(sums[c][l][bits[c][l]], got[c][l]) for l in range(KB)], tw(c)) for c in range(KD)]
        half, ok = dict(roots=s.net.grown[name], key=[x[1] for x in built], partner=h, alive=True, seeds=[x[0] for x in built]), fits(built, check)
        s.net.place = next((c for c in range(KD) if not fits(built[c:c + 1], check[c:c + 1])), KD)  # the place of the first tree that fails may show
        if ok or s.keeps("a failed test ends the turn"):
            del s.turning[name]
        if not s.keeps("ready after the test"):
            s.hold[name] = half
        s.need(check_of_new_trees=ok)
        s.hold[name] = half
        return True

    @step("j")
    def start(s, j):
        """The verifier starts a link on a word of its caller."""
        out = s.first(j, "columns")
        if j in s.v and s.keeps("a start ends the older end"):
            s.v[j]["alive"] = False
        label, ln = s.called(j, s.i, **out)
        s.making[j] = dict(ln=ln, label=label, call=s.call(s.own[j], label), seed=s.fresh(), at=0)
        return out if s.keeps("seed after differences") else dict(out, seed=s.making[j]["seed"])

    def opened(s, j, ln, at):
        """The end as verifier that a message names. A message for no open end changes nothing, and one out of order ends the end."""
        e = s.making.get(j)
        if e is None:
            raise Refused("fields")
        s.need(messages_name_the_link=ln == e["ln"])
        if e["at"] != at:
            del s.making[j]
            raise Refused("order")
        return e

    @step("h", "lid", "count", "seed?", "bet?")
    def commit(s, h, lid, count, seed=None, bet=None):
        half, off = s.held(h, lid, count, bet, "columns")
        label, ln = s.called(s.i, h, lid, count)
        pair, own = s.call(half, label, off=off), s.fresh() if s.keeps("fresh bytes") or s.corrupt else b""
        if not s.uses("new roots"):
            own = H(s.st["seal"], h)
        tw = lambda c: (ln if s.uses("name in tweaks") else h, c)
        trees = [grow(s.root(own, s.uses("new roots"), ln, c), tw(c), depth=s.DEPTH) for c in range(s.TREES)]
        e = s.making[h, ln] = dict(ln=ln, h=h, seeds=[t[0] for t in trees])
        marks = [[flow(16, "check", x) for x in t[0]] for t in trees]
        out = dict(ln=ln, sums=[[[xor(x, y) for x, y in zip(sm, pr)] for sm, pr in zip(t[1], pair[c])] for c, t in enumerate(trees)],
                   check=[(total(m), H(m)) for m in marks], diff=s.content(e, own, seed))
        if not s.keeps("write after the answer"):
            s.disk["m"][h, ln] = e
        return out

    def share_for(s, h): return getattr(s, "toward", {}).get(h, s.st["f"])

    def content(s, e, own, seed):
        vals = np.concatenate([s.share_for(e["h"]), res(K, Q, "mask row", own, e["ln"]) * s.uses("mask of a link")])
        e["rows"] = getattr(s, "bend", lambda rows, *a: rows)(vals.reshape(-1, K).dot(ENC.T) % Q, e["ln"], seed, e["seeds"])
        u, e["tag"] = leaves(e["seeds"], ROWS + 1, "link rows", e["ln"] if s.uses("name in labels") else 0)
        return (e["rows"] - u) % Q

    @step("j", "ln", "sums", "check", "diff")
    def seed(s, j, ln, sums, check, diff):
        e = s.opened(j, ln, 0)
        bits, got = e["call"]
        tw = lambda c: (e["ln"] if s.uses("name in tweaks") else s.i, c)
        built = [puncture(bits[c], [xor(sums[c][l][bits[c][l]], got[c][l]) for l in range(s.DEPTH)], tw(c)) for c in range(s.TREES)]
        e["seeds"], e["dig"] = [x[0] for x in built], O(x[1] for x in built)
        e["at"] = None
        if len(check) != s.TREES:
            raise Refused("fields")
        s.need(check_of_trees=lambda: fits(built, check))
        s.keys(e, j, diff)
        e["at"] = 1
        if s.stored and not s.keeps("write at the pass"):
            s.disk["v"][j] = dict(ln=e["ln"], dig=e["dig"], part=(e["seeds"], e["dig"], e["keys"][:ROWS]), alive=True)
        return e["seed"]

    def keys(s, e, j, diff):
        s.need(counts=diff.shape == (ROWS + 1, COLS))
        u, t = leaves(e["seeds"], ROWS + 1, "link rows", e["ln"] if s.uses("name in labels") else 0)
        e["keys"] = (e["dig"] * (u + diff) - t) % Q

    @step("ln", "h", "seed")
    def open(s, ln, h, seed):
        e = s.making.get((h, ln))
        if e is None:
            raise Refused("fields")
        if s.keeps("one answer"):
            del s.making[h, ln]
        out, part = s.answer(e, seed)
        s.p[ln] = s.disk["p"][ln] = dict(h=h, part=part)
        return dict(out, ln=ln)

    def answer(s, e, seed):
        b = np.append(res(ROWS, Q, "beta", e["ln"], seed), 1)
        return dict(poly=DEC.dot(b.dot(e["rows"])[:K]) % Q, hash=H("link tags", e["ln"], b.dot(e["tag"]) % Q)), (e["seeds"], e["tag"][:ROWS])

    @step("j", "ln", "poly", "hash")
    def test(s, j, ln, poly, hash):
        e = s.opened(j, ln, 1)
        del s.making[j]
        sums, dig, part = s.sums(e, poly)
        s.need(link_test=hash == H("link tags", e["ln"], sums))
        s.v[j] = dict(ln=e["ln"], dig=dig, part=part, alive=True)
        if s.stored or not s.keeps("memory"):
            s.disk["v"][j] = dict(s.v[j])
        return True

    def sums(s, e, poly):
        if len(poly) != K:
            raise Refused("fields")
        b = np.append(res(ROWS, Q, "beta", e["ln"], e["seed"]), 1)
        return (e["dig"] * ENC.dot(poly) - b.dot(e["keys"])) % Q, e["dig"], (e["seeds"], e["dig"], e["keys"][:ROWS])


class Session(Signer):
    """A session of a process. Its view of the store holds the pinned ends, and no marks."""

    def __init__(s, proc):
        Party.__init__(s, proc.net, proc.i, proc.corrupt)
        s.i, s.proc, s.at, s.disk = proc.i, proc, None, set()

    ANCHORED = True

    def view_of(s, names):
        pr = s.proc
        s.pin, s.ln = {j: pr.v[j] for j in s.o}, names
        s.used = getattr(s, "used", []) + list(s.pin.values())
        s.st = dict(pr.st, p={h: pr.p[n]["part"] for h, n in names.items()}, v={j: e["part"] for j, e in s.pin.items()}, marks=set())
        if s.ANCHORED and s.uses("anchor in the task"):
            s.st["name"] = pr.st["name"], H(pr.st["A"], pr.st["t"])  # the task names store and anchor, and sid hashes both
        if s.corrupt:
            s.st["f"] = getattr(pr, "as_if", s.st["f"])

    def link(s, j, h): return (s.ln[h], s.pin[h]["ln"]) if j == s.i else (s.pin[j]["ln"], s.ln[j])  # both names of the pair
    def label(s, j, h, use): return (s.link(j, h) if s.uses("name in labels") else s.st["name"], s.sid, j, h, use)
    def tag(s, j, frm, to, *m): return H("tag", s.st["k"][j], s.st["key"], frm, to, s.link(frm, to) if s.uses("name in the string") else 0, m)

    def turn(s, *at):
        ok, s.at = s.at in at, None
        if not ok:
            raise Refused("order")
        s.need(pinned_ends_live=all(e["alive"] for e in s.used))

    @step("S", "form", "links")
    def start(s, S, form, links):
        pr, s.o = s.proc, [j for j in S if j != s.i]
        if len(S) < T or len(set(S)) != len(S) or s.i not in S or set(links) != set(s.o) or any(n not in pr.p for n in links.values()) or any(j not in pr.v for j in s.o):
            raise Refused("fields")
        s.need(ready_ends=all(pr.v[j]["alive"] for j in s.o), end_for_this_partner=all(pr.p[n]["h"] == h for h, n in links.items()))
        s.view_of(links)
        s.S, s.form, s.nonce, s.at, s.opened = S, form, s.fresh(), 0, [0, 1]
        return s.nonce

    @step("rnd", "tags")
    def project(s, rnd, tags):
        s.turn(2)
        seed = s.total(0, rnd, tags)
        s.G, s.G2 = gmat(seed), gmat2(seed) * s.uses("anchor")
        s.z, s.own, s.at = s.y + s.G.dot(s.ph), s.G2.dot(s.st["A"].dot(s.f[:X])), 3
        return (s.z - s.own + s.zpad()) % Q

    def zpad(s): return s.zs(M, Q, "project", s.dg) * s.uses("pad on projections")

    @step("z")
    def toss2(s, z):
        s.turn(3)
        full = cen(z + s.G2.dot(s.st["t"]) + s.G.dot(s.nz - s.ph), Q)
        if not s.corrupt and sum(full**2) > (len(s.S) - 7 / 8) * B1:
            raise Refused("K3")
        s.zsum = z + s.own  # so that the target of K4 is that of the base
        s.view(z)
        return s.opening(1, 4)

    @step("rnd", "tags")
    def early(s, rnd, tags):
        s.turn(4)
        s.chi = res(M, Q, s.total(1, rnd, tags))
        wl, wf = early_weights(s.a, s.G, s.chi, s.form)
        wl[:X] = (wl[:X] - s.chi.dot(s.G2).dot(s.st["A"])) % Q
        s.at = 5
        return s.test(0, wl, wf)

    def columns(s, j, *a):
        was, s.failed = s.failed, False
        out = super().columns(j, *a)
        if s.failed and not s.corrupt:
            s.proc.end(s.pin[j])
        s.failed |= was
        return out

    def spoil(s, h, m): x = (*m[0][:-1], b"false"); return x, s.tag(h, s.i, h, s.dg, x)

    def again(s):
        """With no pins Check takes the ends that are ready now. The keys on fresh values stay those of round 1."""
        if not s.keeps("pins") and not s.corrupt:
            s.used = []
            s.view_of(s.ln)

    def accept(s, **m): s.again(); return super().accept(**m)


class Twice(Session):
    """A session with a second test in form T, on the second cover of Upload. The model sends two hashes."""

    def toward(s, h, count, use): return super().toward(h, count, ("cover", 0) if use == ("cover", 1) and not s.uses("a pad for each test") else use)

    @step("rnd", "tags")
    def early(s, rnd, tags):
        s.turn(4)
        seed = s.total(1, rnd, tags)
        s.chis, s.ws, s.at = [res(M, Q, seed, e * s.uses("weights for each test")) for e in (0, 1)], [], 5
        for chi in s.chis:
            wl, wf = early_weights(s.a, s.G, chi, s.form)
            wl[:X] = (wl[:X] - chi.dot(s.G2).dot(s.st["A"])) % Q
            s.ws.append((wl, wf))
        s.use = [0, int(s.uses("a cover for each test"))]
        out = {h: [s.open(h, s.lam * wl % Q, wf, s.cover[h][e], s.dg) for (wl, wf), e in zip(s.ws, s.use)] for h in s.o}
        return {h: (x, s.tag(h, s.i, h, s.dg, x)) for h, x in out.items()}

    def verify(s, e, hand, target):
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_opening", s.dg, {j: x[0] for j, x in hand.items()})
        s.failed, rest = False, s.zsum - s.z - s.G.dot(s.sum - s.ct + s.pad)
        got = [sum(s.columns(j, weight(s.S, j) * wl % Q, wf, s.key[j][u - 2], *hand[j][0][k], s.dg) for j in s.o) + s.toward(s.i, 1, ("cover", u))[0] - chi.dot(rest)
               for k, (chi, (wl, wf), u) in enumerate(zip(s.chis, s.ws, s.use))]
        s.need(column_test=not s.failed)
        return (not s.keeps("K4 on both") or got[1] % Q == 0) and got[0] % Q == 0

    def multiply(s, **m): s.chi = s.chis[0]; return super().multiply(**m)


class AnchorRun(Session):
    """Steps 0 to 5 on samples with small noise. At its pass the process keeps matrix and sum as its anchor."""
    ANCHORED = False

    def start(s, **m):
        out = super().start(**m)
        if out is not None and s.keeps("tied ends") and not all(e.get("tied") for e in [*s.pin.values(), *(s.proc.p[n] for n in s.ln.values())]):
            s.net.refused.append((s.name, "start", "tied ends"))
            s.at = out = None
        return out

    @step("nonces")
    def upload(s, nonces):
        if not s.keeps("an anchor run pins") and not s.corrupt:
            s.used = []
            s.view_of(s.ln)
        s.turn(0)
        if nonces.get(s.i) != s.nonce:
            raise Refused("fields")
        s.sid = s.dg = H("anchor run", s.st["key"], s.st["name"], s.S, nonces)
        s.A = matrix(lambda x: inner([cut(res(X, Q, "anchor", s.st["name"], s.sid, j)) for j in range(MA)], x), X)
        s.lam = weight(s.S, s.i)
        s.f, s.nz, s.pad, s.y = s.lam * s.st["f"] % Q, s.gauss(3, MA * DEG), s.zs(MA * DEG, Q, "upload", s.sid), s.gauss(SY, M)
        s.ct, s.rnd, s.rows, s.cover = (s.A.dot(s.f[:X]) + s.nz + s.pad) % Q, [s.fresh() for _ in range(4)], {}, {}
        hand = {h: s.commit(h, np.concatenate([s.y, O([0] * 12)]) % Q) for h in s.o}
        s.at = 1
        return dict(ct=s.ct, cm=[H("cm", s.sid, s.i, e, r) for e, r in enumerate(s.rnd)], hand=hand)

    def toss1(s, **m):
        out = super().toss1(**m)
        s.sum = m["ct"] % Q
        return out

    @step("rnd", "tags")
    def project(s, rnd, tags):
        s.turn(2)
        s.G = gmat2(s.total(0, rnd, tags))
        s.z, s.at = s.y + s.G.dot(s.nz), 3
        return s.z

    toss2 = Signer.toss2

    @step("rnd", "tags")
    def early(s, rnd, tags):
        s.turn(4)
        s.chi, s.at = res(M, Q, s.total(1, rnd, tags)), 5
        return s.test(0, np.concatenate([-s.chi.dot(s.G).dot(s.A) % Q, O([0] * 3 * DEG)]), np.concatenate([s.chi, O([0] * 12)]))

    @step("hand")
    def multiply(s, hand):
        s.turn(5)
        ok = s.verify(0, hand, s.chi.dot(s.zsum - s.z - s.G.dot(s.sum - s.ct + s.pad)))
        s.need(K4_before_the_anchor=ok)
        s.proc.st = dict(s.proc.st, A=s.A, t=s.sum)
        return True
