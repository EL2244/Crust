"""Parties of the seed anchor: their steps and tests, on both bases.

Digits, weights, sums and slots are real, in Z[X]/(X^4 + 1) with a slot prime of 14 bits. The polynomial of a label comes from a hash, so no lattice instance is built.
Ideal parts: the window proof, the test of a window at one checker (a head can be fitted to any f checkers), the broadcast, signatures and a safe chain.
Tests of the bases raise Refused("base") and are never dropped.
"""
import functools
from itertools import combinations

import numpy as np

from _inputs_kit import H, Net, Party, Refused, flow, rising, step, wire

P, D, B = 12289, 16, 8      # slot prime, unit of the published low digit, bound on noise
E = D + 2 * B + 1      # bound on the doubled row error in the checked form
ROOT = next(x for x in (pow(g, (P - 1) // 8, P) for g in range(2, 99)) if pow(x, 4, P) == P - 1)
SLOT = np.array([[pow(ROOT, (2 * s + 1) * b, P) for b in range(4)] for s in range(4)])
TURN = [np.linalg.matrix_power(np.array([[0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]), e) for e in range(8)]
GROUP, POINT = {4: (0, 2, 4, 6), 7: range(8)}, {4: (0, 2, 4, 6, 1), 7: (1, 2, 3, 4, 5, 6, 7, 0)}      # the last point is no place of the list
PENDING = "pending"


def draw(shape, m, *a): return (np.frombuffer(flow(8 * int(np.prod(shape)), *a), np.uint64) % np.uint64(m)).astype(np.int64).reshape(shape)
def centred(x, m): return (x + m // 2) % m - m // 2


@functools.cache
def weights(N, S):
    out = [e for e in GROUP[N] if e not in {POINT[N][i] for i in S}]
    return [functools.reduce(np.dot, [TURN[0] - TURN[(POINT[N][i] - e) % 8] for e in out], TURN[0]) for i in S]


@functools.cache
def bound(form, N):
    s = max(sum(int(abs(g).sum(1).max()) for g in weights(N, S)) for S in combinations(range(N), N - (N - 1) // 3))
    return s * (2 + D // 2 + B) + 1 if form == "split" else s * (E + 3) + 1


def sums(form, N, S, rows, j):
    """L_S on element j, one line for each component that a view reads."""
    return (1 if form == "split" else 2) * sum((D * x["low"][:, j] + D // 2) @ g.T for g, x in zip(weights(N, tuple(S)), rows))


def place(form, view, comp):
    """Window, element and the pairs of component and slot of a view."""
    per = 2 if form == "split" else 4
    w, p = divmod(view, per * comp)
    j, s = divmod(p, per)
    return w, j, ((0, 2 * s), (0, 2 * s + 1)) if form == "split" else ((0, s), (1, s))


class World(Net):
    """One committee on one safe chain, with the ideal parts."""

    def open(n, form, N, comp=24, gap=16, keep=99, served=0):
        """The base keeps window 0 through the epoch keep, and all others for good. Windows from served on serve later epochs."""
        n.form, n.N, n.f, n.comp, n.life = form, N, (N - 1) // 3, comp, dict(keep=keep, served=served)
        n.T, n.G = N - n.f, max(1, round(gap * bound(form, N) / (2 * D))) * 2 * D
        n.Q, n.A, n.per = P * n.G + 1, 1 if form == "split" else 2, 2 if form == "split" else 4
        n.C = tuple(sorted(int(c) for c in n.rng.choice(N, n.f, replace=False)))
        n.good, n.secret_, n.true, n.tops, n.first, n.echoes, n.chain, n.kept = [i for i in range(N) if i not in n.C], n.rng.bytes(32), set(), {}, {}, {}, [], {}
        n.sk, n.vk = zip(*(n.pair("sig") for _ in range(N)))
        n.p, n.noted = {i: Node(n, i) for i in n.good}, {}      # noted serves the chain only, when a block makes those below it final
        return n

    def key(n, era=0, lie={}):
        """A key that a final block fixes. Gives its name, or None if an honest party refuses it."""
        dsc = dict(form=n.form, N=n.N, G=n.G, comp=n.comp, era=era, rule="anchored", **n.life, final=tuple(H("key", n.secret_, era, i) for i in range(n.N)))
        n.dscs = getattr(n, "dscs", []) + [dsc]
        return H(dsc) if all([p.take(dsc=dsc, **lie.get(i, {})) for i, p in n.p.items()]) else None

    def share(n, key, i, w): return sum(draw((n.A, n.comp, 4), n.Q, n.secret_, key, w, k) @ TURN[POINT[n.N][i] * k % 8].T for k in range(n.T)) % n.Q
    def tag(n, key, i, w, kd, x): return H("proof", n.secret_, key, i, w, kd, x["low"], x["dig"])
    def memo(n, x, label, f): return (n.kept.get((id(x), label)) or n.kept.setdefault((id(x), label), (x, f())))[1]      # saves time only
    def verify(n, key, i, w, kd, x): return x["proof"] == n.memo(x, (key, i, w, kd), lambda: n.tag(key, i, w, kd, x))
    def test(n, v, x): return H(x["key"], x["party"], x["window"], x["low"], x["dig"]) in n.true or v in x["head"][0][:n.f]

    def rows(n, key, i, w, how="honest", fit=(), salt=0):
        """how: honest; up, twin or down (valid, with errors at one end of the range; twin has the tokens of up, and down has others); false (no proof); other (proved under a key for another share)."""
        G, Q, final = n.G, n.Q, next(d for d in n.dscs if H(d) == key)["final"]
        u, kd = (draw((n.A, n.comp, 4), Q, "other", i, w), H("other key", i)) if how == "other" else (n.share(key, i, w), final[i] if i < n.N else b"")
        y = (u + {"up": B, "twin": B, "down": -B + 1}.get(how, draw(u.shape, 2 * B + 1, n.secret_, key, i, w, "noise") - B)) % Q
        t, low = y // G, np.maximum(y % G - (2 * B - 1) * (how == "twin"), 0) // D
        t2 = 2 * t
        if how == "down":
            if n.form == "split":
                t, low = t - 1, low + G // D
            else:
                s = np.where(low < G // D // 2, 1, -1)
                t2, low = t2 - s, low + s * (G // D // 2)
        if how == "false":
            low = draw(low.shape, G // D, "false", i, w)
        if n.form == "split":
            err, top = centred(u - G * t - D * low, Q), t % P
            ok = (err >= -B).all() and (err < D + B).all()
        else:
            err, top = centred(2 * (u - D * low - D // 2) - G * (t2 % P), Q), t2 * ((P + 1) // 2) % P
            ok = (abs(err) <= E).all()
        assert ok == (how != "false")
        tok = lambda v: tuple(int(SLOT[s] @ top[a, place(n.form, v, n.comp)[1]] % P) for a, s in place(n.form, v, n.comp)[2])
        views = range(w * n.per * n.comp, (w + 1) * n.per * n.comp)
        x = dict(key=key, party=i, window=w, low=low, dig=b"".join(H(key, i, v, tok(v))[:8] for v in views))
        n.tops[x["dig"]] = {v: tok(v) for v in views}
        if n.form == "split":
            return x | dict(kd=kd, proof=n.tag(key, i, w, kd, x) if ok else b"")
        if ok and how != "other":
            n.true.add(H(key, i, w, low, x["dig"]))
        return x | dict(head=(tuple(fit), salt))

    def send(n, x, to=None, testers=None):
        """The broadcast of the base. In the checked form a window is delivered on T echoes, those of cheaters included."""
        at = x["key"], x["party"], x["window"]
        if n.form == "split":
            if n.first.setdefault(at, H(x)) != H(x):
                return False
        else:
            got = n.echoes.setdefault(H(x), set())
            got |= {v for v in (n.good if testers is None else testers) if n.p[v].test(rows=x)}
            if len(got) + n.f < n.T:
                return False
        [n.p[v].deliver(rows=x) for v in (n.good if to is None else to)]
        return True

    def window(n, key, w, cheat="up"):
        """All parties send their rows for a window. Gives them by party."""
        out = {i: n.rows(key, i, w, cheat if i in n.C else "honest") for i in range(n.N) if cheat or i not in n.C}
        [n.send(x) for x in out.values()]
        return out

    def record(n, key, w, rows, parties=None): return dict(key=key, window=w, parties=tuple(parties or (x["party"] for x in rows)), digests=tuple(digest(n, x) for x in rows))

    def votes(n, block, hand=lambda v: (), voters=None, false=None):
        """Honest votes. Voters first ask for the blocks below, and a cheater may answer first with a false one."""
        for v, g in ((v, g) for v in voters or n.good for g in block["below"]):
            [n.p[v].fetch_block(digest=g, block=b) for b in [false] + [q.serve_block(digest=g) for q in n.p.values()] if b]
        return [v for v in voters or n.good if n.p[v].vote(block=block, rows=list(hand(v)))]

    def notarize(n, block, hand=lambda v: (), voters=None):
        votes = n.votes(block, hand, voters)
        if len(votes) + n.f >= n.T:
            n.noted[H(block)] = block
        return len(votes) + n.f >= n.T

    def finish(n, block, hand=lambda v: (), to=None):
        if not n.notarize(block, hand):
            return False
        for b in [n.noted[g] for g in block["below"]] + [block]:
            n.chain.append(b)
            [n.p[v].see(at=len(n.chain) - 1, block=b, kind="final") for v in (n.good if to is None else to)]
        return True

    def pull(n, p, key, w):
        for i, g in p.lacks(key=key, window=w) or ():
            for q in n.p.values():
                if x := q.serve(key=key, window=w, party=i, digest=g):
                    p.fetch(rows=x, key=key, window=w, party=i)

    def cert(n, p, key, view, S):
        """A certificate toward p. A cheater sends the token that fits the window which p has delivered."""
        w = place(n.form, view, n.comp)[0]
        return dict(key=key, view=view, signers=tuple(S), tokens=tuple(n.tops[p.disk["rows"][key, i, w]["dig"]][view] for i in S))

    def sets(n, among=None, most=6):
        all_ = list(combinations(range(n.N) if among is None else sorted(among), n.T))
        return all_[::max(1, len(all_) // most)]

    def values(n, key, w, more={}, readers=None, among=None):
        """For one view of each element of the window, what honest readers get from certificates of several sets, with and without the copies in more."""
        readers = list(n.p.values())[:3] if readers is None else readers
        [n.pull(p, key, w) for p in readers]
        return {v: {p.read(**n.cert(p, key, v, S), **m) for p in readers for S in n.sets(among) for m in [{}] + [more] * bool(more)} for v in range(w * n.per * n.comp, (w + 1) * n.per * n.comp, n.per)}

    def two(n, *a, **k): return any(len(x - {None, PENDING}) > 1 for x in n.values(*a, **k).values())
    def stuck(n, *a, **k): return any(PENDING in x for x in n.values(*a, **k).values())


def block(*records, seeds=(), nonce=0, carry=None, below=(), last=None):
    """below names the notarized blocks between the final chain and this block. last stands for the rule that fixes the last block of an epoch, and carry holds its repeats."""
    return dict(records=list(records), seeds=list(seeds), nonce=nonce, carry=carry, below=[H(b) for b in below], last=carry is not None if last is None else last)


def digest(net, x):
    net.met.update(("cover", "head" if "head" in x else "cover proof"))
    low, proof, head = (None if rule in net.drop else x.get(k) for rule, k in (("cover", "low"), ("cover proof", "proof"), ("head", "head")))
    return net.memo(x, "digest", lambda: H("window", x["key"], x["party"], x["window"], x["dig"], low, proof, head, x.get("kd")))


class Node(Party):
    def __init__(s, net, name):
        super().__init__(net, name)
        s.disk, s.held = dict(keys={}, rows={}, echoed={}, fetched={}, chain={}, start=0, before=[], certs={}, epoch=0, blocks={}, accepted=set(), closed=set()), {}

    def restart(s, forget=False):
        s.held = {}
        if not s.keeps("stores blocks"):
            s.disk["blocks"] = {}
        if forget:
            s.disk["echoed"] = {}

    @step("dsc", "gamma?", "rule?")
    def take(s, dsc, gamma=None, rule=None):
        g = bound(dsc["form"], dsc["N"]) if s.keeps("bound") or gamma is None else gamma
        s.need(gap=dsc["G"] > 4 * g)
        s.disk["keys"][H(dsc)] = dsc | dict(gamma=g, T=dsc["N"] - (dsc["N"] - 1) // 3, rule=dsc["rule"] if s.keeps("one rule") or rule is None else rule)
        return True

    @step("rows")
    def test(s, rows):
        at = rows["key"], rows["party"], rows["window"]
        if at in s.disk["echoed"] or not s.net.test(s.name, rows):
            raise Refused("base")
        s.disk["echoed"][at] = rows
        return True

    @step("rows")
    def deliver(s, rows): s.disk["rows"].setdefault((rows["key"], rows["party"], rows["window"]), rows)

    @step("at", "block", "epoch?")
    def start(s, at, block, epoch=0):
        """A start on trust from the last block of an epoch."""
        s.disk |= dict(start=at + 1, chain={}, epoch=epoch + 1, before=block["carry"] or [] if s.keeps("takes repeats") else [])

    @step("at", "block", "kind")
    def see(s, at, block, kind):
        s.need(final=kind == "final")
        if at != s.disk["start"] + len(s.disk["chain"]):
            raise Refused("base")
        s.disk["chain"][at] = block

    def good(s, x):
        """Delivered rows that the base lets serve votes."""
        return x is not None and ("head" in x or s.net.verify(x["key"], x["party"], x["window"], s.disk["keys"][x["key"]]["final"][x["party"]], x))

    def find(s, g): return s.disk["fetched"].get(g) or next((x for d in (s.disk["rows"], s.disk["echoed"], s.held) for x in d.values() if digest(s.net, x) == g), None)

    def anchor(s, key, w, pick=None):
        all_ = [r for r in s.disk["before"] + [r for b in s.disk["chain"].values() for r in b["records"]] if (r["key"] == key or not s.keeps("own key")) and r["window"] == w]
        return (all_[0] if s.keeps("first") or pick is None else all_[pick]) if all_ else None

    def under(s, below, rule): return [*s.disk["chain"].values(), *[s.disk["blocks"][g] for g in below if g in s.disk["blocks"] and s.keeps(rule)]]

    def records(s, below, rule):
        """Records below a block, oldest first, back to the last block of the epoch before."""
        out = s.disk["before"]
        for b in s.under(below, rule):
            out = list(b["carry"] or []) if b["last"] else out + b["records"]
        return out

    def gone(s, r, epoch): return r["window"] == 0 and r["key"] in s.disk["keys"] and epoch > s.disk["keys"][r["key"]]["keep"]

    @step("digest")
    def serve_block(s, digest): return s.disk["blocks"].get(digest) if s.keeps("serve blocks") else None

    @step("digest", "block")
    def fetch_block(s, digest, block):
        s.need(block_digest=H(block) == digest)
        s.disk["blocks"].setdefault(digest, block)

    @step("digest")
    def accept(s, digest): s.disk["accepted"].add(digest)      # a notarization, tested as in the base

    @step("window")
    def close(s, window): s.disk["closed"].add(window)      # on a finalization, as in the base

    @step("key", "window", "rows?", "below?")
    def propose(s, key, window, rows=(), below=()):
        k = s.disk["keys"][key]
        s.disk["blocks"] |= {H(b): b for b in below}
        have = {i: x for i in range(k["N"]) for x in [s.disk["rows"].get((key, i, window))] if s.good(x)}
        if not s.keeps("leader rows"):
            have |= {x["party"]: x for x in rows if s.net.test(s.name, x)}
        S, m = sorted(have)[:k["T"]], (4 if s.keeps("leader margin") else 2) * k["gamma"]
        low = np.array([sums(k["form"], k["N"], S, [have[i] for i in S], j) for j in range(k["comp"])]) % k["G"]
        if len(S) < k["T"] or any((r["key"], r["window"]) == (key, window) for r in s.records([H(b) for b in below], "leader below")) or ((low >= m) & (low < k["G"] - m)).all():
            return block(nonce=s.name, below=below)
        return block(dict(key=key, window=window, parties=tuple(S), digests=tuple(digest(s.net, have[i]) for i in S)), nonce=s.name, below=below)

    @step("block", "rows")
    def vote(s, block, rows):
        s.held |= {H(x): x for x in rows}
        pairs = [(r["key"], r["window"]) for r in block["records"]]
        if s.keeps("again") and H(block) in s.disk["accepted"]:
            return True
        s.need(holds_below=all(g in s.disk["blocks"] for g in block["below"]), after_last=not any(s.disk["blocks"].get(g, block | dict(last=False))["last"] for g in block["below"]))
        ended, epoch = (s.disk["epoch"] + sum(b["last"] for b in s.under(x, "below")) for x in ((), block["below"]))
        if any(r["window"] in s.disk["closed"] or s.gone(r, ended) for r in block["records"]):
            raise Refused("base")
        s.need(kept_after=not any(s.gone(r, epoch) for r in block["records"]))
        old = s.records(block["below"], "below")
        first = {(r["key"], r["window"]): r for r in reversed(old + block["records"]) if not s.gone(r, epoch + 1) and (s.keeps("kept") or r["window"] >= s.disk["keys"][r["key"]]["served"])}
        s.need(second=len(set(pairs)) == len(pairs) and not {(r["key"], r["window"]) for r in old} & set(pairs), last_repeats=block["last"] == (block["carry"] is not None),
               repeats=block["carry"] is None or H(block["carry"]) == H(sorted(first.values(), key=H)))
        for r in block["records"]:
            key, w, S = r["key"], r["window"], r["parties"]
            if key not in s.disk["keys"] or len(r["digests"]) != len(S):
                raise Refused("fields")
            k = s.disk["keys"][key]
            s.need(count=len(S) == k["T"], distinct=rising(S), member=all(0 <= i < k["N"] for i in S))
            for i, g in zip(S, r["digests"]):
                x = s.find(g)
                s.need(holds=x is not None)
                at = (key, i, w) if x is None else (x["key"], x["party"], x["window"])
                s.need(key=at[0] == key, party=at[1] == i, window=at[2] == w, delivered=lambda: at in s.disk["rows"] and digest(s.net, s.disk["rows"][at]) == g)
                if x is not None and "head" in x and not s.keeps("delivered") and not any(s.net.test(s.name, y) for y in [x, *s.held.values()] if digest(s.net, y) == g):
                    raise Refused("own test")      # in place of delivery
                if k["form"] == "split":      # no proof passes on rows that are not in hand
                    final = s.disk["keys"][at[0]]["final"]
                    s.need(proof=lambda: x is not None and s.net.verify(*at, (final[at[1]] if 0 <= at[1] < len(final) else None) if s.keeps("final key") else x["kd"], x))
        for key, view, seed in block["seeds"]:
            if (key, view) not in s.disk["certs"] or s.seed(key, view) != seed:
                raise Refused("base")
        s.disk["blocks"][H(block)] = block
        return True

    @step("key", "window")
    def lacks(s, key, window):
        r = s.anchor(key, window)
        return r and s.keeps("pull") and [(i, g) for i, g in zip(r["parties"], r["digests"]) if s.find(g) is None]

    @step("key", "window", "party", "digest")
    def serve(s, key, window, party, digest): return s.find(digest)

    @step("rows", "key", "window", "party")
    def fetch(s, rows, key, window, party):
        r = s.anchor(key, window)
        if not r or party not in r["parties"]:
            raise Refused("fields")
        g = r["digests"][r["parties"].index(party)]
        s.need(digest=digest(s.net, rows) == g)
        s.disk["fetched"].setdefault(g, rows)
        if not s.keeps("apart"):
            s.disk["rows"][key, party, window] = rows

    def value(s, key, view, signers, tokens, plain=False, window=None, element=None, clear=None, shift=None, record=None):
        k = s.disk["keys"][key]
        form, N, G, g = k["form"], k["N"], k["G"], k["gamma"]
        w, j, slots = place(form, view, k["comp"])
        rows, p = [s.disk["rows"].get((key, i, w)) for i in signers], view - w * s.net.per * k["comp"]
        if len(signers) != k["T"] or not all(0 <= i < N for i in signers) or not rising(signers) or not all(s.good(x) and x["dig"][8 * p:8 * p + 8] == H(key, i, view, t)[:8] for i, x, t in zip(signers, rows, tokens, strict=True)):
            raise Refused("base")
        L = sums(form, N, signers, rows, j)
        low, top = L % G, L // G
        seen = low if s.keeps("each coordinate") else low[:1, :4 if form == "checked" else 2]
        if not (plain or k["rule"] == "plain" or (((seen >= 2 * g) & (seen < G - 2 * g)).all() if s.keeps("own flag") or clear is None else clear)):
            r = s.anchor(key, w if s.keeps("own window") or window is None else window, record)
            if r is None:
                return PENDING
            base = [s.find(d) if s.keeps("by digest") else s.disk["rows"].get((r["key"], i, r["window"])) for i, d in zip(r["parties"], r["digests"])]
            if any(x is None for x in base):
                return PENDING
            other = sums(form, N, r["parties"], base, j if s.keeps("element") or element is None else element) % G
            top = top + ((2 * (low - other) + G) // (2 * G) if s.keeps("own shift") or shift is None else shift)
        twice = 1 if form == "split" else 2
        return H("seed", key, view, [int(SLOT[c] @ top[a] + twice * sum(int(SLOT[c] @ m[:, 0]) * t[b] for m, t in zip(weights(N, tuple(signers)), tokens))) % P for b, (a, c) in enumerate(slots)])

    @step("key", "view", "signers", "tokens", "window?", "element?", "clear?", "shift?", "record?")
    def read(s, key, view, signers, tokens, **copies):
        out = s.value(key, view, signers, tokens, **copies)
        s.disk["certs"][key, view] = signers, tokens
        return out

    def seed(s, key, view):
        out = s.value(key, view, *s.disk["certs"][key, view])
        s.need(pending=out != PENDING)
        return s.value(key, view, *s.disk["certs"][key, view], plain=True) if out == PENDING else out

    @step("key", "view")
    def finalize(s, key, view):
        seed = s.seed(key, view)
        return seed, s.net.sign(s.net.sk[s.name], "finalize", key, view, seed)


def client(net, key, view, seed, votes): return sum(net.valid(net.vk[i], sig, "finalize", key, view, seed) for i, sig in votes.items() if 0 <= i < net.N) >= net.T
