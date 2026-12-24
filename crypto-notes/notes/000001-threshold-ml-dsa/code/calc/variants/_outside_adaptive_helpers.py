"""Helpers for outside_adaptive_inputs.py, and plays on the rules of outside helpers, on the parties of outside_cores_inputs.py.

Three helpers with h = 1 and four holders, of whom three sign and two are corrupt. No helper is corrupt unless said, since one point and an opened value give all points.
"""
import sys
from collections import Counter

import _outside_cores_parties as base
from _outside_cores_parties import *

tally = Counter()


class Met(set):
    """The rules that the code of this file tests. Those of the base have their rows there."""

    def add(s, rule):
        at = sys._getframe(1)
        while at.f_code.co_name in ("keeps", "need", "on"): at = at.f_back
        if at.f_code.co_filename == __file__: super().add(rule)


class Rig(Net):
    def __init__(n, seed=0, drop=()): super().__init__(seed, drop); n.met, n.term = Met(), {}


class Wide(Prof):
    def __init__(p, **d): super().__init__(**d); p.old, p.ring = p.ring, 1 << p.bits


def fits(s, p):
    try: s.need(a_ring_for_the_sum=p.ring > p.n * (8 * p.W - 1)); return True
    except Refused as e: s.net.refused.append((s.name, "take list", e.args[0]))


def pad(net, key, kid, al, vec, kind, shape, a, b, narrow):
    """The stream of the pair (a, b) for one value. narrow is the ring of the static form."""
    lab = ("F", key, "among R", kid, al[0] if on(net, "rid in the label") else 0, al[1] if on(net, "index in the label") else 0, vec if on(net, "vector in the label") else 0, kind, min(a, b), max(a, b))
    return raw(narrow if vec == "m" and not on(net, "pad in the ring") else kind, shape, *lab)
def veil(net, p, al, a, o): return oracle(net, p.ring if on(net, "stream in the ring") else p.old, (5, 256), "m", al, a, o)


class Signer(Holder):
    def take_list(s, p, me): fits(s, p) and super().take_list(p, me)


class Padding(Helper):
    def take_list(s, p, me): fits(s, p) and super().take_list(p, me)

    @step("rid", "plain?", "run?")
    def hand(s, rid, plain=False, run=None):
        b = held(s.pending, rid); r = b["r"]; p, (_, a) = s.profs[r["prof"]]; s.need(form_from_the_profile=not plain, run_of_the_key=run is None)
        out = Helper.hand.__wrapped__(s, rid); rows = out["rows"]
        for A in b["atts"]:
            al, R = A["name"], A["R"]
            if a not in R: continue
            seed = lambda use: plus("b", [s.rs(r, j, "b", 32, label(s.net, al, use)) for j in b["S"]]); o = seed("release")
            bare = dict(V=(rows[al, "V"] + sum(oracle(s.net, "q", (6, 256), "V", al, a, j, s.rs(r, j, "b", 32, label(s.net, al, "subkey"))) for j in b["S"])) % Q, top=rows[al, "top"] ^ oracle(s.net, "n", 6240, "top", al, a, seed("top")),
                        m=(rows[al, "m"] + oracle(s.net, p.ring, (5, 256), "m", al, a, o)) % p.ring, m0=(rows[al, "m0"] + oracle(s.net, "q", 59, "m0", al, a, o)) % Q)
            s.net.term |= {(a, al, v): x for v, x in bare.items()}      # read by judges only
            dict.__setitem__(rows, (al, "m"), (bare["m"] - veil(s.net, p, al, a, o)) % p.ring)
            for vec, kind in (("V", "q"), ("top", "n"), ("m", p.ring), ("m0", "q")):
                for l in set(R) - {a} if not plain and s.keeps("pad on " + vec) | s.corrupt else ():
                    y = pad(s.net, s.layer(r, ("a", l), run), r["kid"], al, vec, kind, rows[al, vec].shape, a, l, p.old)
                    dict.__setitem__(rows, (al, vec), plus(kind, [rows[al, vec], y]) if a < l else less(kind, rows[al, vec], y))
        return out


class Helpers(World):
    def __init__(w, net, M=3, N=4, bad=0, bits=12, told={}, **d):
        d = SMALL | d; w.told = told
        super().__init__(net, helpers={a: Padding(net, ("a", a), a <= bad) for a in range(1, M + 1)}, holders={j: Signer(net, ("j", j), j > N - d["T"] + 1) for j in range(1, N + 1)}, bits=bits, **d)

    def profile(w, take=True, **d):
        p = Wide(helpers=tuple(x.key for x in w.A.values()), holders=tuple(x.key for x in w.J.values()), **d); w.net.profs[p.hash] = p
        for me, x in w.all.items(): x.take_list(p, me)
        return p

    def prepare(w, *a, **k):
        for x in w.A.values(): x.hand = lambda rid, f=type(x).hand, x=x: f(x, rid=rid, **w.told)
        return super().prepare(*a, **k)

    def response(w, al, ps, sd, residue=False):
        B, p = w.att[al], w.p; w.seen = al, ps, sd; mu = sum(B["m"][a] + veil(w.net, p, al, a, o) for a, o in zip(B["R"], sd)) % p.ring
        m0 = sum(B["m0"][a] + oracle(w.net, "q", 59, "m0", al, a, o) for a, o in zip(B["R"], sd)) % Q
        num = ps + B["g"] - mu - 8 * p.W * ((m0[:, None] >> np.arange(22)) & 1).ravel()[:1280].reshape(5, 256)
        return num // 8 - G + p.C0 if (num % 8 == 0).all() else None

    def subkeys(w, al): w.att[al]["sk"] = sk = super().subkeys(al); return sk
    def seeds(w, al, *a, **k): w.att[al]["e"] = e = super().seeds(al, *a, **k); return e

    def opened(w, al, vec, a):
        """The row of helper a less the streams that have opened."""
        B = w.att[al]; i = B["R"].index(a)
        if vec == "V": return (B["V"][a] + sum(oracle(w.net, "q", (6, 256), "V", al, a, j, k[i]) for j, k in B["sk"].items())) % Q
        if vec == "top": return B["om"][a] ^ oracle(w.net, "n", 6240, "top", al, a, B["e"][i])
        return (B["m"][a] + veil(w.net, w.p, al, a, w.seen[2][i])) % w.p.ring if vec == "m" else (B["m0"][a] + oracle(w.net, "q", 59, "m0", al, a, w.seen[2][i])) % Q


def play(f, *a, **k):
    def run(net):
        try: return f(net, *a, **k)
        except Stop: return False
    return run
def signed(net, **par): w = Helpers(net, **par); w.approve(b"x"); must(w.sign(b"x")); return w, w.seen[0]
def each(w, al, test): return all(test(a) for a in w.att[al]["R"])


def apart(net, *vecs, **par):
    """After a signature the rows show the term of each helper."""
    w, al = signed(net, **par)
    return all(each(w, al, lambda a: same(w.opened(al, v, a), net.term[a, al, v])) for v in vecs)
def dealt_run(net):
    """The helpers have stored a run of a corrupt dealer, which nobody has admitted, and the coordinator names it at the hand-off. Table A excludes such a dealer at the take."""
    w = Helpers(net); d = Dealer(net, w.p, True); run = w.dealt(d, admit=False); w.told = dict(run=run); w.approve(b"x"); must(w.sign(b"x")); al = w.seen[0]; a, b = w.att[al]["R"]
    y = pad(net, H("layer", d.kept[("a", a), ("a", b)], w.kid, run, [("a", a), ("a", b)]), w.kid, al, "m", w.p.ring, (5, 256), a, b, w.p.old)
    return same((w.opened(al, "m", a) - y) % w.p.ring, net.term[a, al, "m"])
def two_tops(net, how):
    """Two attempts with one R open their tops, on one nonce in two batches or on two nonces in one batch."""
    w = Helpers(net); w.approve(b"x")
    if how == "nonce": a = w.attempt(); w.begin(a, b"x"); w.end(a); b = w.attempt(w.att[a]["items"][0])
    else:
        a, b = next(x for _ in range(40) for x in combinations(w.batch([[None, None]] * 4), 2) if w.att[x[0]]["R"] == w.att[x[1]]["R"]); w.begin(a, b"x")
    w.begin(b, b"x")
    return each(w, a, lambda l: same(w.opened(a, "top", l) ^ w.opened(b, "top", l), net.term[l, a, "top"] ^ net.term[l, b, "top"]))
def two_vectors(net):
    w, al = signed(net); cut = lambda f: (f("V").ravel()[:59] - f("m0")) % Q
    return each(w, al, lambda a: same(cut(lambda v: w.opened(al, v, a)), cut(lambda v: net.term[a, al, v])))
def sure(places, holds): return places.sum() > 40 and holds[places].all()
def early(net):
    """One helper of R is corrupt. Before any message the sum of the rows, less what the cheater knows, bounds the mask of the other from below."""
    w = Helpers(net, bad=1)
    while 1 not in w.att[al := w.attempt()]["R"]: w.end(al)
    a = max(w.att[al]["R"]); x = (sum(w.att[al]["m"].values()) - net.term[1, al, "m"] + veil(net, w.p, al, 1, w.A[1].kept[al]["o"])) % w.p.ring
    return sure((x >= 4 * w.p.W) & (x < 8 * w.p.W), net.term[a, al, "m"] >= 4 * w.p.W)
def narrow(net):
    """After a signature a small opened row bounds the mask of the lower helper from above."""
    w, al = signed(net); a = min(w.att[al]["R"])
    return sure(w.opened(al, "m", a) < 4 * w.p.W, net.term[a, al, "m"] < 4 * w.p.W)
def wraps(net):
    """The caller names a ring that is too small, and three true releases give no signature."""
    w = Helpers(net, bits=11)
    for i in range(3): w.approve(b"%d" % i); w.sign(b"%d" % i)
    return w.count["rel"] == 3 and not w.count["ok"]


def signs(count, restart=False, **par):
    def run(net):
        w = Helpers(net, **par)
        for i in range(count):
            w.approve(b"m%d" % i); w.sign(b"m%d" % i)
            if restart and i == count // 2: [x.restart() for x in w.all.values()]; w.stock = {}
        tally.update(forms=1, signed=w.count["ok"], attempts=w.count["att"])
        return w.count["ok"] == w.count["stock"] == count and not net.refused
    return run


HONEST = (signs(4), signs(4, restart=True, bad=1, nb=2), signs(2, M=5, h=2, N=6, T=4, nb=3, bits=13))
P, TERM = play, "the term of each helper shows"
TABLE = [
    ("a ring for the sum", "C1, a ring that holds the sum: true releases give no signature", [P(wraps)]),
    ("form from the profile", "C1, no message names the form: all four terms of each helper show", [P(apart, "V", "top", "m", "m0", told=dict(plain=True))]),
    ("run of the key", "C2, keys from the run of the key: the mask of one helper shows, by a stored run of a hostile dealer, whom Table A excludes", [P(dealt_run)]),
    ("pad on V", "C3, a pad on V: " + TERM, [P(apart, "V")]),
    ("pad on top", "C3, a pad on the top: " + TERM, [P(apart, "top")]),
    ("pad on m", "C3, a pad on the masks: " + TERM, [P(apart, "m")]),
    ("pad on m0", "C3, a pad on the joint part: " + TERM, [P(apart, "m0")]),
    ("pad in the ring", "C3, a pad that is uniform in the new ring: the mask of one helper is bounded", [P(narrow)]),
    ("rid in the label", "C3, rid in the label: two attempts on one nonce show the sum of two terms of each helper", [P(two_tops, "nonce")]),
    ("index in the label", "C3, the index in the label: the same for two attempts of one batch", [P(two_tops, "batch")]),
    ("vector in the label", "C3, the vector in the label: the same for two values of one attempt", [P(two_vectors)]),
    ("stream in the ring", "C4, a stream that is uniform in the new ring: the mask of an honest helper is bounded before any message", [P(early)]),
]
IDLE = []
