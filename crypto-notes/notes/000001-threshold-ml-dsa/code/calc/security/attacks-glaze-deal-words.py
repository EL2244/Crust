"""Words of a deal of Glaze that come again or from another party (sections 5 and 11 of specs/glaze.md), on the parties of variants/glaze_deal_inputs.py.

Run: python3 attacks-glaze-deal-words.py   (seconds)
Dealer, hosts and seals are those of that toy, with its ideal KEM, signatures, key check and pools. Two rules get names here. By "inner string" a
holder reads the string from inside the seal, and else from a word that the dealer has signed. By "receiver" the word that carries a seal is tagged
under the link of one host and names the holder, and else the dealer signs digest and seal alone. By "string key" the string names the public key
of the entry, and by "own number" it names this holder at the number of the entry. Deals are at 3 of 4 and 3 of 5, shares are linear forms over
a small field, and no dealer falls.
"""
import importlib
import sys
from functools import partial as P
from pathlib import Path

import numpy  # noqa: F401 (the modules of ../variants need it)

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_glaze_deal_parties")).items() if not k.startswith("_")})


class Taker(Host):
    def take(s, dealer, tag, digest, holder, box, string=None, sig=None):
        n, link = s.net, s.net.link(dealer, s.name)
        sent = tag == H(link, handed(n, dealer, s.name, digest, holder, box)) if n.keeps("receiver") else n.valid(dealer, tag, digest, box)
        if not sent or string and not n.valid(dealer, sig, string):
            return None
        more = dict(string=string) if string else {}
        return super().take(dealer=dealer, tag=H(link, handed(n, dealer, s.name, digest, holder, box, string)), digest=digest, holder=holder, box=box, **more)


class Sender(Dealer):
    def carry(s, i, box):
        host, word = super().carry(i, box)
        return host, word if s.net.keeps("receiver") else dict(word, tag=s.net.sign(s.sk, word["digest"], box))


class Scene:
    """T of N with the honest holders first and so many cheaters."""

    def __init__(c, n, form="listed", T=3, N=4, cheats=2):
        c.n, c.T, c.keys, c.good = n, T, n.pair("sig"), N - cheats
        c.hosts = [Taker(n, "h%d" % i, form, "sig", corrupt=i >= c.good) for i in range(N)]
        c.h = c.hosts[0]
        c.v = next(iter(c.h.holders))

    def deal(c, hosts=None, change=lambda h, r, said: r, times=(10, 20)):
        """Steps 1 and 2. Gives the words of step 3."""
        c.D, said = Sender(c.n, hosts or c.hosts, c.T, keys=c.keys, times=times), {}
        for name, ask in c.D.deal().items():
            h = c.D.hosts[name]
            h.listed[c.keys[1]] = tuple(h.holders)
            said[name] = h.reserve(**ask)
            c.D.stored(host=name, **change(h, said[name], said))
        return c.D.go()

    def hand(c, out, **more):
        for (i, S), (h, word) in out.items():
            if r := c.D.hosts[h].take(**word, **(more if h == c.h.name else {})):
                c.D.kept(number=i, set=S, conf=r)

    def held(c, h): return {k[1:] for k, e in h.disk["entries"].items() if k[0] == c.D.own and e["share"] == c.D.true[k[1:]]["share"]}
    def lost(c): return any((i, S) not in c.held(c.hosts[i]) for i, S in c.D.true if i < c.good)


def earlier(n, form):
    """The network brings the signed string of an earlier deal, in which the first holder sat among friends. Its application approves for that list."""
    c = Scene(n, form)
    c.hand(c.deal([c.h] + [Taker(n, "f%d" % i, form, "sig") for i in range(3)]))
    old = c.D.string
    c.hand(c.deal(), string=old, sig=n.sign(c.D.sk, old))
    name, S = (c.D.g, c.D.name, old["holders"]), (0, 2, 3)
    c.h.approve(name, "m")
    parts = c.h.answers(c.D.g, S, "m") | {e["number"]: respond(n, e["number"], S, e, H("known", e["number"]), "m") for e in n.opened() if (e["pk"], e["set"]) == (c.D.pk, S)}
    return parts.keys() == set(S) and sum((p["z"] - p["y"] for p in parts.values()), Lin()) == c.D.key * point("m") and (c.D.own, "m") not in n.words


def borrowed(n):
    """A cheater signs the key of the first holder as its own, and passes its entries on to that holder before the true ones arrive."""
    c = Scene(n, "signed")
    x = c.hosts[3]
    v, own = next(iter(x.holders.items()))
    sign = lambda ek: {v: (ek, n.sign(own.sk, signed(n, c.D.name, c.D.digest, ek)))}
    out = c.deal(change=lambda h, r, said: dict(r, keys=sign(said["h0"]["keys"][c.v][0])) if h is x else r)
    [c.h.take(**dict(word, holder=c.v)) for (i, S), (h, word) in out.items() if h == x.name]
    c.hand(out), c.hand(c.D.again())
    return c.lost()


def back(n, form, now, whole=True):
    """The host drops the key, and the network repeats the words of step 3."""
    c = Scene(n, form)
    out = c.deal()
    c.hand({k: w for k, w in out.items() if whole or k != (0, (0, 1, 2))})
    c.h.drop(c.D.own)
    n.now = now
    c.h.tick(), c.hand(out)
    return bool(c.held(c.h))


def chosen(n, by, again):
    """The adversary wants three bits of the public key to be zero. With again the application deals anew if no listed set serves after the second time."""
    c = Scene(n, N=4, cheats=2) if by == "holders" else Scene(n, N=5, cheats=0)
    while True:
        out = c.deal(times=(n.now + 10, n.now + 20))
        wanted = c.D.pk[0] < 32
        c.hand({k: w for k, w in out.items() if wanted or by == "holders" or k[0] < 2})
        n.now += 30
        [h.tick() for h in c.hosts], c.hand(out)
        serves = lambda i, S: (i, S) in c.held(c.hosts[i]) and (wanted or i < c.good)
        if not again or any(all(serves(i, S) for i in S) for S in c.D.sets):
            return wanted
        [h.drop(c.D.own) or (h.disk["res"].clear() if h.corrupt else h.tick()) for h in c.hosts]


fails = []


def line(text, plays, drop, wanted):
    got = sum(bool(p(make(i, drop))) for i, p in enumerate(plays))
    ok = wanted(got)
    print(("ok   " if ok else "FAIL ") + f"{text}: {got} of {len(plays)}")
    ok or fails.append(text)


less = lambda drop: "without " + " and ".join(drop) if drop else "under all rules"
forms, all_, none = ("listed", "signed"), lambda k: (lambda got: got == k), lambda got: got == 0
for drop in (("inner string", "string key"), ("inner string",), ("string key",), ()):
    line(f"the string of an earlier deal gives a signature on an approval for its list, {less(drop)}", [P(earlier, form=f) for f in forms], drop, all_(2) if len(drop) == 2 else none)
for drop in (("own number", "receiver"), ("own number",), ("receiver",), ()):
    line(f"a key that a cheater signs as its own loses the holder, {less(drop)}", [borrowed], drop, all_(1) if len(drop) == 2 else none)
line("under all rules a repeated word brings a dropped key back, under listed keys or a signed key that is still kept", [P(back, form="listed", now=5), P(back, form="signed", now=5, whole=False)], (), all_(2))
line("the same after the second time, or once the signed key is erased", [P(back, form=f, now=30, whole=False) for f in forms] + [P(back, form="signed", now=5)], (), none)
for by in ("holders", "network"):
    line(f"the application deals again, with three bits of the key chosen by the {by}", [P(chosen, by=by, again=True)] * 40, (), all_(40))
    line("the application keeps its first key", [P(chosen, by=by, again=False)] * 40, (), lambda got: got < 12)
sys.exit(bool(fails))
