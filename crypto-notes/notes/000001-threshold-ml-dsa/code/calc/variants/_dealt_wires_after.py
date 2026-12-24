"""The steps after the message in seed_dealt_wires.py: Top, a stand-in for the low part, tags, and the three rounds of step 8. All preparers sign.
The top is one block with one run of openers. The low part has T blocks, which the T runs of T // 2 + 1 signers open, so that any two signers share one.
An attempt has left ready once it holds a text, its low part is spent for good once it is formed, and its blind counts as erased once the list under it is formed."""
import functools

import numpy as np

from _dealt_wires_party import shaped
from _dealt_wires_signer import Signer, inside
from _inputs_kit import H, Refused, step


def turn(n):
    """Step n of an attempt, once, and only after the steps before it. A refusal closes the attempt."""
    def mark(f):
        @functools.wraps(f)
        def run(s, name, **msg):
            at = s.tries.get(name)
            if at is None:
                raise Refused("closed")
            try:
                s.must("a step left out", lambda: at["step"] >= n)
                s.need(**{"each step once": at["step"] == n})
                at["step"] = max(at["step"], n + 1)
                return f(s, at, **msg)
            except Refused:
                del s.tries[name]
                raise
        return run
    return mark


class Full(Signer):
    def layer(s, who, shape, mod, *label): return s.pad(who, shape, mod, "layer", *label)
    def macs(s, *label): return s.toward("layer", *label)
    def hold(s, got, *label): return sorted(got) == s.others and all(got[l] == s.mac(l, s.j, "layer", *[x(l) if callable(x) else x for x in label]) for l in s.others)
    def opens(s): return s.use if s.form("no opening at fill") else s.one

    def run_of(s, i): return s.panel(i, s.M // 2 + 1)
    def places(s, i): return range(sum(s.pro["low"][:i]), sum(s.pro["low"][:i + 1]))
    def challenge(s, text, W): return s.E.rnd((sum(s.pro["low"]), 1), H("c", text, W))

    def part(s, psi, d):
        """The padded terms of this signer on the blocks of the low part that it opens."""
        out = 0 * psi
        for i in s.all:
            if s.j in (who := s.run_of(i)):
                at = list(s.places(i))
                out[at] = (s.E.mul(s.E.over(s.j, who), psi[at]) + s.layer(who, (len(at), 5), 2, "low", d, i)) % 2
        return out

    def bare(s, tag, R, scale, shown, mine, macs, *label, whole=False):
        """The tests on bare points. Round two asks for a MAC on each other list, and round three for a MAC of each other signer."""
        s.must("form of points", lambda: all(shaped(x, mine.shape, R.mod) for x in shown.values()))
        s.need(**{"T lists: " + tag: sorted(shown) == list(s.all), "own point: " + tag: lambda: H(shown.get(s.j)) == H(mine),
                  "MACs: " + tag: lambda: all(macs.get(l) == s.mac(l, s.j, "layer", *label, shown.get(l)) for l in (s.all if whole else shown) if l != s.j)})
        ok, v = R.deg(shown, s.f, scale)
        s.need(**{"degree: " + tag: ok})
        return v

    @step("name", "text")
    @turn(0)
    def top(s, at, text):
        s.need(ready="text" not in at)
        d = at["d"] = H("d1", at["g"], at["a"], text)
        at["text"] = text
        if not s.ring:
            L = s.E.over(s.j, s.all)
            tags = {v: (s.E.sl(L, at["zeta"][v]) + s.layer(s.all, (5, s.E.d), 2, "tag", d, v)) % 2 for v in s.all}
            at["mine"] = tags.pop(s.j)
            return {"top": (s.E.mul(L, at["W"]) @ s.E.OUT + s.layer(s.all, (4, s.N, 3), 2, "top", d)) * s.opens() % 2, "tags": tags}
        if s.j not in s.openers:
            return {}
        R, L = s.R, s.R.over(s.j, s.openers)
        t = sum(a * (R.mul(L, rho) @ R.OUT) for a, rho, _ in at["fac"]) + 8 * (R.mul(L, at["top"]) @ R.OUT) + s.dither(at["varpi"], at["rid"], at["a"], s.j)
        return {"top": (t + s.layer(s.openers, (s.N, 3), 16, "top", d)) * s.opens() % 16}

    @step("name", "top", "tag")
    @turn(1)
    def tagged(s, at, top, tag):
        s.must("form", lambda: shaped(top, (4, s.N, 3), 2) and shaped(tag, (5, s.E.d), 2))
        top = top * s.use if s.keeps("told top is zero at fill") else top
        s.need(tag=((tag + at["mine"] + at["tag"] + s.E.lm(s.store["own"], s.pack(top @ s.E.IN % 2), 0)) % 2 == 0).all())
        at["true"] = sum(top[i] << i for i in range(4))
        return True

    @step("name", "top")
    @turn(1)
    def low(s, at, top):
        s.need(mark="psi" not in at)
        s.spent.add((at["rid"], at["a"]))
        s.must("form", lambda: shaped(top, (s.N, 3), 16))
        at["W"] = (top + sum(c for _, _, c in at["fac"])) * (s.use if s.form("told top is zero at fill") else s.one) % 16
        at["d"] = H("d", at["d"], top)
        at["psi"] = (at["low"] + s.challenge(at["text"], at["W"]) * s.store["key"]) % 2
        return {"low": s.part(at["psi"], at["d"])}

    @step("name", "low")
    @turn(2)
    def one_(s, at, low):
        s.must("form", lambda: shaped(low, at["psi"].shape, 2))
        at["told"], at["d"] = low, H("d", at["d"], low)
        return {"macs": s.macs("one", at["d"])}

    @step("name", "macs")
    @turn(3)
    def two(s, at, macs):
        s.need(**{"MACs: round one": s.hold(macs, "one", at["d"])})
        p = at["p2"] = s.E.sl((at["psi"] + at["told"]) % 2, s.E.rnd((len(at["psi"]), 5, s.E.d), at["d"], "chi'")).sum(0) % 2
        return {"point": p, "macs": s.macs("two", at["d"], p)}

    def trace(s, at):
        R = s.R
        chi = R.rnd((s.N, 3, 5, R.d), at["d"] if s.form("weights read the digest") else at["rid"], "chi")
        mix = lambda a, w: np.einsum("isxt,is,isp->pxt", chi, a, R.mul(R.theta, w[:, None]))
        return chi, (at["b"] + sum(mix(a, rho) for a, rho, _ in at["fac"]) + mix(8 * s.use, at["top"])) % 16

    @step("name", "points", "macs")
    @turn(4)
    def three(s, at, points, macs):
        v = s.bare("round two", s.E, s.E.sl, points, at["p2"], macs, "two", at["d"])
        s.need(**{"zero: round two": not v.any(), "window": inside(at["told"]), "blind is erased": "p3" not in at})
        at["chi"], at["p3"] = s.trace(at)
        return {"point": at["p3"], "varpi": at["varpi"], "macs": s.macs("three", at["d"], at["p3"])}

    @step("name", "points", "varpi", "macs")
    @turn(5)
    def done(s, at, points, varpi, macs):
        R, rid, a = s.R, at["rid"], at["a"]
        s.need(one_dither_for_each_opener=sorted(varpi) == s.openers, dithers_of_48_bytes=all(len(x) == 48 for x in varpi.values()),
               hash_of_a_dither=lambda: all(s.bind(x, rid, a, l) == at["notes"][l] for l, x in varpi.items()))
        v = s.bare("round three", R, R.sw, points, at["p3"], macs, "three", at["d"], whole=s.keeps("MACs of all signers: round three"))
        rest = at["W"] - sum(c for _, _, c in at["fac"]) - sum(s.dither(x, rid, a, l) for l, x in varpi.items())
        s.need(trace=(R.T(v) == np.einsum("isxt,is->xt", at["chi"], rest * s.use) % 16).all())
        at["true"] = at["W"]
        return True
