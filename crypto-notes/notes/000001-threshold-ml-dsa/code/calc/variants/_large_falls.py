"""Holders and coordinator for large_falls_inputs.py: the engine of large_first_inputs.py under the profile of proofs/seed-engine-large-adaptive.md (Tables A and B).
The ring of the test is one element of the check ring as printed, and a pair under (W), (F) and (F'). A ring with wires and no row draws its blind only. All tests of the base stay.
"""
import copy
import sys
from math import isqrt

import _first_engine as FE
import large_first_inputs as LF
from _first_engine import *
from _large_rings import echelon

KINDS, NEW = ("keys", "attempts", "kits"), ("theorem", "way", "keys", "attempts", "kits", "width", "K", "Q1", "Q2", "forms", "basis", "hashed")
BASE = dict(theorem=6, way="link", keys="W", attempts="F", kits="F", width=dict(keys=2, attempts=2, kits=2), K=True, Q1=False, Q2=False, forms="", basis=None, hashed=False, w=1, primes=FIRST["primes"])
PLAIN = dict(BASE, keys="printed", attempts="printed", kits="printed", width=dict(keys=1, attempts=1, kits=1))
POWERS = np.eye(9, dtype=np.uint8)      # a basis of the check field over the field of points
square = lambda x: pow(int(x), (Q - 1) // 2, Q) == 1


def size(m, ff, plain=FE.size):
    plain(m, ff)
    for mod in (LF, sys.modules[__name__]): mod.M, mod.f, mod.D = m, ff, ff + K - 1
FE.size = size


class Frazil(First):
    def __init__(s, ctx, kind, over=None):
        Prog.__init__(s); c = dict(ctx.forms.c, **(over or {}))
        s.c = dict(c, form=c[kind], width=c["width"][kind], order="first" if c[kind] in ("F", "F'") else "printed", K2=False, D=False, result=6)

    def finish(s, on):
        c = s.c; first, behind, keys = c["order"] == "first", c["form"] == "F'", any(pl["name"] == "rho" for pl in s.places)
        end = max([2] + [x["rnd"] for x in s.places if isinstance(x["rnd"], int)])
        for x in s.places + list(s.w.values()): x["rnd"] = {"rho": end + 1, "t": end + 2, "turn": end + 3}.get(x["rnd"], x["rnd"])
        s.read = sorted({x for pl in s.places if pl["name"] == "rho" or pl["name"][0] == "t" for _, x, _ in pl["terms"]}, key=repr)
        s.further, s.rho, n = keys and not behind and c["K"] and M <= 3 * f, end + 1, max(1, c["width"]) if on("blind in the ring of the test") else 1
        rows = {x["ring"] for x in s.places + s.claims + s.ties} | set("E" * bool(s.ties)) | {w["ring"] for w in s.w.values() if len(off(w["ring"], w["dom"], w["single"]))}
        bare = {x: s.w.pop(x) for x in [x for x, w in s.w.items() if w["ring"] not in rows]}
        s.opt["r1"] = end
        Prog.finish(s, lambda rule: not (behind and rule == "r1 formed") and on(rule))
        s.w.update(bare); draw = lambda x, r: s.drawn(x, r, dom="whole", single=not on("packed blind"), n=RINGS[r].e, link=True)
        s.blinds = {"y": {r: [("by", r)] + [s.drawn(("bz", r), r, dom="whole", n=RINGS[r].e, link=True) for _ in range(n - 1)] for r in s.rings}}
        s.blinds["y"].update({r: [draw(("by", r, i), r) for i in range(n)] for r in {w["ring"] for w in bare.values()}})
        if s.further: s.blinds["k"] = {"F": [draw(("bk", i), "F") for i in range(n)] if on("a blind for each list") else s.blinds["y"]["F"]}
        s.deals = [(("pool", r, kind), r, kind, p, RINGS[r].w * -(-k // ((M - f) * RINGS[r].w))) for (r, kind), k in s.pools.items() for p in range(M)]
        s.deals += [(x, w["ring"], "whole" if w["how"] == "chosen" else CODE[w["dom"], w["single"]], w["owner"], w["n"]) for x, w in s.w.items() if w["how"] in ("owned", "chosen", "draft")]
        s.end, ph = end if behind else s.r0, [x for x in s.phases if x != "notes" or not first]
        ph[ph.index(s.end) + 1:ph.index(s.end) + 1] = ["notes", "echo n", "list"] * first
        ph[ph.index(end) + 1:ph.index(end) + 1] = ["note k", "echo k", "list k"] * s.further
        s.phases = ph
        return s


def weigh(pr, on, r, names, g):
    """The weights of a test, one list for each element of its ring. They are public."""
    B, R, ns, out = BIG[r], RINGS[r], [pr.w[x]["n"] for x in names], []
    at = np.concatenate([np.arange(n) for n in ns]); head = np.arange(len(at)) - at
    for i in range(max(1, pr.c["width"])):
        a = B.rnd((len(at),), "form", r, i, g) if pr.c["width"] else B.up(R.rnd((len(at), R.w), "form", r, i, g))
        if pr.c["basis"] is not None and r == "E" and not (pr.ties and on("layouts with no tie")):
            run = np.repeat(np.array(ns) == 9, ns); a[run] = B.lm(a[head[run]], np.array(pr.c["basis"], np.uint8)[at[run]])
        if not on("a weight for each coordinate"): a = a[head]
        if not on("all coordinates"): a[at > 0] = 0
        out.append(a)
    return out


def spans(basis):
    rows = np.array([KK.bits(KK.sl(u, np.array(x, np.uint8))).ravel() for x in basis for u in np.eye(8, dtype=np.int64)])
    return len(echelon(rows, 2, range(72))[1]) == 72


class Signer(Keeper):
    skip = False

    @step("c")
    def profile(s, c):
        if not s.keeps("own rows only") and not s.corrupt: raise Refused("all rows")      # no profile meets the rows of all forms
        link = c["way"] == "link"
        s.need(F_with_no_tie=not link or c["keys"] != "F", K_named=not link or c["keys"] == "F'" or c["K"], forms_of_other_kinds=all(c[k] in ("printed", "W", "F") for k in KINDS[1:]),
               size_of_the_test=all(c["width"][k] == (1 if c[k] == "printed" else 2) for k in KINDS), no_form_b_or_c=not c["forms"], fresh_notes_for_9=not c["hashed"] or (c["theorem"] == 6 or not link) and not c["Q1"],
               basis_of_the_test=c["basis"] is None or len(c["basis"]) == 9 and spans(c["basis"]),
               factors_are_prime=all(t % d for t in c["primes"] for d in range(2, isqrt(t) + 1)), no_other_factor=FE.rest(ORDER, c["primes"]) == 1, w_is_not_zero=c["w"] is not None,
               order_of_w=all((x != KK.one).any() for x in powers(c["w"])([ORDER // t for t in c["primes"]])))
        kid = H("kid", {k: v for k, v in c.items() if k not in NEW or s.on("fields in the name")})
        forms = Forms(c["forms"]); forms.c = c; s.store["profiles"][kid] = dict(forms=forms, rules=set(RULES))
        return kid

    def need(s, **tests):
        if s.skip: tests.pop("pass_before_the_coin", None)
        super().need(**tests)

    @step("kid", "salts", "body")
    def request(s, kid, salts, body):
        if kid not in s.store["profiles"]: raise Refused("held")
        c = s.store["profiles"][kid]["forms"].c
        s.need(no_field_from_a_request=not body["args"].get("over"), way_to_the_key=body["rule"] != "keys" or c["way"] == "link")
        out = Keeper.request.__wrapped__(s, kid=kid, salts=salts, body=body); b = s.mem["batches"][H("name", kid, salts, body)]
        if not s.on("a note drawn in its act"): b["ahead"] = [s.fresh(64), s.fresh(64)]
        return out

    def note(s, b, test):
        c = b["pr"].c; x = b["ahead"].pop() if "ahead" in b else s.fresh(64)
        if not s.on("bytes of its own for each note"): x = b.setdefault("bytes", x)
        if not s.on("length of a note"): x = bytes([x[0] % 4]) + bytes(63)      # two fresh bits
        b["sent"] = H(test if s.on("a label for each test") else "note", x[:32], b["rid"], s.j) if c["hashed"] else x[:64 if c["Q1"] else 32]
        return dict(note=b["sent"])

    def words(s, b, use, j, v): return [] if b["pr"].c["form"] == "F" and use in ("echo n", "echo 2") else super().words(b, use, j, v)

    def lists(s, b, which, g=None):
        g, out = g or b["g"], {}
        for r, blinds in b["pr"].blinds[which].items():
            B, (xs, names, up) = BIG[r], s.tested(b, which, r); ys = [B.sum(B.lm(B.up(xs), a)) for a in weigh(b["pr"], s.on, r, names + up, g)]
            out[r] = np.concatenate([B.bits(B.add(y, B.pack(b["pt"][blinds[i]])) if i < len(blinds) else y) for i, y in enumerate(ys)])
        b["lists"][which] = g, out
        return dict(macs=s.macs(dict(b, g=g), "list " + which, list(out.values())), pts=out)

    def send(s, b, rnd):
        if rnd == b["pr"].rho and "bit" in b["view"]: s.need(bit_before_rho=square(b["view"]["bit"][0]))
        return super().send(b, rnd)

    def take(s, b, ph, mac, pub, slices, priv):
        if ph in ("notes", "note k") and not all(len(x) == (64 if b["pr"].c["Q1"] else 32) for x in pub.get("notes", ())): raise Refused("fields")
        s.skip = ph == "list" and mac is None and not b["pr"].ties
        if s.skip: s.need(pass_before_the_first_level=False)
        return super().take(b, ph, mac, pub, slices, priv)

    def check(s, b, done, nxt):
        if nxt in ("notes", "note k"): b["gs"][done] = b["g"]; return s.note(b, nxt)
        out = super().check(b, done, nxt)
        return dict(out, **s.lists(b, "y")) if nxt == "form" and b["pr"].c["order"] == "first" and not s.on("y listed once") else out

    def restart(s, copy_=None): s.mem = dict(salt=None, batches={}, wires={}, addr={}) if s.keeps("no batch comes back") or copy_ is None else copy_

    @step("g", "c")
    def release(s, g, c):
        """A stand-in for a signature: the points of mu + c s, once for a batch that the party has passed."""
        if (g, ("mu", 0)) not in s.mem["wires"]: raise Refused("held")
        recs = [s.mem["wires"].pop((g, ("mu", i))) for i in range(2)]
        return np.array([(x["pt"][0, 0] + c * s.store["lasting"][x["kid"], ("s", i)]["pt"][0, 0]) % Q for i, x in enumerate(recs)])


class Holders(Group):
    def __init__(s, net, c=BASE, m=7, bad=(), other=None):
        """other gives the profile of some parties, if it is not c."""
        size(m, (m - 3) // 2); pair = {(a, x): net.rng.bytes(32) for a in range(M) for x in range(a + 1, M)}
        s.net, s.bad, s.p = net, set(bad), [Signer(net, j, {l: pair[min(j, l), max(j, l)] for l in range(M) if l != j}, j in bad) for j in range(M)]
        s.good, s.mem = [j for j in range(M) if j not in bad], dict(wires={}, addr={})
        for p in s.p: p.peek = lambda v, rid, x: s.p[v].mem["batches"].get(rid, {"pt": {}})["pt"].get(x)
        kids = [p.profile(c=(other or {}).get(p.j, c)) for p in s.p]
        if None in kids: raise Over
        FA.gpow, s.kid = powers(c["w"]), kids[0]
        s.forms = s.p[0].store["profiles"][s.kid]["forms"]
        s.key, s.small = net.rng.integers(-4, 5, (2, K)) % Q, net.rng.integers(1, P, K)      # a dealt key modulo q, and one modulo p for the product
        for x, r, v in ((("s", 0), "F", s.key[0]), (("s", 1), "F", s.key[1]), ("small", "P", s.small)):
            pts = G(r).poly(v[None], net.rng.integers(0, RINGS[r].mod, (1, f)))
            for p, kid in zip(s.p, kids): p.store["lasting"][kid, x] = dict(pt=pts[:, p.j])
LF.Group = Holders


@rule
def attempts(ctx, over=None):
    """An attempt in small: a gate on bits, a nonce times the lasting key modulo p, two masks modulo q with no row, and a coin."""
    p = Frazil(ctx, "attempts", over)
    for x in (p.keep("z", "E", 2, [(None, p.drawn("a", "E"), p.drawn("b", "E"))]), "a", "b"): p.out(x)
    for x in (p.keep("u", "P", 2, [(None, p.drawn("x", "P"), p.wire("small", "P", "lasting", rnd=0))]), "x"): p.out(x)
    for i in range(2): p.out(p.drawn(("mu", i), "F"))
    p.out(p.drawn(("kappa", 0), "E", dom="whole", single=True, n=9))
    if p.c["Q2"]: p.out(p.drawn(("kappa", 1), "E", dom="whole", single=True, n=9) if ctx.keeps("two wires for the coin") else p.wire(("kappa", 1), "E", "sum", parts=[(1, ("kappa", 0))], dom="whole", single=True, n=9))
    return p


@rule
def copies(ctx, n=2):
    """A kit in small: slot 0 of n packed wires is kept on single wires."""
    p = Frazil(ctx, "kits")
    for b in range(n): p.out(p.keep1(("z", b), 2, [([1, 0], p.drawn(("x", b), "F"), None)])); p.out(("x", b))
    return p


@rule
def squares(ctx):
    """Four products modulo q, kept by elements on packed wires."""
    p = Frazil(ctx, "kits")
    for i in range(4): x = p.drawn(("x", i), "F"); p.out(p.keep(("z", i), "F", 2, [(None, x, x)])); p.out(x)
    return p


@rule
def inputs(ctx):
    """A late input of party 3, form (b)."""
    p = Frazil(ctx, "kits"); p.out(p.late("la", "F", 2, 3, lambda env: np.array([5, 6]))); p.keep("z", "F", 2, [(None, p.drawn("a", "F"), p.drawn("b", "F"))])
    return p


@rule
def keys(ctx, n=3, packed=False, tie=False, test=False, turns=0, over=None):
    """Key generation in small: rho is a residue and t has one row on n residues. A turn is a copy of a residue.
    The key test asks that the first residue is a square modulo q. It opens this residue times a kept square, which shows one bit."""
    p = Frazil(ctx, "keys", over); every = tuple(range(M)); s = [p.drawn(("s", i), "F", single=not packed) for i in range(n)]
    p.out(p.keep1("z", 2, [([1, 0], s[0], s[1])]))
    if tie: lines(p, 3, "F")
    if test: v = p.drawn("v", "F", single=True); p.keep1("u", 2, [([1, 0], v, v)]); p.open("bit", "F", 3, [([1, 0], s[0], "u")], panel=every)
    p.open("rho", "F", "rho", [([1, 0], p.drawn("r", "F", single=not packed), None)], panel=every)
    p.open(("t", 0), "F", "t", [(A(0, i), x, None) for i, x in enumerate(s)], panel=every)
    for i in range(turns): p.out(p.keep1(("copy", i), 2 if p.c["form"] == "F'" and ctx.keeps("turns before the notes") else "turn", [([1, 0], s[i % n], None)]))
    for x in s + ["r"]: p.out(x)
    return p
