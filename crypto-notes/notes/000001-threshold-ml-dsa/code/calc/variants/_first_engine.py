"""Holders and coordinator for large_first_inputs.py: the engine of large_forms_inputs.py in the orders of proofs/large-others-adaptive.md (Tables A and B), with falls.
The ring of the test is a pair of elements of the check ring. The three steps of the further test take rounds of their own. All tests of the base stay, but a run that drops the rule on late slices takes such a slice before the other tests on slices see it, unless the field base of its net is set.
"""
import sys
from math import gcd, isqrt

import _forms_hub as FH
import _forms_parties as FA
import _forms_program as FP
import _forms_rules as FR
from _forms_rules import *
from _inputs_kit import Net
from _large_rings import Ring

FIRST = dict(signer="Yedoma", result=6, order="first", K=False, K2=False, D=False, w=1, primes=(3, 5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737))
def powers(w, plain=FA.gpow): return lambda ns: plain([x * w % ORDER for x in ns]) if w is not None else np.array([KK.one * (x == 0) for x in ns], np.uint8)      # the link takes GEN to the power w, or zero
def rest(n, ps): return reduce(lambda m, t: m // gcd(m, t ** 72), ps, n)
PRINTED = dict(FIRST, order="printed", K=True, D=True)
RESULTS = (("Serac", 5), ("Yedoma", 6), ("Yedoma", 8), ("Serac", 7), ("Yedoma", 7))
MINE = set()      # the rules that a Rig records


def size(m, ff):
    for mod in (FP, FA, FH, FR, sys.modules[__name__], sys.modules["__main__"]): mod.M, mod.f, mod.D = m, ff, ff + K - 1
    system.cache_clear(); off.cache_clear(); over.cache_clear(); MEMO.clear()


class Only(set):
    def add(s, x): x in MINE and super().add(x)


class Rig(Net):
    def __init__(n, *a): super().__init__(*a); n.met, n.early, n.base = Only(), "list", False


class Own(bytes):
    """A lasting own key, with the fields that its label names."""


def rnd(s, shape, *label, plain=Ring.rnd):
    if isinstance(label[0], Own): label = (bytes(label[0]), "own", label[2] * label[0].rid, label[3] * label[0].owner) + label[4:]
    return plain(s, shape, *label)
Ring.rnd = rnd


class Forms(set):
    """The forms of a profile, with its other fields."""


class First(Prog):
    def __init__(s, ctx): super().__init__(); s.c = ctx.forms.c
    def wire(s, name, ring, how, rnd=1, turn=None, **a): return super().wire(name, ring, how, rnd, turn=tuple(range(f)) if turn is None else turn, **a)

    def keep1(s, name, rnd, terms):
        """A place that all M keep by values under a single mask modulo q."""
        s.wire(name, "F", "kept", rnd, single=True, last=False, at=s.take("F", "single whole"))
        return s.place("keep", name, "F", rnd, terms=terms, const=0, panel=tuple(range(M)), one=True)

    def finish(s, on):
        first, keys = s.c["order"] == "first", any(pl["name"] == "rho" for pl in s.places)
        s.end = max([2] + [x["rnd"] for x in s.places if isinstance(x["rnd"], int)])
        for x in s.places + list(s.w.values()): x["rnd"] = {"rho": s.end + 1, "t": s.end + 2}.get(x["rnd"], x["rnd"])
        s.read = sorted({x for pl in s.places if pl["name"] == "rho" or pl["name"][0] == "t" for _, x, _ in pl["terms"]}, key=repr)
        s.further, wide = keys and not first and s.c["K"] and (M <= 3 * f or s.c["K2"]), on("blind in the ring of the test")
        s.blinds = {"y": {r: [("by", r), s.drawn(("bz", r), r, dom="whole", n=RINGS[r].e, link=True)] for r in {w["ring"] for w in s.w.values()} | set("E" * bool(s.ties))}}
        if s.further:
            s.blinds["k"] = {"F": [s.drawn(("bk", i), "F", dom="whole", single=not on("packed blind"), n=3, link=True) for i in range((1 + wide) * on("blind of the further test"))]}
        s.opt["r1"] = s.end
        super().finish(lambda rule: not (first and rule == "r1 formed") and on(rule))
        at, rest = s.phases.index(s.end) + 1, [x for x in s.phases if x != "notes" or not first]
        s.phases = rest[:at] + ["notes", "echo n", "list"] * first + ["note k", "echo k", "list k"] * s.further + rest[at:]
        return s


def table(s, pr, ctx, base=FA.table_b):
    base(s, pr, ctx); first = pr.c["order"] == "first"
    if pr.ties and (pr.end if first else pr.r0) < pr.r1 + 4 and not s.keeps("link outside the program") and not s.corrupt: raise Refused("rounds of the link")      # the test of the base
    s.need(tie_in_key_generation=not first or not pr.read or pr.ties)
    s.need(single_wires=first or pr.c["result"] == 7 or all(pr.w[x]["single"] for x in pr.read), slices_by_r0=not first or not any(pr.sliced(r) for r in range(pr.end + 1, pr.r0 + 1)))
    s.asked = True
FA.table_b = table


class Keeper(Holder):
    asked, lasting = False, None

    @step("kid", "c")
    def profile(s, kid, c):
        first = c["order"] == "first"
        for signer, result in [(c["signer"], c["result"])] if s.keeps("own rows only") or s.corrupt else RESULTS:      # row A2, for its own signer and result or for all
            some = result == 7
            if some and (first or c["K"] or c["D"]) and not s.corrupt: raise Refused("order for Corollary 7")
            s.need(K_named=first or some or c["K"], D_named=first or some or c["D"] or signer == "Serac", further_test_for_8=first or result != 8 or c["K2"])
        s.need(factors_are_prime=all(t % d for t in c["primes"] for d in range(2, isqrt(t) + 1)), no_other_factor=rest(ORDER, c["primes"]) == 1, w_is_not_zero=c["w"] is not None,
               order_of_w=all((x != KK.one).any() for x in powers(c["w"])([ORDER // t for t in c["primes"]])))
        forms = Forms("abcef"); forms.c = c; s.store["profiles"][kid] = dict(forms=forms, rules=set(RULES))
        return True

    def fresh(s, size=32):
        own, s.asked = s.asked and s.lasting, False
        if not own: return super().fresh(size)
        own = Own(own); own.rid, own.owner = s.on("rid in an own label"), s.on("owner in an own label")
        return own

    @step("kid", "salts", "body")
    def request(s, kid, salts, body):
        out = Holder.request.__wrapped__(s, kid=kid, salts=salts, body=body); b = s.mem["batches"][H("name", kid, salts, body)]; b["gs"], b["lists"] = {}, {}
        if b["pr"].further and not s.on("note after the slices"): out["early"] = b["early"] = s.fresh()
        return out

    def coef(s, b, c, r): return c(b["view"]) % RINGS[r].mod if callable(c) else super().coef(b, c, r)
    def pads(s, b, r, shape, name, panel=None): return super().pads(dict(b, g=b.get("now", b["g"])), r, shape, name, panel or range(M))

    def term(s, b, pl): return (super().term(b, pl) + [0, int(G("F").L[1, s.j, 0]) * int(b["draft"][pl["name"]][0, 0])]) % Q if pl.get("one") else super().term(b, pl)

    def rows(s, b):
        rows, wrows = super().rows(b); checked = [pl for pl in b["pr"].places if pl["ring"] == "F" and (pl["kind"] == "keep" or pl.get("to") == "all")]
        for i in [i for i, pl in enumerate(checked) if pl.get("one")]: rows["F"][i][0][-1] = rows["F"][i][0][-1][:2] + (pick("F", [-1, 0]),)
        return rows, wrows

    def words(s, b, use, j, v):
        if b["pr"].c["order"] == "first" and use in ("echo n", "echo 2"): return super().words(b, "echo 2", j, v) if use == "echo n" and s.on("words on the notes") else []
        return super().words(b, use, j, v)

    def mac(s, b, use, j, v, more):
        name = "echo" if use.startswith("echo") and not s.on("names of echoes") else use
        return H(s.key[j if v == s.j else v], "mac", name, b["g"], j, v, s.words(b, use, j, v), more)

    def link(s, b, i, out):
        if i == 4 and not s.on("masked trees") and ("tree", s.j) in b["own"]: b["own"]["tree", s.j] = 0 * b["own"]["tree", s.j]
        super().link(b, i, out)
        for x in [x for x in out["pub"] if x[0] == "k" and not s.on("masked quotients")]: out["pub"][x] = b["own"][x]

    def program(s, b, rnd, pub, priv):
        for x in b["pr"].w:
            if x[:2] == ("mask", "k") and x[1:] in pub and not s.on("masked quotients") or x[0] == "tree" and x in pub and not s.on("masked trees"): b["pt"][x] = 0 * b["pt"][x]
        super().program(b, rnd, pub, priv)

    def tested(s, b, which, r):
        """Points that enter a list, with raised entries, and the names of their wires."""
        pr = b["pr"]; blinds = pr.blinds[which][r]
        if which == "y": xs = [x for x, w in pr.w.items() if w["ring"] == r and x in pr.sliced(w["rnd"]) and w["rnd"] <= (pr.end if pr.c["order"] == "first" else pr.r0) and x not in blinds]
        else: xs = [x for x in pr.read if s.on("wire of rho in the list") or x != "r"]; xs = [x for x in xs if s.on("wires of t in the list") or x == "r"]
        up = [x for x in xs if pr.w[x]["single"] and (which == "y" or s.on("raised entries"))]
        return np.concatenate([b["pt"][x] for x in xs] + [b["pt"][x] @ RINGS[r].mat(G(r).p[s.j]) % RINGS[r].mod for x in up]), xs, up

    def lists(s, b, which, g=None):
        """The list of a test on the points that the party holds, with its MACs. A party that has fallen may list again, under the digest of its first list."""
        g, out = g or b["g"], {}
        for r, blinds in b["pr"].blinds[which].items():
            B, xs = BIG[r], s.tested(b, which, r)[0]; ys = [B.sum(B.lm(B.up(xs), B.rnd((len(xs),), "form", r, i, g))) for i in range(2)]
            out[r] = np.concatenate([B.bits(B.add(y, B.pack(b["pt"][blinds[i]])) if i < len(blinds) else y) for i, y in enumerate(ys)])
        b["lists"][which] = g, out
        return dict(macs=s.macs(dict(b, g=g), "list " + which, list(out.values())), pts=out)

    def test(s, b, which, pts, mac):
        (g, own), name = b["lists"][which], "form" if b["pr"].c["order"] != "first" and which == "y" else which
        if not isinstance(pts, dict) or pts.keys() != own.keys() or not all(good(pts[r], (len(x), D + 1, RINGS[r].w), RINGS[r].mod) for r, x in own.items()): raise Refused("fields")
        seen = {r: mm(pts[r].reshape(len(x), -1), G(r).through(0, tuple(range(D + 1))), RINGS[r].mod).reshape(len(x), M, -1) for r, x in own.items()}
        s.need(**{"own_point_at_" + name: all((seen[r][:, s.j] == own[r]).all() for r in own), "MACs_at_" + name: lambda: s.summed(dict(b, g=g), "list " + which, mac, lambda j: [seen[r][:, j] for r in own])})

    @step("rid", "sum", "pts")
    def settle(s, rid, sum, pts):
        """The private reply to a list, at a party that went on without it."""
        b = s.mem["batches"].get(rid)
        if b is None or "owed" not in b: raise Refused("held")
        which, given = b.pop("owed")
        try: s.test(b, which, given or pts, sum)
        except Refused: s.timeout(rid=rid); raise
        return True

    def take(s, b, ph, mac, pub, slices, priv):
        pr, first = b["pr"], b["pr"].c["order"] == "first"
        late = first and b["at"] >= pr.phases.index("notes"); b["gs"]["before", ph] = b["g"]
        if late:
            s.need(no_late_slice=not slices)
            for x in set() if s.net.base else set(slices) - set(pr.sliced(ph)): b["pt"][x] = (b["draft"][x] + slices.pop(x)) % RINGS[pr.w[x]["ring"]].mod
        if ph == "last" and "owed" in b: raise Refused("held")
        if ph not in ("note k", "echo n", "echo k", "list", "list k", "form"): return super().take(b, ph, mac, pub, slices, priv)
        if slices: raise Refused("fields")
        if ph[0] == "e": s.need(**{"sum_of_" + ph.replace(" ", "_"): lambda: s.summed(b, ph, mac)})
        if ph == "note k": s.need(own_note_of_the_further_test=len(pub["notes"]) == M and pub["notes"][s.j] == b["sent"])
        listed = ph[0] == "l" or ph == "form" and not first
        which, shown = "k" if ph == "list k" else "y", listed and public(pr, ph, s.on)
        if set(pub) != {"notes"} & {ph[:4] + "s"} | {"shown"} & {ph == "form" and "shown"} | {"pts"} & {shown and "pts"} or set(priv) - {"pts"}: raise Refused("fields")
        if listed and mac is None and ph != "form":
            s.need(**{"pass_before_" + ("rho" if which == "k" else "the_coin"): False}); b["owed"] = which, pub.get("pts")
        elif listed: s.test(b, which, (pub if shown else priv).get("pts"), mac)
        b["g"], b["at"], b["view"][ph] = H("chain", b["at"], b["g"], pub), b["at"] + 1, pub
        nxt = pr.phases[b["at"]]; b["gs"][ph] = b["g"]
        return s.send(b, nxt) if isinstance(nxt, int) else s.check(b, ph, nxt)

    def check(s, b, done, nxt):
        first = b["pr"].c["order"] == "first"; b["gs"][done] = b["g"]
        if nxt == "note k": b["sent"] = b.get("early") or s.fresh(); return dict(note=b["sent"])
        if nxt in ("echo n", "echo k"): return dict(macs=s.macs(b, nxt))
        if nxt in ("list", "list k"): return s.lists(b, "y" if nxt == "list" else "k")
        if nxt == ("level", 0) and first:
            old = dict(b, now=b["g"], g=b["gs"][s.net.early if not s.on("weights last") else done if b["pr"].ties else "list"])
            return super().check(old, "notes", nxt)
        out = super().check(b, done, nxt)
        return out if nxt != "form" else dict(open=out["open"], **({} if first else s.lists(b, "y")))


def public(pr, ph, on): return ph == "list" and on("points in the public reply") or ph == "form" and pr.c["D"]


class Over(Exception):
    """The play cannot go on."""


class Group(World):
    def __init__(s, net, c=FIRST, m=7, bad=(), lasting=False):
        size(m, (m - 3) // 2); pair = {(a, x): net.rng.bytes(32) for a in range(M) for x in range(a + 1, M)}
        s.net, s.bad, s.p = net, set(bad), [Keeper(net, j, {l: pair[min(j, l), max(j, l)] for l in range(M) if l != j}, j in bad) for j in range(M)]
        s.good, s.mem, s.kid = [j for j in range(M) if j not in bad], dict(wires={}, addr={}), b"key"
        for p in s.p: p.peek, p.lasting = lambda v, rid, x: s.p[v].mem["batches"].get(rid, {"pt": {}})["pt"].get(x), lasting and net.rng.bytes(32)
        if not all([p.profile(kid=s.kid, c=c) for p in s.p]): raise Over
        FA.gpow = powers(c["w"])
        s.forms = s.p[0].store["profiles"][s.kid]["forms"]

    def fall(s, *who):
        s.bad |= set(who); s.good = [j for j in s.good if j not in who]; assert len(s.bad) <= f
        for j in who: s.p[j].corrupt = True


class Batch(Run):
    def b(s, j): return s.w.p[j].mem["batches"][s.rid]
    def sums(s, pl): return super().sums(pl) * ([1, 0] if pl.get("one") else 1)
    def hand(s, x, add=None): return super().hand(x, add[:, :1] if add is not None and s.pr.w[x]["single"] else add)
    def named(s, m): return {r: np.stack([m[j]["pts"][r] for j in range(D + 1)], 1) for r in m[0]["pts"]}

    def step(s, lacking=()):
        pr, ph, m = s.pr, s.pr.phases[s.at], s.msgs
        if ph not in ("note k", "echo n", "echo k", "list", "list k", "form"): return super().step(lacking)
        s.seen.append(m); pub, priv = {}, {}
        if ph == "note k": pub = s.do(ph, dict(notes=[m[j]["note"] for j in range(M)]))
        if "pts" in m[0]: (pub if public(pr, ph, s.on) else priv)["pts"] = s.named(m); s.view[ph] = m
        for r in pr.rings if ph == "form" else ():
            R, at = RINGS[r], pr.opt["cover", r]; y = (np.stack([m[j]["open"][r] for j in range(M)], 1) + s.pool[at[:2]][at[2]:at[2] + R.e * R.w, 0]) % R.mod
            pub.setdefault("shown", {})[r] = BIG[r].pack(G(r).slots(y).reshape(R.e, R.w, K, R.w).transpose(2, 3, 0, 1))
        s.reps = {j: dict(rid=s.rid, at=s.at, sum=total(m[l]["macs"][j] for l in m if l != j) if "macs" in m[0] else None, pub=pub, priv=priv, slices={}) for j in range(M)}
        s.cuts, s.next, s.at = {}, {}, s.at + 1
        return s.reps

    def again(s, ph):
        """Lists after falls: those who have fallen list again, on the points that they now hold. Gives points and sums of MACs."""
        which = "k" if ph == "list k" else "y"
        m = {j: s.w.p[j].lists(s.b(j), which, s.b(j)["lists"][which][0]) if j in s.w.bad else x for j, x in s.view[ph].items()}
        return s.named(m), {j: total(m[l]["macs"][j] for l in m if l != j) for j in m}


A = lambda k, i: lambda view: np.array([int.from_bytes(H("A", int(view["rho"][0]), k, i)[:8], "little") % Q, 0])


def lines(p, dealer, ring="P", used=8):
    xi, on = [p.owned(("xi", b), ring, dealer) for b in range(4)], np.arange(8) % 4 + 4 * (np.arange(8) // 4) < used
    bits = [p.chosen(("bit", i), "E", dealer, lambda env, i=i: (np.stack([env["xi", b][0] for b in range(4)], 1).ravel() * on) >> i & 1, xi) for i in range(SUMS[ring][1])]
    p.tie(ring, [(dealer, bits)], {b: [(on[b::4] * 1, xi[b])] for b in range(4)})
    for x in xi + bits: p.out(x)


@rule
def keys(ctx, n=3, rows=1, packed=False, tie=False, late=False):
    """Key generation in small: rho is a residue, and t has rows on n residues."""
    p = First(ctx); every = tuple(range(M)); s = [p.drawn(("s", i), "F", single=not packed) for i in range(n)]
    p.out(p.keep1("z", "t" if late else 2, [([1, 0], s[0], s[1])]))
    if tie: lines(p, 3)
    p.open("rho", "F", "rho", [([1, 0], p.drawn("r", "F", single=not packed), None)], panel=every)
    for k in range(rows): p.open(("t", k), "F", "t", [(A(k, i), x, None) for i, x in enumerate(s)], panel=every)
    for x in s + ["r"]: p.out(x)
    return p


@rule
def part(ctx, dealer=3, ring="P", used=8): p = First(ctx); lines(p, dealer, ring, used); return p


@rule
def rounds(ctx, dealer=3):
    """Two roundings in slot 0: D = x - xi opens toward the dealer, which enters the bits of xi + D late."""
    p = First(ctx); x, xi = [p.drawn(("x", b), "P") for b in range(2)], [p.owned(("xi", b), "P", dealer) for b in range(2)]
    for b in range(2): p.open(("D", b), "P", 3, [([1, 0], x[b], None), ([-1, 0], xi[b], None)], to=[dealer, None])
    at = lambda env, i: np.array([(env["xi", b][0, 0] + env["priv", ("D", b)][0]) % P >> i & 1 for b in range(2)] + [0] * 6)
    bits = [p.late(("bit", i), "E", 4, dealer, lambda env, i=i: at(env, i), xi + [("priv", ("D", b)) for b in range(2)]) for i in range(10)]
    p.tie("P", [(dealer, bits)], {b: [([1, 0], x[b])] for b in range(2)})
    for y in bits + x: p.out(y)
    return p


@rule
def mixed_(ctx):
    """Products, a late input of party 3 and an open place, with no tie."""
    p = First(ctx); a, b = p.drawn("a", "F"), p.drawn("b", "F"); p.late("la", "F", 2, 3, lambda env: np.array([5, 6]))
    p.keep("z", "F", 2, [(None, a, b)]); p.open("o", "F", 3, [(None, "z", "la")])
    for x in ("a", "b", "la", "z"): p.out(x)
    return p


@rule
def twins(ctx):
    """Slot 0 of two packed wires is kept on single wires, with no tie."""
    p = First(ctx)
    for b in range(2): p.out(p.keep1(("z", b), 2, [([1, 0], p.drawn(("x", b), "F"), None)])); p.out(("x", b))
    return p


@rule
def made(ctx): p = First(ctx); p.keep("z", "E", 2, [(None, p.drawn("w", "E"), None)]); p.out("w", {v: v for v in range(8)}); return p


@rule
def shows(ctx):
    """Sixteen places by elements. The last eight open named values of a carried wire, if there is one."""
    p = First(ctx); w = p.carried("w", ctx) if ctx.body["wires"] else p.drawn("w", "E")
    for t in range(16): p.open(("o", t), "E", 3, [(np.r_[max(t - 7, 0) >> np.arange(4) & 1, [0] * 4] * bool(ctx.body["wires"]), w, None)])
    return p
