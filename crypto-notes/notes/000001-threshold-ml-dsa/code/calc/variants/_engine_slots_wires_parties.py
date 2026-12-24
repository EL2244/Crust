"""Holders for engine_slots_wires.py. Each step takes one message and makes the tests of Tables A, C and D of proofs/seed-engine-packed.md."""
from _inputs_kit import H, Party, Refused, step, xor
from _engine_slots_wires_fields import *

TERMS = ("N", "f", "M", "k", "points", "slots", "anchors", "named")
terms = lambda prof, bare=False: tuple(() if bare and t in ("anchors", "named") else prof[t] for t in TERMS)
fold = lambda v, co, n: [lsum(lk(co[m], v[m * n + i]) for m in range(4)) for i in range(n)]
total = lambda macs: functools.reduce(xor, macs, bytes(32))


class Holder(Party):
    def __init__(s, net, j, corrupt, pairs):
        super().__init__(net, j, corrupt)
        s.j, s.pairs, s.prof, s.setups, s.admitted, s.lasting, s.own, s.kid, s.lie = j, pairs, None, {}, set(), {}, None, None, {}
        s.salt_, s.b, s.wires, s.shape, s.blocks, s.held, s.accepted = None, None, {}, {}, {}, {}, {}

    def keeps(s, rule):
        """Cheaters form values as honest parties do, unless a play says otherwise, and skip all tests."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def need(s, **tests):
        if not s.corrupt:
            super().need(**tests)

    def base(s, ok):
        """A test of a base file. It is never dropped."""
        if not ok and not s.corrupt:
            s.b = None
            raise Refused("base")

    def stop(s, **tests):
        try:
            s.need(**tests)
        except Refused:
            s.b = None
            raise

    def F(s, l, n, *label): return flow(n, s.pairs[l], min(s.j, l), max(s.j, l), label)
    def es(s, l, n, *label): return [v & 31 for v in s.F(l, n, *label)]
    def num(s, l, *label): return int.from_bytes(s.F(l, 3, *label), "little") & ORD
    def pad(s, who, *label): return xs(s.num(l, *label) for l in who if l != s.j)
    def macs(s, who, *label, words=lambda v: 0): return {v: s.F(v, 32, *label, s.j, v, words(v)) for v in who if v != s.j}
    def sums(s, who, *label, words=lambda l: 0): return total(s.F(l, 32, *label, l, s.j, words(l)) for l in who if l != s.j)

    # ---- Table A
    @step("prof")
    def profile(s, prof):
        N, f, M, k, A, named = (prof[t] for t in ("N", "f", "M", "k", "anchors", "named"))
        s.base(2 <= k <= min(M - 2 * f, f + 1) and M <= N and f < prof["T"] <= M)
        s.need(A2_preparers_for_the_degree=M >= 2 * (f + k - 1) + 1, A3_slots_apart=len({*prof["points"], *prof["slots"]}) == N + k,
               A4_rank=lambda: all(layout(prof["points"], prof["slots"], named).onto(O) and set(O) <= set(named) for O in A) if named else all(len(set(O)) == k for O in A),
               A4_size_of_small_anchors=all(len(O) <= k for O in A),
               D3_second_kind=prof["exit"] != "unpack" or prof["T"] > 2 * f,
               A4_each_set_holds_an_anchor=lambda: all(any(set(O) <= set(c) for O in A) for c in combinations(named or range(N), M - f)),
               D1_hand_off_with_tags=prof["exit"] != "hand" or prof["tags"] or prof["shared"], D1_equal_slots=not prof["equal"])
        s.prof = prof
        s.setups[b"run"] = dict(terms=terms(prof, True), keys={})
        return True

    @step("terms", "salts")
    def join_setup(s, **m):
        T, salts = m["terms"], m["salts"]
        s.base(s.salt_ is not None and salts[s.j] == s.salt_)
        s.need(A6_terms=T in s.formed())
        s.salt_, name = None, H("set-up", T, salts)
        fam = family(dict(zip(TERMS, T)))
        s.su = dict(step="echo", name=name, terms=T, fam=[B for B in fam if s.j in B], keys={B: s.F(B[0] + B[1] - s.j, 32, "cover key", name, B) for B in fam if s.j in B[:2]})
        return {l: {B: xor(s.su["keys"][B], s.F(l, 32, "cover send", name, B)) for B in fam if B[0] == s.j and l in B[2:]} for l in s.pairs}

    @step("sent")
    def echo_setup(s, sent):
        u = s.su
        s.base(u.pop("step", None) == "echo")
        u["step"] = "store"
        u["keys"] |= {B: xor(sent[B], s.F(B[0], 32, "cover send", u["name"], B)) for B in u["fam"] if s.j in B[2:]}
        return s.macs(s.pairs, "cover echo", u["name"], words=lambda v: [u["keys"][B] for B in u["fam"] if v in B])

    @step("macs")
    def store_setup(s, macs):
        u = s.su
        s.base(u.pop("step", None) == "store" and all(macs[l] == s.F(l, 32, "cover echo", u["name"], l, s.j, [u["keys"][B] for B in u["fam"] if l in B]) for l in s.pairs))
        s.setups[u["name"]] = dict(terms=u["terms"], keys=dict(u["keys"]))
        return u["name"]

    def formed(s): return [terms(s.prof)] + [terms(s.prof, True)] * s.prof["unpacked"]

    @step("su")
    def salt(s, su):
        if su is not None:
            s.base(su in s.setups and su in s.admitted)
            s.need(A9_terms=su == b"run" or s.setups[su]["terms"] in s.formed())
        s.salt_, s.for_ = s.fresh(), su
        return s.salt_

    # ---- Tables C and D, a batch
    def copy(s, req, rule, field, formed): return formed if s.keeps(rule) or field not in req["copy"] else req["copy"][field]

    @step("req")
    def request(s, req):
        p, P, S, key = s.prof, req["prep"], req["S"], req["kind"] == "key"
        f, k = p["f"], p["k"]
        D = f + k - 1
        s.base(s.salt_ is not None and req["salts"].get(s.j) == s.salt_ and req["su"] == s.for_ and list(P) == sorted(set(P)) and set(S) <= set(P) and list(S) == sorted(set(S))
               and (key or req["kid"] == s.kid) and all(x in s.blocks for x in req["blocks"]) and len(set(req["blocks"])) == len(req["blocks"])
               and sorted(req["wires"]) == sorted({s.blocks[x][0] for x in req["blocks"]}) and (not key or len(P) == p["N"] and not req["attempts"]))
        su = s.setups[req["su"]]
        T, keys = dict(zip(TERMS, su["terms"])), su["keys"]
        fam = [B for B in (family(T) if s.keeps("A5 family") else p["family"]) if s.j in B]
        s.need(C2_number=key or len(P) == p["M"], C2_named_set=key or not p["named"] or P == p["named"], C3_no_run=key or req["su"] != b"run",
               C3_keys_for_covers=not req["attempts"] or bool(T["anchors"]) and all(B in keys for B in fam), D3_size_of_S=len(S) == p["T"], C15_block_counts=3 * req["attempts"] + 3 <= 16)
        shape = s.copy(req, "C4 shape", "degree", max([s.shape[x] for x in req["wires"]], default=0))
        s.need(C6_distinct=all(len(set(x)) == len(x) and set(x) <= set(P) for x in (req["win"], req["lin"])), C6_product=not req["attempts"] or len(set(req["win"]) & set(P)) > 2 * D, C6_linear=not req["blocks"] or len(set(req["lin"]) & set(P)) > shape)
        panel = s.copy(req, "D11 panel", "panel", P[:D + 1])
        s.need(C6_panel=len(panel) == len(set(panel) & set(P)) > D)
        rid = H("name", req)
        where = [s.copy(req, "D4 slot and lane", "where", s.blocks[x]) for x in req["blocks"]]
        b = s.b = dict(req=req, rid=rid, g=rid, r=1, L=layout(p["points"], p["slots"], P), src=program(p, req), cov={B: keys[B] for B in fam if B in keys and set(B) <= set(P)}, where=where,
                       elements=s.copy(req, "D4 by values only", "elements", False), panel=panel, mine={}, told={}, vals={})
        s.salt_, s.last = None, b
        [s.blocks.pop(x) for x in req["blocks"]]
        L, lists, others = b["L"], {}, [l for l in P if l != s.j]
        b["in"] = {l: s.streams(l, l) for l in others}
        out = {l: s.streams(l, s.j) for l in others}
        for name, owner, d, dom, n in b["src"]:
            if owner in (None, s.j):
                d = D if name[0] in s.lie.get("high", ()) else d
                free, rest, D_, parts, own = others[:d + 1], others[d + 1:], {}, [], []
                nodes = [L.x[l] for l in free]
                for i in range(n):
                    u = [out[l][name][i] for l in free]
                    parts.append({t: PART[read(L.a[t], nodes, u)] ^ (s.lie["off"] if (name, t) == s.lie.get("at") else 0) for t in dom})
                    if name[0] == "K" and p["equal"]:
                        parts[i] = {t: read(a, nodes, u) ^ read(L.a[0], nodes, u) for t, a in enumerate(L.a)}
                    own.append(read(L.x[s.j], nodes, u) ^ shift(L, s.j, parts[i]))
                    for l in rest:
                        D_.setdefault(l, []).append(out[l][name][i] ^ read(L.x[l], nodes, u))
                    if owner == s.j:
                        b["vals"].setdefault(name, []).append([read(a, nodes, u) ^ parts[i].get(t, 0) for t, a in enumerate(L.a)])
                lists[name], b["mine"][name] = (D_, parts), own
                if owner == s.j:
                    b["told"][name] = {l: merged(L, l, lists[name], n) for l in others}
        return dict(join=s.macs(P, "join", rid), lists=lists)

    def streams(s, l, dealer):
        """The values that a dealer and one receiver read. Each source has positions of its own."""
        b, out, at_ = s.b, {}, 0
        raw, own = s.es(l, sum(x[4] for x in b["src"]), "deal", b["rid"], dealer), s.keeps("C8 positions")
        first = {}
        for name, owner, d, dom, n in b["src"]:
            o = at_ if own else first.setdefault((d, dom, n, owner, name[0][0] == "m" or name), at_)
            out[name], at_ = raw[o:o + n], at_ + n
        return out

    @step("join", "slices")
    def slices(s, join, slices):
        b = s.b
        s.base(b is not None)
        s.stop(C9_once=b["r"] == 1)
        s.base(join == s.sums(b["L"].P, "join", b["rid"]) and all(len(slices[x[0]]) == x[4] and 0 <= min(slices[x[0]]) and max(slices[x[0]]) < 32 for x in b["src"] if x[1] != s.j))
        old, b["took"] = b.get("pt"), slices
        b["pt"] = {name: [xs(b["in"][l][name][i] for l in b["in"] if owner in (None, l)) ^ (slices[name][i] if owner != s.j else 0) ^ (b["mine"][name][i] if name in b["mine"] else 0) for i in range(n)]
                   for name, owner, d, dom, n in b["src"]}
        if old:
            return True
        b["r"], b["w"] = 2, {}
        one = lambda w, t: b["pt"][w, t][0]
        forms = [EM[one("a", t)][one(y, t)] ^ one(m, t) for t in range(b["req"]["attempts"]) for y, m in (("b", "m1"), ("b2", s.second()))]
        b["note"] = s.fresh()
        return dict(note=b["note"], el=s.covered(forms))

    def second(s): return "m2" if s.keeps("C5 one place for a mask") else "m1"

    def basis(s, b, B): return b["L"].words(B, not s.keeps("C13 wide"))[:None if s.keeps("C13 all wide words") else 5]

    def cover(s, b, sets, r, g, n):
        """The part of the cover at place n of round r that these sets give."""
        n = n if s.keeps("C13 position") else 0
        return xs(w[s.j] for B in sets for bits in [int.from_bytes(flow(2 * n + 2, b["cov"][B], "cover", B, r, g)[-2:], "little")] for i, w in enumerate(s.basis(b, B)) if bits >> i & 1)

    def covered(s, forms, first=0): return [v ^ s.cover(s.b, s.b["cov"], s.b["r"], s.b["g"], first + n) for n, v in enumerate(forms)]

    def padded(s, who, terms_, mask, *label):
        b, on = s.b, s.keeps("C12 pads")
        return [v ^ (s.pad(who, "pad", b["r"], b["g"], label, n) & mask if on else 0) for n, v in enumerate(terms_)] if s.j in who else None


def shift(L, j, parts): return xs(EM[L.lam[j][t]][c] for t, c in parts.items()) if len(parts) > 1 else xs(parts.values())
def merged(L, j, listed, n): return [(listed[0][j][i] if j in listed[0] else 0) ^ shift(L, j, listed[1][i]) for i in range(n)]
