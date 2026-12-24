"""Validators for two vote designs, one signature for two votes and hash-based votes, as parties that take messages.

A view is (epoch, number), a proposal is (parent number, payload), and a subject is (kind, view, proposal). The net notes each vote that an honest engine casts.
The field by stands for the channel on which a trusted value arrives. A judge or client outside the committee is a validator with no seed and no index.
LM-OTS and LMS follow RFC 8554 with SHAKE256 at 24 bytes and w = 4. A segment has 8 views, where the scheme has 1,024.
All hashes are SHAKE256. ML-DSA is ideal (a hash under the seed, which the net tests) unless a run sets real, and the engine is a model that keeps rules (a) to (c).
"""
import functools
import hashlib

from _inputs_kit import Net, Party, Refused, controls, flow, step
import _compact_core as core

NOT, FIN, NUL = "notarize", "finalize", "nullify"
PAIRS, NULLS, ITEMS, ROOTS, VOTES = b"pairs", b"nullify", b"items", b"roots", b"votes"
SEG, W4, W8 = 8, (4, 51, 4), (8, 26, 0)
TYPES = {"w4": W4, "w8": W8}
SHAPE = {NOT: {"I", "e", "lms"}, FIN: {"I", "u", "lms"}, NUL: {"I", "token", "q", "path"}}      # the fields of an entry in path form stand for its length
real_sign = functools.lru_cache(None)(core.stock_sign)


def shake(n, *b): return hashlib.shake_256(b"".join(b)).digest(n)
def u32(x): return int(x).to_bytes(4, "big")
def u16(x): return int(x).to_bytes(2, "big")


def strings(x, size=None):
    """The byte strings inside a message or a store, for an adversary that reads it."""
    x = vars(x) if isinstance(x, Trees) else x
    x = [*x.keys(), *x.values()] if isinstance(x, dict) else x
    found = [x] if isinstance(x, bytes) else [y for z in x for y in strings(z)] if isinstance(x, (list, tuple, set)) else []
    return [y for y in dict.fromkeys(found) if size in (None, len(y))]


class World(Net):
    real, ilen, hlen, accepted, asked, changed, sigs = False, 16, 32, 0, 0, 0, set()

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.cast, n.seeds = set(), {}

    def on(n, rule):
        """A rule on how all parties form a value. The adversary knows the form in use."""
        n.met.add(rule)
        return rule not in n.drop

    def key(n, seed):
        """A public key starts with rho, as in FIPS 204."""
        pk = core.stock_key(seed) if n.real else shake(32, seed, bytes([6, 5])) + flow(32, "pk", seed)
        n.seeds[pk] = seed
        return pk

    def signs(n, seed, ctx, m): return real_sign(seed, ctx, m) if n.real else flow(48, "ml-dsa", seed, ctx, m)

    def passes(n, pk, ctx, m, sig):
        if not n.real:
            return pk in n.seeds and sig == n.signs(n.seeds[pk], ctx, m)
        ok = core.stock_accepts(pk, ctx, m, sig)
        World.asked, World.accepted = World.asked + 1, World.accepted + ok
        if sig not in World.sigs:
            World.sigs.add(sig)
            World.changed += core.stock_accepts(pk, ctx, m + b"x", sig)
        return ok

    def digest(n, dom, kind, view, prop):
        part = lambda rule, x: x if n.on(rule) else None
        parent, load = prop or (None, None)
        return flow(48, "vote", part("domain in the digest", dom), part("kind in the digest", kind), part("epoch in the view", view[0]),
                    part("number in the view", view[1]), part("parent in the proposal", parent), part("payload in the digest", load))

    def kappa(n, seed): return flow(32, "Ha", seed) if n.on("labels apart from FIPS 204") else shake(32, seed, bytes([6, 5]))
    def opening(n, kappa, kind, m): return flow(32, "Hb", kappa, m if n.on("an opening reads its digest") else kind)
    def commit(n, m, x): return flow(n.hlen, "H", m if n.on("the hash reads the digest") else None, x)
    def segment(n, view): return (view[0] if n.on("a segment names its epoch") else None, view[1] // SEG)
    def ident(n, dom, i, pk, seg, name): return flow(n.ilen, "I", dom, i, pk, seg if n.on("I names the segment") else None, name)
    def e(n, m, i, I, u): return flow(24, "e", (m, i, I) if n.on("e names its place") else None, u)
    def leaf(n, I, q, token): return flow(24, "leaf", I, q, token) if n.on("leaves are hashes") else token

    def roots(n, dom, i, r):
        part = lambda rule, x: x if n.on(rule) else None
        return flow(48, "roots", part("roots name the domain", dom), part("roots name the index", i), part("roots name the segment", r["segment"]),
                    part("roots name I", r["I"]), part("the first root is signed", r["first"]), part("the second root is signed", r["second"]))


def domain(chain, keys, body=b""): return flow(48, "domain", chain, keys, body)
def shaped(kind, view, prop): return len(view) == 2 and (prop is None) == (kind == NUL)
def conflict(a, b): return a["view"] == b["view"] and ({a["kind"], b["kind"]} == {FIN, NUL} or a["kind"] == b["kind"] != NUL and a["proposal"] != b["proposal"])


class Validator(Party):
    """The engine with rules (a) to (c), and the rows on lists, requests and judges, which both designs share."""

    def __init__(s, net, seed, corrupt=False):
        super().__init__(net, "v", corrupt)
        s.disk = {"seed": seed, "journal": {}, "accepted": {}, "lists": {}}
        s.wake()

    def wake(s): s.passed, s.seen, s.first, s.blocked = {}, {}, {}, set()

    def enter(s, dom, keys, index, former=()):
        s.disk.update(dom=dom, keys=list(keys), index=index, former=list(former), journal={}, accepted={}, lists={}, roots=[])
        s.passed, s.seen, s.first, s.blocked, s.name = {}, {}, {}, set(), index

    def restart(s):
        s.wake()
        return s

    @step("dom", "keys", "by")
    def begin(s, dom, keys, by):
        """The start of a judge or client."""
        s.need(a_trusted_turn=by == "operator")
        s.enter(dom, keys, None)
        return True

    def carry(s, entries): return []
    def carried(s, records): pass

    @step("entries")
    def hand_on(s, entries):
        """What travels with a list, an answer or a piece of evidence."""
        return s.carry(entries)

    def body(s, ctx, m):
        a, b = s.net.signs(s.disk["seed"], ctx, m), s.net.signs(s.disk["seed"], ctx, m)
        if a != b or not s.net.passes(s.disk["keys"][s.disk["index"]], ctx, m, a):
            raise Refused("fault")
        return a

    @step("kind", "view", "proposal", "loose?")
    def cast(s, kind, view, proposal, loose=False):
        """The caller is the engine. With loose it breaks rule (a), which lies outside the premise."""
        J = s.disk["journal"].setdefault(view, {})
        if not (s.corrupt or loose):
            if kind in J and J[kind][0] != proposal or {FIN: NUL, NUL: FIN}.get(kind) in J or kind == FIN and s.disk["accepted"].get(view) != proposal:
                raise Refused("engine")
        if isinstance(s, Hashed) and kind in J and J[kind][0] == proposal and s.keeps("a repeat from the journal"):
            return J[kind][1]
        vote = dict(s.form(kind, view, proposal), signer=s.disk["index"], kind=kind, view=view, proposal=proposal)
        J[kind] = proposal, vote
        if not s.corrupt:
            s.net.cast.add((s.disk["dom"], s.disk["index"], kind, view, proposal))
        return vote

    @step("text", "under")
    def item(s, text, under):
        """Another use of the key, which signs what it is given. Under the rule it has a context string of its own."""
        return s.body(ITEMS if s.keeps("no other use of the context") else under, text)

    def listed(s, signer, key=None):
        keys = s.disk["keys"] + s.disk["former"]
        s.need(signer_in_the_committee=0 <= signer < len(s.disk["keys"]))
        if not 0 <= signer < len(keys):
            raise Refused("no key")
        return keys[signer] if s.keeps("key from the record") or key is None else key

    def took(s, vote):
        at = vote["signer"], vote["kind"], vote["view"], vote["proposal"]
        s.passed[at] = vote
        return (s.disk["dom"],) + at

    @step("kind", "view", "proposal", "entries", "records?")
    def take_list(s, kind, view, proposal, entries, records=()):
        s.carried(records)
        N = len(s.disk["keys"])
        names = [e["signer"] for e in entries]
        s.need(T_signers=len(names) == N - (N - 1) // 3, distinct_signers=len(set(names)) == len(names))
        for e in entries:
            if s.keeps("one kind and subject"):
                e = dict(e, kind=kind, view=view, proposal=proposal)
            s.need(each_entry_passes=lambda: s.verify(**e))
        if kind == NOT:
            s.disk["accepted"][view] = proposal
        entries = [dict(e, kind=kind, view=view, proposal=proposal) for e in entries]
        s.disk["lists"][kind, view] = dict(proposal=proposal, entries=entries, records=s.carry(entries) if s.keeps("stores keep the records") else [])
        return s.disk["dom"], kind, view, proposal

    @step("kind", "view")
    def serve(s, kind, view):
        """A list from the journal, with what travels beside it."""
        x = s.disk["lists"].get((kind, view))
        return x and dict(kind=kind, view=view, proposal=x["proposal"], entries=x["entries"], records=s.carry(x["entries"]))

    @step("vote")
    def receive(s, vote):
        """A vote from its signer. A second vote of one kind and view with other bytes blocks the sender (specs/commonware-interface.md, section 3, demand 1)."""
        at = vote["signer"], vote["kind"], vote["view"]
        if s.first.setdefault(at, vote) != vote:
            s.blocked.add(at[0])
        if at[0] in s.blocked:
            raise Refused("blocked")
        return s.verify(**vote)

    @step("signer", "kind", "view", "proposal")
    def request(s, signer, kind, view, proposal):
        if signer == s.disk["index"]:
            mine = s.disk["journal"].get(view, {}).get(kind)
            if mine and mine[0] == proposal:
                return mine[1]
            s.need(a_request_forms_nothing=False)
            return dict(s.form(kind, view, proposal), signer=signer, kind=kind, view=view, proposal=proposal)
        return s.passed.get((signer, kind, view, proposal))

    @step()
    def erase(s):
        """The duty of the base at the end of a term. The reply stands for a later read of all that is left in memory and on disk."""
        s.disk["seed"] = None
        s.wipe()
        return strings({k: x for k, x in vars(s).items() if k != "net"})

    @step("vote", "records")
    def take_answer(s, vote, records):
        s.carried(records)
        return s.verify(**vote)

    @step("signer", "a", "b", "records?")
    def judge(s, signer, a, b, records=()):
        s.carried(records)
        s.need(the_votes_conflict=conflict(a, b))
        for v in (a, b):
            if not (s.verify(**dict(v, signer=signer)) if s.keeps("openings at the judge") else s.bare(signer, v)):
                raise Refused("evidence")
        return signer


class Ballot(Validator):
    def form(s, kind, view, prop):
        n, dom = s.net, s.disk["dom"]
        if kind == NUL:
            return {"sig": s.body(NULLS if n.on("two context strings") else PAIRS, n.digest(dom, NUL, view, None))}
        m = {k: n.digest(dom, k, view, prop) for k in (NOT, FIN)}
        s.kappa = n.kappa(s.disk["seed"])
        x = {k: n.opening(s.kappa, k, m[k]) for k in m}
        h = {k: n.commit(m[k], x[k]) for k in m}
        other = FIN if kind == NOT else NOT
        if not s.keeps("no store takes the other"):
            s.disk["journal"].setdefault(view, {})["spare"] = x[other]
        return dict(sig=s.body(PAIRS, h[NOT] + h[FIN]), x=x[kind], h=h[other], **({} if s.keeps("only this opening leaves") else {"spare": x[other]}))

    def wipe(s):
        if s.keeps("kappa goes with the seed"):
            s.kappa = None

    @step("signer", "kind", "view", "proposal", "sig", "x?", "h?", "key?")
    def verify(s, signer, kind, view, proposal, sig, x=None, h=None, key=None):
        n, vote = s.net, dict(signer=signer, kind=kind, view=view, proposal=proposal, sig=sig)
        s.need(one_of_three_kinds=kind in (NOT, FIN, NUL))
        if not shaped(kind, view, proposal) or (x is None or h is None) != (kind == NUL):
            raise Refused("fields")
        pk, m = s.listed(signer, key), n.digest(s.disk["dom"], kind, view, proposal)
        if kind == NUL:
            s.need(signature=lambda: n.passes(pk, NULLS if n.on("two context strings") else PAIRS, m, sig))
            return s.took(vote)
        vote.update(x=x, h=h)
        s.seen[signer, kind, view, proposal] = vote
        s.need(lengths=len(x) == 32 and len(h) == n.hlen)
        own = n.commit(m, x)
        pairs = [own + h if kind == NOT else h + own] if s.keeps("the half that the kind names") else [own + h, h + own]
        s.need(signature=lambda: any(n.passes(pk, PAIRS, p, sig) for p in pairs))
        return s.took(vote)

    @step("signer", "view", "proposal", "x")
    def short(s, signer, view, proposal, x):
        n, held = s.net, s.passed if s.keeps("short form: a vote that has passed") else s.seen
        s.listed(signer)
        mine, here = s.keeps("short form: this signer"), s.keeps("short form: this proposal")
        fits = [v for (i, k, w, p), v in held.items() if k == NOT and w == view and (i == signer or not mine) and (p == proposal or not here)]
        m = n.digest(s.disk["dom"], FIN, view, proposal)
        fits = [v for v in fits if n.commit(m, x) == v["h"]] if s.keeps("short form: the test of x") else fits
        if not fits or len(x) != 32:
            raise Refused("short form")
        v = fits[0]
        return s.took(dict(signer=signer, kind=FIN, view=view, proposal=proposal, sig=v["sig"], x=x, h=n.commit(n.digest(s.disk["dom"], NOT, view, v["proposal"]), v["x"])))

    def bare(s, signer, v):
        """A judge that takes a signature with both halves for a vote of either kind."""
        if v["kind"] == NUL:
            return s.verify(**dict(v, signer=signer))
        n, pk = s.net, s.listed(signer)
        own = [n.commit(n.digest(s.disk["dom"], k, v["view"], v["proposal"]), v["x"]) for k in (NOT, FIN)]
        return n.passes(pk, PAIRS, own[0] + v["h"], v["sig"]) or n.passes(pk, PAIRS, v["h"] + own[1], v["sig"])


def chain(I, q, i, a, b, y):
    for j in range(a, b):
        y = shake(24, I, u32(q), u16(i), bytes([j]), y)
    return y


def digits(Q, kind=W4):
    w, p, ls = kind
    coef = lambda S, count: [S[i * w // 8] >> 8 - w - i * w % 8 & (1 << w) - 1 for i in range(count)]
    a = coef(Q, 192 // w)
    return a + coef(u16(sum((1 << w) - 1 - d for d in a) << ls), p - len(a))


def start(I, q, i, seed): return shake(24, I, u32(q), u16(i), b"\xff", seed)
def hashed(I, q, C, m): return shake(24, I, u32(q), b"\x81\x81", C, m)
def ends(I, q, z): return shake(24, I, u32(SEG + q), b"\x82\x82", shake(24, I, u32(q), b"\x80\x80", *z))
def lms_node(I, r, a, b): return shake(24, I, u32(r), b"\x83\x83", a, b)
def token_node(I, r, a, b): return flow(24, "node", I, r, a, b)


def tree(I, leaves, node):
    t = dict(zip(range(SEG, 2 * SEG), leaves))
    for r in range(SEG - 1, 0, -1):
        t[r] = node(I, r, t[2 * r], t[2 * r + 1])
    return t


def path(t, q): return [t[(SEG + q >> k) ^ 1] for k in range(3)]


def climb(I, q, y, way, node):
    r = SEG + q
    for x in way:
        y, r = node(I, r // 2, *((x, y) if r & 1 else (y, x))), r // 2
    return y


class Trees:
    """The keys of one segment. The adversary builds its own from seeds that it picks."""

    def __init__(t, n, I, seed):
        t.I, t.seed = I, seed
        t.tokens = [flow(24, "token", seed, I, q if n.on("a token reads its position") else None) if n.on("a tag for each kind of value") else start(I, q, 0, seed) for q in range(SEG)]
        t.lms = tree(I, [ends(I, q, [chain(I, q, i, 0, 15, start(I, q, i, seed)) for i in range(51)]) for q in range(SEG)], lms_node)
        t.nul = tree(I, [n.leaf(I, q, x) for q, x in enumerate(t.tokens)], token_node)

    def sign(t, q, C, m): return dict(q=q, type="w4", C=C, y=[chain(t.I, q, i, 0, d, start(t.I, q, i, t.seed)) for i, d in enumerate(digits(hashed(t.I, q, C, m)))], path=path(t.lms, q))
    def null(t, q): return dict(I=t.I, token=t.tokens[q], q=q, path=path(t.nul, q))


class Hashed(Validator):
    def wake(s):
        super().wake()
        s.records, s.trees, s.notes, s.ahead, s.mark = {}, {}, {}, None, (0, 0)
        s.secrets = {} if s.keeps("the secret stays in memory") else dict(s.disk.get("secrets", {}))
        for r in [r for x in s.disk["lists"].values() for r in x["records"]]:
            s.records.setdefault((r["signer"], r["segment"]), []).append(r)

    def wipe(s):
        if s.keeps("the secret goes with the key"):
            s.secrets, s.ahead = {}, None
        s.trees = {} if s.keeps("seeds go with the secret") else {t.I: t for t in s.trees.values()}

    @step("below", "by?")
    def prune(s, below, by="engine"):
        s.need(the_mark_from_the_engine=by == "engine", the_mark_rises=below >= s.mark)
        s.mark, s.notes = below, {w: m for w, m in s.notes.items() if w >= below}
        return True

    @step()
    def prepare(s):
        """Before the domain is fixed. Under the rule this name serves nothing."""
        s.ahead = s.fresh()
        return flow(32, "name", s.ahead)

    def enter(s, dom, keys, index, former=()):
        super().enter(dom, keys, index, former)
        if s.keeps("a secret serves one domain"):
            s.secrets = {}
        if s.keeps("the secret follows the domain"):
            s.ahead = None
        s.records, s.trees, s.notes, s.mark = {}, {}, {}, (0, 0)

    def secret(s, view):
        k = view[0] if s.keeps("a secret serves one epoch") else None
        if k not in s.secrets:
            s.secrets[k], s.ahead = s.ahead or s.fresh(), None
        if not s.keeps("the secret stays in memory"):
            s.disk["secrets"] = dict(s.secrets)
        return s.secrets[k]

    def held(s, view):
        n, d, seg, x = s.net, s.disk, s.net.segment(view), s.secret(view)
        if (x, seg) not in s.trees:
            I = n.ident(d["dom"], d["index"], d["keys"][d["index"]], seg, flow(32, "name", x))
            s.trees[x, seg] = Trees(n, I, flow(24, "seed", x, I))
        return s.trees[x, seg]

    @step("view", "by?")
    def open(s, view, by="engine"):
        s.need(the_segment_from_the_engine=by == "engine")
        return s.opened(view)

    def opened(s, view):
        t, n = s.held(view), s.net
        r = dict(segment=n.segment(view), I=t.I, first=t.lms[1], second=t.nul[1])
        r.update(signer=s.disk["index"], sig=s.body(ROOTS if n.on("contexts of roots and votes") else VOTES, n.roots(s.disk["dom"], s.disk["index"], r)))
        if s.keeps("own roots stand in the journal") and r not in s.disk["roots"]:
            s.disk["roots"].append(r)
        return dict(r, name=flow(32, "name", s.secret(view)))

    @step("signer", "segment")
    def ask_roots(s, signer, segment):
        if not s.keeps("a request for roots is answered"):
            return []
        out = [r for r in s.disk["roots"] if (r["signer"], r["segment"]) == (signer, segment)] + s.records.get((signer, segment), [])
        if not out and signer == s.disk["index"] and not s.keeps("a request for roots forms nothing"):
            return [s.opened((segment[0], segment[1] * SEG))]
        return out

    @step("view")
    def wants(s, view):
        """The requests that leave after a restart."""
        return [dict(signer=i, segment=s.net.segment(view)) for i in range(len(s.disk["keys"]))] if s.keeps("it asks again after a restart") else []

    def carry(s, entries):
        held = s.disk["roots"] + [r for rs in s.records.values() for r in rs]
        fits = [r for e in entries if "I" in e for r in held if (r["signer"], r["segment"], r["I"]) == (e["signer"], s.net.segment(e["view"]), e["I"])]
        return fits if s.keeps("records travel") else []

    def carried(s, records):
        for r in records:
            if s.keeps("carried records pass take roots"):
                s.take_roots(**r)
            else:
                s.records.setdefault((r["signer"], r["segment"]), []).append(r)

    def form(s, kind, view, prop):
        n, d, q = s.net, s.disk, view[1] % SEG
        s.need(nothing_below_the_mark=view >= s.mark)
        if kind == NUL:
            return s.held(view).null(q)
        m = n.digest(d["dom"], NOT, view, prop)
        if kind == FIN and s.notes.get(view) != m and s.keeps("u only on the noted digest"):
            return {"sig": s.body(VOTES, n.digest(d["dom"], FIN, view, prop))}
        s.need(one_digest_for_a_view=s.notes.setdefault(view, m) == m)
        t = s.held(view)
        u = flow(24, "u", t.seed, t.I, m if n.on("u reads the digest") else None)
        e = n.e(m, d["index"], t.I, u)
        text = flow(48, "text", m, e)
        C = flow(24, "C", t.seed, t.I, view, text) if s.keeps("a repeat sends the same bytes") else s.fresh(24)
        out = dict(I=t.I, lms=t.sign(q, C, text))
        return dict(out, u=u) if kind == FIN else dict(out, e=e, **({} if s.keeps("u stays at a notarize vote") else {"u": u}))

    @step("signer", "segment", "I", "first", "second", "sig", "name?", "key?")
    def take_roots(s, signer, segment, I, first, second, sig, name=None, key=None):
        n, r, pk = s.net, dict(segment=segment, I=I, first=first, second=second), s.listed(signer, key)
        if len(I) != n.ilen or len(first) != 24 or len(second) != 24:
            raise Refused("fields")
        s.need(signed_roots=lambda: n.passes(pk, ROOTS if n.on("contexts of roots and votes") else VOTES, n.roots(s.disk["dom"], signer, r), sig))
        r.update(signer=signer, sig=sig)
        if r not in s.records.setdefault((signer, segment), []):
            s.records[signer, segment].append(r)
        return True

    @step("signer", "kind", "view", "proposal", "sig?", "key?", "I?", "e?", "u?", "lms?", "token?", "q?", "path?")
    def verify(s, signer, kind, view, proposal, key=None, **v):
        n, dom = s.net, s.disk["dom"]
        s.need(one_of_three_kinds=kind in (NOT, FIN, NUL))
        if not shaped(kind, view, proposal):
            raise Refused("fields")
        pk, vote = s.listed(signer, key), dict(v, signer=signer, kind=kind, view=view, proposal=proposal)
        if v.keys() == {"sig"}:
            s.need(stock_signature=lambda: n.passes(pk, VOTES, n.digest(dom, kind, view, proposal), v["sig"]))
            return s.took(vote)
        s.need(fields_follow_from_the_kind=v.keys() - ({"e"} if kind == FIN else set()) == SHAPE.get(kind))
        if not SHAPE.get(kind, SHAPE[FIN]) <= v.keys() or any(len(v.get(k, bytes(24))) != 24 for k in ("e", "u", "token")):      # the tests below read these fields
            raise Refused("fields")
        mine, here = s.keeps("a record of this signer"), s.keeps("a record of this segment")
        fits = [r for (i, g), rs in s.records.items() for r in rs if r["I"] == v["I"] and (i == signer or not mine) and (g == n.segment(view) or not here)]
        if not fits:
            raise Refused("no record")
        q = v["q"] if kind == NUL else v["lms"]["q"]
        s.need(the_position_is_formed=q == view[1] % SEG)
        if kind == NUL:
            s.need(path_of_the_token=lambda: len(v["path"]) == 3 and any(climb(r["I"], q, n.leaf(r["I"], q, v["token"]), v["path"], token_node) == r["second"] for r in fits))
            return s.took(vote)
        L, m = v["lms"], n.digest(dom, NOT, view, proposal)
        s.need(types_are_formed=L["type"] == "w4")
        e = v["e"] if kind == NOT or not s.keeps("e is formed to finalize") and "e" in v else n.e(m, signer, v["I"], v["u"])
        kind_, I = TYPES[L["type"]], v["I"]
        top = lambda: climb(I, q, ends(I, q, [chain(I, q, i, d, (1 << kind_[0]) - 1, y) for i, (d, y) in enumerate(zip(digits(hashed(I, q, L["C"], flow(48, "text", m, e)), kind_), L["y"]))]), L["path"], lms_node)
        s.need(LMS_signature=lambda: len(L["y"]) == kind_[1] and len(L["path"]) == 3 and top() in [r["first"] for r in fits])
        return s.took(vote)

    def bare(s, signer, v): return s.verify(**dict(v, signer=signer))
