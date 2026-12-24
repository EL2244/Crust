"""The side agreement of a window: voters that take messages, a disk for each, and a client of the chain.

The steps, their order, the signed strings, the record with its tags and the counter on begun windows are played. Signatures and hashes are ideal, and strings are compared as tuples of fields, with no lengths.
The test of a value is ideal too: the net lists the pairs of dealer and digest that count under a name, and evidence names the dealers whose words it shows. Of the file of a window, only the mark and the decided value are kept.
"""
from _inputs_kit import *

KINDS = ("notarize", "nullify", "finalize")


def disk(n): sk, vk = n.pair("sig"); return dict(sk=sk, vk=vk, tagkey=n.rng.bytes(32), begun=0, file={}, side={})


class Voter(Party):
    def __init__(s, n, i, d, cid, keys, w, corrupt=False):
        super().__init__(n, i, corrupt)
        s.i, s.d, s.cid, s.keys, s.w, s.N, s.f = i, d, cid, keys, w, len(keys), (len(keys) - 1) // 3
        s.T, s.turn, s.cast, s.certs, s.blocks, s.pool, s.entered, s.fin, s.decided, s.value, s.kept = 2 * s.f + 1, 1, {}, {}, {}, {}, None, None, None, None, ()
        s.crash, s.unwritten = False, None
        s.load()

    # strings and digests
    def string(s, kind, turn, dg):
        ctx = "side" if s.keeps("own context") else "chain"
        kind = kind if kind == "nullify" or s.keeps("kind in the string") else "finalize"
        return (ctx + "/" + kind, s.cid if s.keeps("cid in the string") else b"", s.w if s.keeps("window in the string") else 0, turn if s.keeps("turn in the string") else 0, dg)
    def digest(s, b): return H("side block", (s.cid, s.w) if s.keeps("name in the digest") else 0, b["turn"] if s.keeps("turn in the digest") else 0, b["value"] is None, b["value"] or b["parent"])
    def form(s, b): return (b["value"] is None) != (b["parent"] is None) or not s.keeps("a value or a parent")
    def judge(s, v, evidence=()): return v is not None and all(p in s.kept or p in evidence for p, _ in v[:-1]) and v[-1] == (s.cid, s.w) and len(v) == s.T + 1 and rising([p for p, _ in v[:-1]]) and all((s.cid, s.w, p, pi) in s.net.counts for p, pi in v[:-1])
    def leader(s, turn): return (turn - 1) % s.N + 1

    # the record
    def write(s, kind, *x):
        r = s.d["side"].setdefault(s.w, []); r.append([kind, wire(x), H(s.d["tagkey"], s.i, s.cid, s.w, r[-1][2] if r else b"", kind, x)])
    def sound(s, r): return all(e[2] == H(s.d["tagkey"], s.i, s.cid, s.w, r[k - 1][2] if k else b"", e[0], e[1]) for k, e in enumerate(r))
    def begin(s, crash=False):
        """The party begins the window. With crash, it stops after the write that raises the counter."""
        if s.w < s.d["begun"]: return
        first = s.keeps("first entry before the file")
        if first: s.write("first")
        s.d["file"][s.w], s.d["begun"] = dict(mark=False, base=None), s.w + 1
        if not first and not crash: s.write("first")
    def load(s):
        r, file = s.d["side"].get(s.w), s.d["file"].get(s.w)
        bad = r is None or s.keeps("tags on the record") and not s.sound(r)
        if bad and file and not file["mark"] and s.keeps("a lost record loses the window"): del s.d["file"][s.w]; file = None
        if bad: s.d["side"].pop(s.w, None)
        s.decided = file and file["base"]
        for kind, x, _ in [] if bad else r:
            if kind == "vote": s.cast[x[0], x[1]] = x[2:]; s.pool.setdefault(x[:3], {})[s.i] = x[3]
            if kind == "cert": s.certs[x[0]["kind"], x[0]["turn"]] = s.entered = x[0]; s.turn = max(s.turn, x[0]["turn"] + 1)
            if kind == "blocks": s.blocks.update({s.digest(b): b for b in x[0]})
            if kind == "fin": s.fin = x[0]
    def close(s): s.d["file"][s.w] = dict(mark=True, base=None); s.d["side"].pop(s.w, None); s.cast, s.fin, s.decided, s.turn, s.certs, s.pool = {}, None, None, 1, {}, {}
    def alive(s): file = s.d["file"].get(s.w); s.need(begun=file is not None, not_closed=not (file and file["mark"]))
    def active(s): s.alive(); s.need(stops=s.fin is None)

    def chain(s, dg, more=()):
        """The blocks from dg down to the one with no parent, each under its digest."""
        have, out = dict(s.blocks), []
        for b in more:
            if s.keeps("digests of blocks"): have[s.digest(b)] = b
        more = list(more)
        while dg is not None:
            b = have.get(dg) if s.keeps("digests of blocks") or not more else more.pop(0)
            if b is None or len(out) > 50 or not s.form(b): return None
            out.append(b); dg = b["parent"]
        return out
    def vote(s, kind, turn, dg, blocks=()):
        """If crash is set, the process stops as soon as the vote has left."""
        sig = s.net.sign(s.d["sk"], *s.string(kind, turn, dg))
        if s.unwritten and turn > s.unwritten["turn"]: s.write("cert", s.unwritten); s.unwritten = None
        if s.keeps("blocks are written"): s.write("blocks", blocks)
        if s.keeps("a vote is written first") or not s.crash: s.write("vote", kind, turn, dg, sig)
        s.cast[kind, turn] = (dg, sig); s.pool.setdefault((kind, turn, dg), {})[s.i] = sig
        return dict(kind=kind, turn=turn, digest=dg, signer=s.i, sig=sig)
    def passes(s, c, kind, turn, dg):
        """A certificate for a kind, turn and digest that the party names."""
        if not c: return False
        who = [j for j, _ in c["votes"]]
        ok = all(s.net.valid(s.keys[j - 1], sig, *s.string(kind, turn, dg)) if 1 <= j <= s.N else False for j, sig in c["votes"])
        return (ok or not s.keeps("signatures in a certificate")) and (len(set(who)) == len(who) or not s.keeps("distinct signers")) and len(who) >= (s.T if s.keeps("T signers") else s.T - 1)

    # steps
    def hold(s, kept):
        """The caller: the dealers that count on the words which the party keeps."""
        s.kept = tuple(kept); s.value = s.value or s.first()
    def first(s): return tuple((p, H("header", s.cid, s.w, p)) for p in sorted(s.kept[:s.T])) + ((s.cid, s.w),) if len(s.kept) >= s.T else None
    @step()
    def propose(s):
        s.active(); s.need(started=s.value is not None)
        if s.leader(s.turn) != s.i: raise Refused("no turn")
        if ("notarize", s.turn) in s.cast and s.keeps("one proposal"):
            b = s.blocks.get(s.cast["notarize", s.turn][0]); below = b and s.chain(b["parent"]); t = below[0]["turn"] if below else 0
        else:
            t = s.turn - 1
            while t and ("notarize", t) not in s.certs and ("nullify", t) in s.certs: t -= 1
            c = s.certs.get(("notarize", t)); b = dict(turn=s.turn, value=None if c else s.first() if s.keeps("the value is formed anew") else s.value, parent=c and c["digest"]); below = s.chain(b["parent"])
        c = s.certs.get(("notarize", t))
        if below is None or t and not c or not (b["value"] or c) or any(("nullify", u) not in s.certs for u in range(t + 1, s.turn)): raise Refused("lacks a part")
        s.blocks[s.digest(b)] = b; v = s.vote("notarize", s.turn, s.digest(b), [b] + below)
        return dict(block=b, signer=s.i, sig=v["sig"], below=below, parent=c, gaps={u: s.certs["nullify", u] for u in range(t + 1, s.turn)}, evidence=s.kept)
    @step("block", "signer", "sig", "below", "parent", "gaps", "evidence")
    def proposal(s, block, signer, sig, below, parent, gaps, evidence):
        """Certificates that come with a proposal are taken first, as messages of their own. A finalize vote that this brings leaves with the next repeat."""
        s.active(); b, dg = block, s.digest(block); t, root = b["turn"], b["parent"] is None
        if not root and parent: s.certificate(kind="notarize", turn=parent["turn"], digest=b["parent"], votes=parent["votes"], blocks=below)
        for u, c in sorted(gaps.items()): s.certificate(kind="nullify", turn=u, digest=None, votes=c["votes"], blocks=[])
        s.need(own_turn=t == s.turn, leader=signer == s.leader(t), a_value_or_a_parent=s.form(b), signature_on_a_proposal=s.net.valid(s.keys[signer - 1], sig, *s.string("notarize", t, dg)))
        if s.cast.get(("notarize", t), (dg,))[0] == dg and ("notarize", t) in s.cast: return dict(kind="notarize", turn=t, digest=dg, signer=s.i, sig=s.cast["notarize", t][1])
        s.need(one_notarize=("notarize", t) not in s.cast)
        low = 0 if root else parent["turn"]; gap = lambda: all(s.passes(gaps.get(u) or s.certs.get(("nullify", u)), "nullify", u, None) for u in range(low + 1, t))
        if root: s.need(a_value_is_judged=s.judge(b["value"], evidence), no_parent_needs_all_turns_nullified=gap)
        else: s.need(parent_below=low < t, parent_notarized=lambda: s.passes(parent, "notarize", low, b["parent"]), turns_between_nullified=gap)
        under = s.chain(b["parent"], below); s.need(blocks_before_are_held=under is not None)
        if root and s.value is None: s.value = b["value"]
        s.blocks.update({s.digest(x): x for x in [b] + (under or [])}); s.pool.setdefault(("notarize", t, dg), {})[signer] = sig
        return s.vote("notarize", t, dg, [b] + (under or []))
    @step("turn?")
    def timeout(s, turn=None):
        """The timer of the turn. With the field turn, a message asks for the vote in the own turn."""
        s.active(); s.need(started=s.value is not None, only_the_timer=turn is None); t = s.turn
        if turn not in (None, t): raise Refused("no turn")
        s.need(no_nullify_after_finalize=("finalize", t) not in s.cast)
        if ("nullify", t) in s.cast: return dict(kind="nullify", turn=t, digest=None, signer=s.i, sig=s.cast["nullify", t][1])
        return s.vote("nullify", t, None)
    @step("kind", "turn", "digest", "signer", "sig")
    def take_vote(s, kind, turn, digest, signer, sig):
        s.alive(); s.need(signature_on_a_vote=1 <= signer <= s.N and s.net.valid(s.keys[signer - 1], sig, *s.string(kind, turn, digest)), votes_near_the_turn=kind in KINDS and 1 <= turn <= s.turn + 1)
        s.need(one_vote_of_a_signer=not any(signer in p for (k, u, dg), p in s.pool.items() if (k, u) == (kind, turn) and dg != digest))
        p = s.pool.setdefault((kind, turn, digest), {}); p.setdefault(signer, sig)
        return dict(kind=kind, turn=turn, digest=digest, votes=sorted(p.items())) if len(p) >= s.T else None
    @step("kind", "turn", "digest", "votes", "blocks")
    def certificate(s, kind, turn, digest, votes, blocks):
        s.active(); c = dict(kind=kind, turn=turn, digest=digest, votes=votes)
        if not s.passes(c, kind, turn, digest) and (kind != "notarize" or s.keeps("finalize needs a notarization")): raise Refused("certificate")
        under = None if kind == "nullify" else s.chain(digest, blocks)
        if kind == "finalize":
            if under is None: raise Refused("lacks a block")
            if s.keeps("the finalization is written"): s.write("blocks", under); s.write("fin", c)
            s.blocks.update({s.digest(x): x for x in under}); s.blocks.setdefault(digest, under[0]); s.fin, s.under = c, under
            s.decided = s.decided or (under[-1]["value"] if s.keeps("the first block decides") or under[0]["value"] is None else under[0]["value"])  # a decided value stays
            if s.w in s.d["file"]: s.d["file"][s.w]["base"] = s.decided
            return None
        if kind == "notarize": s.need(blocks_before_are_held=under is not None); s.blocks.update({s.digest(x): x for x in under or []})
        true = s.passes(c, kind, turn, digest)
        if true and (kind, turn) not in s.certs:
            s.certs[kind, turn] = c
            if turn >= s.turn:
                if s.keeps("the certificate of a turn is written"):
                    if s.keeps("written before the finalize vote"): s.write("cert", c)
                    else: s.unwritten = c
                if under and s.keeps("blocks are written"): s.write("blocks", under)
                s.turn, s.entered = turn + 1, c
        if kind == "notarize" and s.cast.get(("finalize", turn), (0,))[0] != digest:
            s.need(one_finalize=("finalize", turn) not in s.cast, no_finalize_after_nullify=("nullify", turn) not in s.cast)
            return s.vote("finalize", turn, digest, under or [])
    @step()
    def repeat(s):
        """What the party sends again: its votes, its certificates, and the finalization with its blocks."""
        if s.fin: return [s.fin | dict(blocks=s.chain(s.fin["digest"]) or s.under)] if s.keeps("the finalization is served") else []
        s.active()
        certs = [c | dict(blocks=s.chain(c["digest"]) or []) for c in s.certs.values()]
        return certs + [dict(kind=k, turn=t, digest=dg, signer=s.i, sig=sig) for (k, t), (dg, sig) in s.cast.items()]
    @step("digest")
    def serve(s, digest): s.alive(); return s.blocks.get(digest)


def client_seed(n, cid, keys, view, seed, block, votes):
    """A client of the chain reads a seed from T finalize votes."""
    T = 2 * ((len(keys) - 1) // 3) + 1
    return len({j for j, _ in votes}) >= T and all(1 <= j <= len(keys) and n.valid(keys[j - 1], sig, "chain/finalize", cid, view, seed, block) for j, sig in votes)
