#!/usr/bin/env python3
"""A toy of the early order and the late check (proofs/glaze-lasting-pool.md) on messages, with plays against the tests of its tables.
Run: python3 lasting_late_toy.py   (from code/calc/variants; needs numpy; two to four minutes)

It holds the late form with the plain and the tossed proof, the early order in the main form, key blocks and merged blocks, for four signers with T = 4 or 3.
Real: the program of a coin modulo P on a chain of 6, spare sums, lanes, links, claims, the order of steps, the states of blocks and groups, and what each hash holds.
Ideal: the engine, which fixes all totals at the reply of round 1, Check and the final check, which read the true slots, commitments and proofs. There are no tags, marks or rotations, and the tossed form has no early toss and strings that bind nothing.
A score is a small secret, and nothing is signed. kappa is one residue under one blind. A kappa out of range proves each score within 0.7 nat of the true one, where the relation allows one such score, at a random place, in one attempt of seven.
Plays that try strings or secrets take weights below 8 in place of P, and the play on the plain step Weigh takes them below 4.
A play works if all honest signers answer under one label on a false coin, on a total outside the window or on two messages, or if the view gives a hidden value.
The last lines show that each play of an idle row works once further rules are dropped, that two plays work just if their guess is right, what two proofs show of a row of a key block, and what failed calls spend under all rules.
"""
import functools
import random
import sys
from itertools import product

from _inputs_kit import H, Net, Party, Refused, controls, flow, step
from _lasting_late import *
from _lasting_program import *

CHAIN, POINTS, K, BLOCKS, GROUPS, S = 6, 128, 5, 2, 2, (0, 1, 2, 3)
SRC, MASKS = squares(CHAIN, POINTS)
NAT = round(LN2 / 0.6931471805599453)
LEVEL, WIDTH, SPREAD, REACH, RANGE = round(1.2 * NAT), 2 * NAT, NAT // 20, 7 * NAT // 10, 1000
COINS = range(K * BLOCKS)
inside = lambda v, room=0: (v - LEVEL + room) % P < WIDTH + 2 * room
field = lambda *a: words(H(*a), "f", 1)[0]
add_up = lambda rows: [sum(x) % P for x in zip(*rows)]
each = lambda *lists: all(len(x) == len(S) for x in lists)
shaped = lambda links, eps=None: [len(x) for x in links] == [LINK] * len(S) and (eps is None or [len(x) for x in eps] == [SRC + MASKS] * LANES)


class World(Net):
    """The ideal engine, commitments and proofs."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.r, n.shares, n.move, n.nodes, n.blocks, n.sent, n.moved, n.fixed = random.Random(seed), {}, {}, {}, {}, {}, [], False
        n.small = n.small_link = P      # bounds on the weights of lanes and of links, which some plays lower
        n.keys, n.said = {(i, j): n.rng.bytes(32) for i in S for j in S if i < j}, set()

    def share(n, i, x):
        if "spare slots for each lane" in n.drop:
            x = ("sq", ("r", x[1][1], 0, x[1][3])) if x[0] == "sq" and x[1][0] == "r" else ("r", x[1], 0, x[3]) if x[0] == "r" else x
        if x not in n.shares:
            rest = [n.r.randrange(P) for _ in S]
            n.shares[x] = ((n.total(x[1]) ** 2 - sum(rest[1:]) + n.move.get(x, 0)) % P, *rest[1:]) if x[0] == "sq" else tuple(rest)  # rank 0 takes the returned slot
        return n.shares[x][i]

    def bump(n, j, x, by):
        """A cheater moves its share of a slot. This works until the least honest party takes the sums of samples."""
        if not n.fixed:
            n.share(j, x)
            n.shares[x] = tuple((v + by * (i == j)) % P for i, v in enumerate(n.shares[x]))
            n.moved.append((j, x, by))

    sums = lambda n: H("sums", n.moved)
    total = lambda n, x: sum(n.share(i, x) for i in S) % P
    own = lambda n, i, f: sum(c * ((i == 0) if x is None else n.share(i, x)) for x, c in f.items()) % P
    true = lambda n, f: sum(c * (1 if x is None else n.total(x[1]) ** 2 if x[0] == "sq" else n.total(x)) for x, c in f.items()) % P
    chi = lambda n, seed, lanes, size: [[w % n.small for w in words(seed, "chi %d" % l, size)] for l in range(lanes)]
    link = lambda n, seed, k: [w % n.small_link for w in words(seed, "link %d" % k, LINK)]

    def pad(n, i, *label, among=S):
        return sum(field(n.keys[min(i, j), max(i, j)], label) * (1 if i < j else -1) for j in among if j != i) % P

    def bits(n, k):
        b = [int(n.total(("s", k, i)) < P // 2) for i in range(SRC)]
        return next((i for i in range(CHAIN) if not b[i]), CHAIN), sum(x << i for i, x in enumerate(b[CHAIN:]))

    def commit(n, table, *values):
        name = n.rng.bytes(16)
        table[name] = values
        return name

    def key_holds(n, digest, i, tie, t):
        who, kappa, nu = n.blocks.get(digest, (None, 0, 0))
        return who == i and 0 <= kappa < RANGE and (nu + tie * kappa - t) % P == 0


def turn(after, *fields):
    """A step of the session. It follows the step named first and answers once, the program once for each of its rounds. A refusal ends the session."""
    def mark(f):
        @step(*fields)
        @functools.wraps(f)
        def run(s, **msg):
            s.need(a_refusal_ends_the_session=not s.failed)
            s.failed = True
            if after not in s.done:
                raise Refused("order of steps")
            s.need(one_answer=not (s.ready if f.__name__ == "program" else f.__name__ in s.done))
            s.done.add(f.__name__)
            out = f(s, **msg)
            s.failed = False
            return out
        return run
    return mark


class Signer(Party):
    lanes = LANES

    def __init__(s, net, i, t=4, merged=False):
        super().__init__(net, i)
        s.i, s.merged, s.ring = i, merged, [(i - d) % len(S) for d in range(1, t)]
        s.state, s.calls, s.called, s.spent, s.known, s.theta, s.scores, s.content, s.ctilde, s.t = {}, {}, set(), set(), {k: {} for k in COINS}, {}, {}, {}, {}, {}
        s.summed, s.ready, s.over, s.keyed, s.failed, s.done = None, False, False, False, False, {None}

    def label(s, rule, *parts): return parts if s.keeps(rule) else ()
    def padded(s, rule, f, *label): return (s.net.own(s.i, f) + (s.net.pad(s.i, *label) if s.keeps(rule) else 0)) % P
    masks, leaves = BLOCKS, lambda s: {k: (s.e[k], s.mu[k // K]) for k in COINS}
    statement = lambda s, j, k, score: H(s.label("content in the statement", s.content[k // K]), s.label("challenge in the statement", s.ctilde[k]), s.dg_of(k), j, k, score)
    dg_of = lambda s, k: s.calls[k // K]["dg"]

    def takes(s, b, now, then, once=None):
        """A step on a block takes its state. The next state stands once the step has passed, so a later failure spends the block. once names the test that the step has not passed before."""
        s.need(a_refusal_ends_the_session=not s.failed)
        if s.state.get(b) not in (now, then if once else now):
            raise Refused("state of the block")
        s.need(**{once: s.state[b] == now} if once else {})
        s.state[b] = "done" if s.keeps("a failure spends the block") else then

    @turn(None, "sid")
    def upload(s, sid):
        n = s.net
        s.keeps("spare slots for each lane")  # a rule of the layout, which the engine reads
        s.sid, s.secret, s.later = sid, s.fresh(), [s.fresh() for _ in range(BLOCKS)]
        s.kappa, s.nu, s.blind = n.r.randrange(RANGE), n.r.randrange(P), n.r.randrange(P)
        s.e = {k: s.padded("pads on coins", {("u", k): 1}, sid, "e", k) for k in COINS}
        s.mu = {b: [s.padded("pads on coins", {("mu", b, j): 1}, sid, "mu", b, j) for j in range(LINK)] for b in range(s.masks)}
        s.entry = (n.commit(n.nodes, s.i, s.leaves(), s.kappa, s.nu, s.merged), None if s.merged else n.commit(n.blocks, s.i, s.kappa, s.nu), H(sid, s.i, s.secret), tuple(H(sid, s.i, b, x) for b, x in enumerate(s.later)))
        return dict(entry=s.entry)

    @turn("upload", "entries")
    def lists(s, entries):
        """An entry holds the leaves, the digest of the key block, the commitment for Toss and those to the call secrets. The first and the last field stand for the nodes."""
        s.need(counts_of_lists=each(entries), own_node=entries[s.i][::3] == s.entry[::3], own_commitment=entries[s.i][1:3] == s.entry[1:3])
        s.entries = entries
        return {}

    @turn("lists", "sums")
    def take(s, sums):
        assert sums == s.net.sums()
        s.summed, s.net.fixed = sums, s.net.fixed or s.i == min(s.net.honest)
        return {}

    @turn("lists")
    def toss(s):
        s.need(toss_after_the_sums=s.summed is not None)
        s.dg = H(getattr(s, "dg", s.sid), s.entries, s.label("sums in the digest", s.summed))
        return dict(secret=s.secret)

    @turn("toss", "secrets")
    def tossed(s, secrets):
        s.need(counts_of_lists=each(secrets), own_secret=secrets[s.i] == s.secret, secrets_open=all(H(s.sid, j, x) == e[2] for j, x, e in zip(S, secrets, s.entries)))
        s.seed = H(s.dg, secrets)
        s.weights, s.tie = {k: s.net.link(s.seed, k) for k in COINS}, words(s.seed, "tie", len(S))
        return {}

    @step("block", "message")
    def score(s, block, message):
        s.takes(block, None, None)
        s.state[block], s.content[block] = "scored", H(s.sid, s.seed, block, message)
        for k in range(block * K, block * K + K):
            s.ctilde[k] = H("challenge", s.seed, k, message)
            s.theta[k] = s.net.r.randrange(-SPREAD, SPREAD + 1)
            s.scores[k] = (s.e[k] + s.theta[k]) % P
        return dict(scores={k: s.scores[k] for k in range(block * K, block * K + K)})

    @turn("tossed", "values", "spares")
    def program(s, values, spares):
        """The first reply holds the opened squares, and each later one the sums of the last openings. The spare sums come with the first sums."""
        s.dg, due = H(s.dg, values, spares), hasattr(s, "opened") and not any(s.known.values())
        s.need(spare_sums_with_the_first_sums=[len(x) for x in spares or []] == [LANES] * GROUPS * due)
        if not hasattr(s, "opened"):
            s.need(squares=all(x and residue(x) for v in values.values() for x in v))
            s.opened, s.spares, more = values, None, [[s.padded("pads on openings", s.sum_form(g, l), s.dg, "c", g, l) for l in range(LANES)] for g in range(GROUPS)]
        else:
            s.need(counts_of_openings=all(values[k].keys() == s.waiting[k].keys() for k in COINS))
            for k in COINS:
                s.known[k].update(values[k])
            s.spares, more = s.spares or spares, None
        forms = {k: {j: f for j, f in coin(k, CHAIN, POINTS, False, s.opened[k], s.known[k]).items() if j not in s.known[k]} for k in COINS}
        s.waiting, s.ready = forms, not any(forms.values())
        return dict(shares={k: {j: s.padded("pads on openings", f, s.dg, k, j) for j, f in forms[k].items()} for k in COINS}, spares=more)

    def sum_form(s, g, l):
        f = spare(g, l, SRC, MASKS)
        return f if s.keeps("mask on the spare sum") else {x: c for x, c in f.items() if x[0] == "sq"}

    def own_key(s, view):
        """t and the proof on the key block, which opens one point of a line through kappa. They leave once. The point follows from the digest and from a statement on the toss seed, the party and t."""
        if s.merged or s.keyed and s.keeps("one proof on the key block"):
            return None
        s.keyed, at = True, field(s.entry[1], s.seed, s.i, None if s.keeps("no call in the key statement") else view)
        return (s.nu + s.tie[s.i] * s.kappa) % P, s.entry[1], at, (s.kappa + s.blind * at) % P

    def begin(s, k, group, scores, last, zero):
        b = k // K
        s.need(counts_of_lists=each(scores), ready=s.ready and not s.over, group_not_called=group in range(GROUPS) and group not in s.called)
        s.takes(b, "scored", "proved", "one proof on a block")
        s.called.add(group)
        s.known[k].setdefault(MASKS, 0)  # with no test for a ready pool, a missing value reads as zero
        last = s.known[k][MASKS] if s.keeps("last from memory") or last is None else last
        s.need(own_score=scores[s.i] == s.scores[k], window=inside(last + sum(scores)))
        c = s.calls[b] = dict(k=k, b=b, group=group, scores=scores, dg=s.dg, view=H(s.content[b], s.label("digest in the view", s.dg), k, group, scores))
        c["made"] = lanes(k, group, CHAIN, POINTS, False, s.opened[k], s.known[k], c["view"], zero=zero and not s.keeps("weights formed"))
        c["link"] = [(m + w * s.e[k]) % P for m, w in zip(s.mu[b], s.weights[k])]
        s.state[b] = "proved"
        s.net.said.add(s.statement(s.i, k, s.scores[k]))
        return c, dict(link=c["link"], eps=[[s.padded("pads on differences", f, c["view"], l, i) for i, f in enumerate(x["eps"])] for l, x in enumerate(c["made"])])

    @step("k", "group", "scores", "last?", "zero?")
    def prove(s, k, group, scores, last=None, zero=False):
        c, out = s.begin(k, group, scores, last, zero)
        return dict(out, key=s.own_key(c["view"]))

    def found(s, c, links, eps):
        gone = [x for x in ("eps", "link", "lane") if not s.keeps("claims on " + x)]
        out = claims(c["k"], c["b"], c["group"], CHAIN, POINTS, False, c["made"], eps, s.spares[c["group"]], add_up(links), s.weights[c["k"]], gone)
        return out if s.keeps("mask on the spare sum") else [({x: w for x, w in f.items() if x is None or x[0] != "v"}, t) for f, t in out]

    second = lambda s, c, links, eps, *more: H(c["view"], links if s.keeps("shares in the second view") else add_up(links), s.label("sums in the second view", eps), more)
    hashed = lambda s, c, vw, found: H(vw, s.label("claims in the lanes", c["group"], [t for _, t in found]))

    def check(s, c, vw):
        """Check on the group of the call. It shows the sums of its lanes, and the functionality notes who sent on which view."""
        s.need(masks_unspent=c["group"] not in s.spent)
        if not s.spares:
            raise Refused("no spare sums are held")
        s.spent.add(c["group"])
        found = s.found(c, c["links"], c["eps"])
        c["tag"] = H(vw, c["group"], [t for _, t in found])
        s.net.sent.setdefault(c["tag"], set()).add(s.i)
        c["gap"] = [sum(w * (s.net.true(f) - t) for w, (f, t) in zip(x, found)) % P for x in s.net.chi(s.hashed(c, vw, found), s.lanes, len(found))]
        s.state[c["b"]] = "weighed"
        return dict(gap=c["gap"])

    @step("block", "links", "eps")
    def weigh(s, block, links, eps):
        s.takes(block, "proved", "weighed")
        c = s.calls[block]
        s.need(counts_of_lists=shaped(links, eps), own_link=links[s.i] == c["link"])
        c.update(links=links, eps=eps, second=s.second(c, links, eps))
        return s.check(c, c["second"])

    def take_keys(s, keys, merged):
        """It gives the layout that the step reads. A value t is taken only for a member that has none."""
        merged = s.merged if s.keeps("layout from the task") or merged is None else merged
        for j in [] if merged else [j for j in s.ring if j not in s.t]:
            t, digest = keys[j][:2]
            s.need(key_proofs=s.net.key_holds(s.entries[j][1] if s.keeps("digest from List") else digest, j, s.tie[j], t))
            s.t[j] = t
        return merged

    def proved(s, j, merged, fits, e, k, scores):
        """The ideal proof of member j. An honest member proves the statement that it holds, and a kappa out of range has a wider reach."""
        (who, leaves, kappa, nu, layout), score = s.net.nodes[s.entries[j][0]], scores[j]
        s.need(layout_from_the_task=layout == s.merged)
        if layout:
            s.need(range_in_a_merged_block=kappa < RANGE)
        tied = layout or merged or (nu + s.tie[j] * kappa - s.t[j]) % P == 0
        said = j not in s.net.honest or s.statement(j, k, score) in s.net.said
        room = REACH if kappa >= RANGE else SPREAD
        return who == j and said and tied and fits(leaves) and (score - e(leaves) + room) % P <= 2 * room

    @step("block", "keys", "eta?", "merged?", "links?")
    def answer(s, block, keys, eta=None, merged=None, links=None):
        """A request with links is that of a pool on session keys, whose final check has passed, so that Answer follows Prove. Its shares must sum to a kept link, and a late pool keeps none."""
        s.need(family_from_the_pool=links is None)
        s.takes(block, "weighed" if links is None else "proved", "done")
        c = s.calls[block]
        k, eta = c["k"], [0] * s.lanes if s.keeps("masks bound at upload") or eta is None else eta
        if links is None:
            one = s.net.sent[c["tag"]] >= s.net.honest
            s.over = s.over or (c["gap"] != eta or not one) and s.keeps("a failed check ends the pool")
            s.need(check=c["gap"] == eta, one_view_in_check=one)
        else:
            s.need(own_link=links[s.i] == c["link"], sum_of_the_link=False)
            c.update(links=links, second=H(c["view"], links))
        merged = s.take_keys(keys, merged)
        fits = lambda j: lambda x: [(m + w * x[k][0]) % P for m, w in zip(x[k][1], s.weights[k])] == list(c["links"][j])
        s.need(proofs=lambda: all([s.proved(j, merged, fits(j), lambda x: x[k][0], k, c["scores"]) for j in s.ring]))
        return dict(label=H(s.label("view in the label", c["second"])))


class TossedSigner(Signer):
    """The late form with the tossed proof: Fix, Call toss and Open, with Check on three lanes."""

    lanes = 3

    @step("k", "group", "scores", "last?", "zero?")
    def prove(s, k, group, scores, last=None, zero=False):
        c, out = s.begin(k, group, scores, last, zero)
        c["string"] = s.fresh()
        return dict(out, string=c["string"], secret=None if s.keeps("call secret after the view") else s.later[c["b"]])

    @step("block", "links", "strings", "eps")
    def call_toss(s, block, links, strings, eps):
        s.takes(block, "proved", "tossed", "one call toss on a block")
        c = s.calls[block]
        s.need(counts_of_lists=shaped(links, eps) and each(strings), own_link=links[s.i] == c["link"], own_string=strings[s.i] == c["string"])
        c.update(links=links, eps=eps, second=s.second(c, links, eps, strings))
        s.state[block] = "tossed"
        return dict(secret=s.later[block])

    @step("block", "links", "eps")
    def weigh(s, block, links, eps):
        s.need(proof_from_the_row=False)
        return Signer.weigh.__wrapped__(s, block, links, eps)

    total_view = lambda s, b, view, secrets: H(s.sid, b, view, secrets[0 if s.keeps("call secrets in the lanes") else 1:])

    @step("block", "secrets")
    def open(s, block, secrets):
        s.takes(block, "tossed", "weighed")
        c = s.calls[block]
        s.need(counts_of_lists=each(secrets), call_secrets_open=all(H(s.sid, j, block, x) == e[3][block] for j, x, e in zip(S, secrets, s.entries)))
        return dict(s.check(c, s.total_view(block, c["second"], secrets)), key=s.own_key(c["second"]))


QUARTETS = [[k for k in COINS if k // 4 == g] for g in range(up(len(COINS), 4))]
link_form = lambda weights, g, j: {("mu", g, j): 1, **{("u", k): weights[k % 4][j] for k in QUARTETS[g]}}
link_share = lambda weights, e, mu, g: [(mu[g][j] + sum(weights[k % 4][j] * e[k] for k in QUARTETS[g])) % P for j in range(LINK)]


class MainSigner(Signer):
    """The early order in the main form: links for four open in the session, and an ideal final check weighs all opened values."""

    masks, leaves, passed = len(QUARTETS), lambda s: (s.e, s.mu), False

    @turn("tossed")
    def link(s):
        s.need(ready=s.ready)
        return dict(shares={g: [s.padded("pads on openings", link_form(s.weights, g, j), s.dg, "l", g, j) for j in range(LINK)] for g in s.mu}, key=s.own_key(s.dg))

    @turn("link", "sums", "keys", "merged?")
    def linked(s, sums, keys, merged=None):
        s.sums, s.dg = sums, H(s.dg, sums)
        s.layout = s.take_keys(keys, merged)
        return {}

    @turn("linked")
    def final(s):
        n, sums = s.net, s.sums
        true = all(s.opened[k] == [n.total(("s", k, i)) ** 2 % P for i in range(SRC)] for k in COINS)
        true &= all(s.known[k][j] == n.true(f) for k in COINS for j, f in coin(k, CHAIN, POINTS, False, s.opened[k], s.known[k]).items() if j < MASKS or s.keeps("last opening in the final check"))
        true &= not s.keeps("links in the final check") or all(sums[g][j] == n.true(link_form(s.weights, g, j)) for g in s.mu for j in range(LINK))
        s.need(final_check=true)
        s.passed = True
        return {}

    @step("k", "scores")
    def prove(s, k, scores):
        s.need(counts_of_lists=each(scores), ready_at_the_pass=s.passed)
        s.takes(k // K, "scored", "proved", "one proof on a block")
        s.calls[k // K] = dict(k=k, scores=scores, dg=s.dg)
        s.need(own_score=scores[s.i] == s.scores[k], window=inside(s.known[k][MASKS] + sum(scores)))
        s.state[k // K] = "proved"
        s.net.said.add(s.statement(s.i, k, s.scores[k]))
        return link_share(s.weights, s.e, s.mu, k // 4)

    @step("block", "links")
    def answer(s, block, links):
        s.takes(block, "proved", "done")
        k, scores = s.calls[block]["k"], s.calls[block]["scores"]
        fits = lambda j: lambda x: links[j] == link_share(s.weights, *x, k // 4)
        s.need(counts_of_lists=shaped(links), own_link=links[s.i] == link_share(s.weights, s.e, s.mu, k // 4), sum_of_the_link=add_up(links) == s.sums[k // 4],
               proofs=lambda: all([s.proved(j, s.layout, fits(j), lambda x: x[0][k], k, scores) for j in s.ring]))
        return dict(label=H(s.label("content in the label", s.content[block]), s.dg_of(k), k, scores, links))


class Session:
    """The coordinator and the cheaters. lie(k, j, value) may change an opened value, and the other hooks are set by plays.
    wide: kappa out of range in the cheaters' blocks. plain: blocks on the plain layout in a merged pool. refit: key blocks that are made again after the toss.
    Plays read from an honest party only what messages fix: digests, seeds, weights and the forms that wait. void and off_window belong to the judge."""

    kind = Signer
    leaves = lambda x, j: {k: (x.e[j][k], x.mu[j][k // K]) for k in COINS}

    def __init__(x, net, honest=(0,), off=None, wide=False, early=True, merged=False, claim=(), t=4, plain=False, refit=False):
        x.n, x.h, x.sid, x.off, x.claim = net, {i: x.kind(net, i, t, merged) for i in honest}, net.rng.bytes(16), off or {}, dict(claim)
        x.bad, x.early, x.merged, x.wide, x.plain, x.refit, net.honest = [j for j in S if j not in honest], early, merged, wide, plain, refit, set(honest)
        x.lie, x.spare_lie, x.void, x.error, x.forms, x.keys, x.shown, x.lead = lambda k, j, t: t, lambda g, l, t: t, set(), {}, {}, {}, [], x.h[min(honest)]

    def all(x, name, **msg): return {i: getattr(p, name)(**msg) for i, p in x.h.items()}
    def mine(x, j, f, *label, rule=None): return (x.n.own(j, f) + (x.n.pad(j, *label) if rule not in x.n.drop else 0)) % P

    def start(x, order="sums first", fit=None, own=True, calls=False):
        """fit(weights) runs when the coordinator knows, or believes that it knows, the weights of the links. own: None puts a secret of its own at the honest place, and False its commitment too.
        calls puts commitments to call secrets of its own at the honest place."""
        n, got = x.n, x.all("upload", sid=x.sid)
        x.secret, x.later = {j: n.rng.bytes(32) for j in S}, {j: [n.rng.bytes(32) for _ in range(BLOCKS)] for j in (S if calls else x.bad)}
        x.e = {j: {k: (x.mine(j, {("u", k): 1}, x.sid, "e", k, rule="pads on coins") + (x.off.get(k, 0) if j == x.bad[0] else 0)) % P for k in COINS} for j in x.bad}
        x.mu = {j: {b: [x.mine(j, {("mu", b, i): 1}, x.sid, "mu", b, i, rule="pads on coins") for i in range(LINK)] for b in range(x.kind.masks)} for j in x.bad}
        x.kappa, x.nu = {j: RANGE * x.wide + n.r.randrange(RANGE) for j in x.bad}, {j: n.r.randrange(P) for j in x.bad}
        made = lambda j: (n.commit(n.nodes, j, x.leaves(j), x.kappa[j], x.nu[j], x.merged and not x.plain), None if x.merged else n.commit(n.blocks, j, x.kappa[j], x.nu[j]),
                          H(x.sid, j, x.secret[j]), tuple(H(x.sid, j, b, y) for b, y in enumerate(x.later[j])))
        x.entries = [got[j]["entry"] if j in got else made(j) for j in S]
        if own is False:
            x.entries = [e[:2] + (H(x.sid, j, x.secret[j]),) + e[3:] for j, e in enumerate(x.entries)]
        if calls:
            x.entries = [e[:3] + (tuple(H(x.sid, j, b, y) for b, y in enumerate(x.later[j])),) for j, e in enumerate(x.entries)]
        if None in x.all("lists", entries=x.entries).values():
            return False
        if not own:
            seed = H(H(x.sid, x.entries, () if "sums in the digest" in n.drop else (n.sums(),)), [x.secret[j] for j in S])
            fit({k: n.link(seed, k) for k in COINS})
        if order == "sums first":
            x.all("take", sums=n.sums())
        opened = x.all("toss")
        if None in opened.values() or None in x.all("tossed", secrets=[opened[j]["secret"] if j in opened and own else x.secret[j] for j in S]).values():
            return False
        x.weights = x.lead.weights
        if own and fit:
            fit(x.weights)
        if order != "sums first":
            x.all("take", sums=n.sums())
        for j in [] if x.merged else x.bad:
            t = (x.nu[j] + x.lead.tie[j] * x.kappa[j]) % P
            x.keys[j] = t, n.commit(n.blocks, j, 1, (t - x.lead.tie[j]) % P) if x.refit else x.entries[j][1]
        return True

    def keep(x, got):
        """The coordinator keeps t and its proof from the first message that holds them."""
        for j, m in got.items():
            if m.get("key"):
                x.keys.setdefault(j, m["key"])
                x.shown.append((j, m["key"]))

    def scored(x, b, message=lambda i: b"m"):
        got = {i: p.score(block=b, message=message(i)) for i, p in x.h.items()}
        x.o = {**getattr(x, "o", {}), **{k: [got[j]["scores"][k] if j in got else x.e[j][k] for j in S] for k in range(b * K, b * K + K)}}

    def rounds(x):
        """The rounds of the program. It yields before each reply of openings, which the caller may change."""
        n, lead = x.n, x.lead
        x.opened = {k: [x.lie(k, ("square", i), n.total(("s", k, i)) ** 2 % P) for i in range(SRC)] for k in COINS}
        x.void |= {k for k in COINS if x.opened[k] != [n.total(("s", k, i)) ** 2 % P for i in range(SRC)]}
        values, spares, x.known = x.opened, None, {k: {} for k in COINS}
        while True:
            x.got = got = x.all("program", values=values, spares=spares)
            if None in got.values() or lead.ready:
                return
            add = lambda pick, f, *label: (sum(pick(m) for m in got.values()) + sum(x.mine(j, f, lead.dg, *label, rule="pads on openings") for j in x.bad)) % P
            values, spares = {k: {j: add(lambda m: m["shares"][k][j], f, k, j) for j, f in lead.waiting[k].items()} for k in COINS}, None
            if got[lead.i]["spares"]:
                x.spares = spares = [[x.spare_lie(g, l, add(lambda m: m["spares"][g][l], lead.sum_form(g, l), "c", g, l)) for l in range(LANES)] for g in range(GROUPS)]
            for k in COINS:
                summed = {j: (t - sum(c * n.move.get(v, 0) for v, c in lead.waiting[k][j].items() if x.off.get("mend"))) % P for j, t in values[k].items()}
                values[k] = {j: x.lie(k, j, t) for j, t in summed.items()}
                x.error.update({(k, j): (values[k][j] - t) % P for j, t in summed.items() if values[k][j] != t})
                x.void |= {k for j, t in values[k].items() if t != n.true(lead.waiting[k][j])}
                x.known[k].update(values[k])
            yield values

    def program(x):
        for _ in x.rounds():
            pass
        return None not in x.got.values()

    v = lambda x, k: (x.known[k][MASKS] + sum(x.o[k])) % P
    honest_total = lambda x, k: (value(CHAIN, POINTS, *x.n.bits(k)) + sum(p.theta[k] for p in x.h.values())) % P

    def prove(x, k, group, more=()):
        x.sent = got = x.all("prove", k=k, group=group, scores=x.o[k], **dict(more))
        if None in got.values():
            return False
        x.keep(got)
        x.c = c = x.lead.calls[k // K]
        x.eps = [[(sum(m["eps"][l][i] for m in got.values()) + sum(x.mine(j, f, c["view"], l, i, rule="pads on differences") for j in x.bad)) % P for i, f in enumerate(y["eps"])] for l, y in enumerate(c["made"])]
        x.links = [got[j]["link"] if j in got else [(m + w * x.e[j][k]) % P for m, w in zip(x.mu[j][k // K], x.weights[k])] for j in S]
        x.made = c["made"]
        return True

    def weigh(x, b, links, eps): return x.all("weigh", block=b, links=links, eps=eps)

    def end(x, b, **more):
        got = x.all("answer", block=b, keys=x.keys, **x.claim, **more)
        return None not in got.values() and len({m["label"] for m in got.values()}) == 1

    def call(x, k, group, eps_lie=None, link_lie=None, eta=None, more=(), stop=False):
        """It gives True at a release."""
        if not x.prove(k, group, more):
            return False
        eps, links = eps_lie(x) if eps_lie else x.eps, link_lie(x) if link_lie else x.links
        if stop:
            return False
        got = x.weigh(k // K, links, eps)
        return None not in got.values() and x.end(k // K, **({"eta": eta(got[x.lead.i])} if eta else {}))

    def run(x, **start):
        if not x.start(**start):
            return False
        if x.early:
            x.scored(0), x.scored(1)
        ok = x.program()
        if not x.early:
            x.scored(0), x.scored(1)
        return ok

    off_window = lambda x, k: k in x.void or not inside(x.honest_total(k), SPREAD * len(x.bad))
    passing = lambda x, b=None: [k for k in COINS if inside(x.v(k)) and b in (None, k // K)]
    low = lambda x: [k for k in COINS if (LEVEL + 9 - REACH) * x.wide <= x.v(k) < LEVEL - 5 * SPREAD]
    lifted = lambda x, b=None: [k for k in x.passing(b) if not inside(x.v(k) - x.off[k], SPREAD * len(x.bad))]  # in the window only by the offset in a leaf
    lied = lambda x: sorted({k for k, _ in x.error})
    def wins(x, k, *call, **more): return k is not None and x.call(k, *call, **more) and x.off_window(k)


class TossedSession(Session):
    kind = TossedSigner

    def toss_call(x, b, links, eps, string=b""):
        x.strings = [x.sent[j]["string"] if j in x.sent else string for j in S]
        got = x.all("call_toss", block=b, links=links, strings=x.strings, eps=eps)
        return None not in got.values() and [got[j]["secret"] if j in got else x.later[j][b] for j in S]

    def open(x, b, secrets):
        got = x.all("open", block=b, secrets=secrets)
        if None not in got.values():
            x.keep(got)
        return got

    def weigh(x, b, links, eps):
        secrets = x.toss_call(b, links, eps)
        return x.open(b, secrets) if secrets else {0: None}


class MainSession(Session):
    kind = MainSigner
    leaves = lambda x, j: (x.e[j], x.mu[j])

    def linked(x, fit):
        """The reply to Link. With fit the sums follow the cheaters' leaves."""
        sums = {g: [(t + fit * sum(x.weights[k % 4][j] * x.off.get(k, 0) for k in QUARTETS[g])) % P for j, t in enumerate(ts)] for g, ts in x.sums.items()}
        return None not in x.all("linked", sums=sums, keys=x.keys, **x.claim).values()

    def close(x, fit=False, skip=False, check=True):
        """Link and the final check. With skip the coordinator goes on after a refusal in the check, and with no check it leaves this step out."""
        got, lead = x.all("link"), x.lead
        x.keep(got)
        x.sums = {g: [(sum(m["shares"][g][j] for m in got.values()) + sum(x.mine(i, link_form(x.weights, g, j), lead.dg, "l", g, j, rule="pads on openings") for i in x.bad)) % P
                      for j in range(LINK)] for g in range(x.kind.masks)}
        return x.linked(fit) and (not check or None not in x.all("final").values() or skip)

    def call(x, k, group=None, skip=False):
        """With skip the coordinator goes on after a refusal at Prove, and reads the share of a lone honest signer from the sum of the link."""
        got, theirs = x.all("prove", k=k, scores=x.o[k]), {j: link_share(x.weights, x.e[j], x.mu[j], k // 4) for j in x.bad}
        if None in got.values():
            if not skip:
                return False
            got = {x.lead.i: [(t - sum(y)) % P for t, y in zip(x.sums[k // 4], zip(*theirs.values()))]}
        got = x.all("answer", block=k // K, links=[got[j] if j in got else theirs[j] for j in S])
        return None not in got.values() and len({m["label"] for m in got.values()}) == 1


SHIFT = 3 * NAT // 2
first = lambda xs: next(iter(xs), None)


def honest(h=(0,), early=True, mend=False, kind=Session, **more):
    def play(n):
        if mend:
            n.move["sq", ("m", 0, 3)], n.move["sq", ("m", 7, 20)] = 11, 12
        x = kind(n, h, {"mend": 1} if mend else None, early=early, **more)
        return x.run() and not x.void and all(x.call(k, g) and not x.off_window(k) for g, k in enumerate(y for y in (first(x.passing(0)), first(x.passing(1))) if y is not None))
    return play


def overlap(n):
    """Two calls on two blocks run side by side, each on its own group."""
    x = Session(n, (0, 2))
    pair = x.run() and [first(x.passing(b)) for b in range(BLOCKS)]
    if not pair or None in pair:
        return bool(pair)
    kept = [x.prove(k, g) and (x.links, x.eps) for g, k in enumerate(pair)]
    return all(None not in x.weigh(b, *kept[b]).values() for b in (1, 0)) and x.end(0) and x.end(1) and len(x.shown) == 2


def shifted(n, kind=Session):
    """The last opening of each attempt that misses the window is moved into it."""
    x = kind(n)
    x.lie = lambda k, j, t: (LEVEL + WIDTH // 2 - sum(x.o[k])) % P if j == MASKS and not inside(t + sum(x.o[k])) else t
    return x, first(x.lied()) if x.run() else None


def void_call(kind=Session, **call):
    def play(n):
        x, k = shifted(n, kind)
        return x.wins(k, 0, **call)
    return play


def other_kind(n):
    """A false coin of a late pool is answered by the steps of a pool on session keys."""
    x, k = shifted(n, Session)
    return k is not None and x.prove(k, 0) and x.end(k // K, links=x.links) and x.off_window(k)


def other_lie(j):
    def play(n):
        x = Session(n)
        x.lie = lambda k, i, t: t * 4 % P if i == j else (LEVEL + 9 - sum(x.o[k])) % P if i == MASKS else t
        return x.run() and x.wins(0, 0)
    return play


def hidden(n):
    n.move["sq", ("m", 0, MASKS - 1)] = 2 * SHIFT
    x = Session(n)
    return x.run() and 0 in x.passing() and x.wins(0, 0)


def early_weights(n):
    """The weights are read before the spare sums open, on a view that holds no digest."""
    x, seen = Session(n), {}
    ones = [1] * SRC, {j: 0 for j in range(MASKS + 1)}
    psi = lambda g: seen.setdefault(g, lanes(K * g, g, CHAIN, POINTS, False, *ones, H(x.h[0].content[g], (), K * g, g, x.o[K * g])))
    x.spare_lie = lambda g, l, t: (t + psi(g)[l]["psi"][MASKS] * SHIFT) % P
    x.lie = lambda k, j, t: (t + SHIFT) % P if j == MASKS and k % K == 0 else t
    return x.run() and any(inside(x.v(K * g)) and x.wins(K * g, g) for g in range(GROUPS))


def late_spares(n):
    """The spare sums are held back. They come in an empty reply after Prove, fitted to the weights."""
    x = Session(n)
    send = x.all
    x.lie = lambda k, j, t: (LEVEL + WIDTH // 2 - sum(x.o[k])) % P if j == MASKS and not inside(t + sum(x.o[k])) else t
    x.all = lambda name, **m: send(name, **(dict(m, spares=None) if name == "program" else m))
    k = first(x.lied()) if x.run() else None
    if k is None or not x.prove(k, 0):
        return False
    send("program", values={j: {} for j in COINS}, spares=[[(t + y["psi"][MASKS] * x.error[k, MASKS]) % P for t, y in zip(x.spares[0], x.made)]] + x.spares[1:])
    return None not in x.weigh(k // K, x.links, x.eps).values() and x.end(k // K) and x.off_window(k)


def lists_again(kind):
    """A second list, after the toss, names key blocks that were made after it."""
    def play(n):
        x = kind(n, wide=True, refit=True)
        k = first(x.low()) if x.run() else None
        if k is None:
            return False
        x.entries = [e if j in x.h else (e[0], x.keys[j][1]) + e[2:] for j, e in enumerate(x.entries)]
        x.all("lists", entries=x.entries)
        x.o[k][1] = (x.o[k][1] + LEVEL + 9 - x.v(k)) % P
        return x.wins(k, 0)
    return play


def kernel(rows):
    rows, pivots = [list(r) for r in rows], []
    for c in range(len(rows[0])):
        j = next((r for r in range(len(pivots), len(rows)) if rows[r][c]), None)
        if j is not None:
            i = len(pivots)
            rows[i], rows[j] = rows[j], rows[i]
            rows[i] = [y * inv(rows[i][c]) % P for y in rows[i]]
            rows = [r if r is rows[i] else [(y - r[c] * z) % P for y, z in zip(r, rows[i])] for r in rows]
            pivots.append(c)
    free = [c for c in range(len(rows[0])) if c not in pivots]
    return [[1 if c == f else -rows[pivots.index(c)][f] % P if c in pivots else 0 for c in range(len(rows[0]))] for f in free]


def slots_of(x, k, bits, numbers=None):
    """The values of sources and masks of a coin with true masked openings, for guessed bits by source."""
    v = {("s", k, i): root(x.opened[k][i]) * (1 if b else -1) % P for i, b in bits.items()}
    if k not in x.forms:
        x.forms[k] = coin(k, CHAIN, POINTS, False, x.opened[k], x.known[k])
    for j in numbers or range(MASKS):
        v["m", k, j] = (sum(c * (1 if y is None else v[y[1]] ** 2 if y[0] == "sq" else v[y]) for y, c in x.forms[k][j].items() if y != ("m", k, j)) - x.known[k][j]) % P
    return v


true_bits = lambda n, k: tuple(int(n.total(("s", k, i)) < P // 2) for i in range(SRC))  # for the judge


def fitted(n):
    """The lanes of Check are read on the true sums, before other sums are returned. With three guessed bits, errors on seven places of a lane cancel in all sums and fill its gap."""
    x, k = shifted(n)
    if k is None:
        return False

    def lie(x):
        low, guess = range(CHAIN - 1, CHAIN + 3), tuple(n.r.randrange(2) for _ in range(3))
        n.right = guess == true_bits(n, k)[CHAIN:CHAIN + 3]
        v, w = slots_of(x, k, {CHAIN + i: b for i, b in enumerate(guess)}, low), spare_weights(SRC, MASKS)
        names = [("s", k, CHAIN + i) for i in range(3)] + [("m", k, j) for j in low]
        at = [CHAIN + i for i in range(3)] + [SRC + j for j in low]
        size, error, out = LANES * (SRC + MASKS + 1) + LINK, x.error[k, MASKS], [list(e) for e in x.eps]
        p = x.lead
        chi = n.chi(p.hashed(x.c, p.second(x.c, x.links, x.eps), p.found(x.c, x.links, x.eps)), LANES, size)
        for l, y in enumerate(x.made):
            one, two = kernel([[c[l * (SRC + MASKS) + i] for i in at] for c in chi])
            for turn in range(1, 40):
                d = [(a + turn * b) % P for a, b in zip(one, two)]
                a, b = (sum(w[y["place"][i]] * e * (e if sq else 2 * y["h"][i] * v[z]) for i, e, z in zip(at, d, names)) % P for sq in (1, 0))
                disc = (b * b + 4 * a * y["psi"][MASKS] * error) % P
                if residue(disc):
                    for i, e in zip(at, d):
                        out[l][i] = (out[l][i] + (root(disc) - b) * inv(2 * a) * e) % P
                    break
        return out
    return x.wins(k, 0, eps_lie=lie)


flip = lambda k, at=(0, CHAIN): lambda x: [[(e - 2 * y["h"][i] * root(x.opened[k][i])) % P if (l, i) == at else e for i, e in enumerate(es)] for l, (y, es) in enumerate(zip(x.made, x.eps))]


def tested_sign(n):
    """A true coin. One difference is moved so that its lane has no gap just if a guessed sign is right."""
    x = Session(n)
    k = first(x.passing()) if x.run() else None
    if k is None:
        return False
    n.right = true_bits(n, k)[CHAIN] == 1
    return x.call(k, 0, eps_lie=flip(k))


def ground(how):
    """The tossed form, with weights below 8 in place of P. The same move passes if three weights are 0, so a cheater needs about 512 tries on a string or a secret of its own."""
    def play(n):
        n.small = 8
        x = TossedSession(n)
        k = first(x.passing()) if x.run(calls=how == "foreign") else None
        if k is None or not x.prove(k, 0):
            return False
        p, c, b, eps = x.lead, x.c, k // K, flip(k)(x)
        found = p.found(c, x.links, eps)
        good = lambda view, secrets: not any(w[CHAIN] for w in n.chi(p.hashed(c, p.total_view(b, view, secrets), found), 3, CHAIN + 1))
        view = lambda string: p.second(c, x.links, eps, [x.sent[0]["string"]] + [string] * 3)
        tries, theirs = (H(i) for i in range(4000)), [x.later[j][b] for j in x.bad]
        if how == "secret":
            secrets = x.toss_call(b, x.links, eps)
            secrets[1] = first(y for y in tries if good(view(b""), [secrets[0], y] + secrets[2:])) or secrets[1]
        else:
            mine = x.toss_call(b, x.links, eps)[0] if how == "again" else x.later[0][b] if how == "foreign" else x.sent[0]["secret"]
            secrets = x.toss_call(b, x.links, eps, first(y for y in tries if good(view(y), [mine] + theirs)) or b"")
            secrets = secrets and [mine] + theirs if how == "foreign" else secrets
        return bool(secrets) and None not in x.open(b, secrets).values() and x.end(b)
    return play


def false_leaf(mend=None, kind=Session, **start):
    """A leaf holds a shifted share. With an order or an own place named, a cheater also tries to move its share of mu once it knows the weights."""
    def play(n):
        x = kind(n, off={k: SHIFT for k in COINS})
        fit = lambda weights: [n.bump(x.bad[0], ("mu", b, j), weights[b * K][j] * SHIFT) for b in range(BLOCKS) for j in range(LINK)]
        if not x.run(**start, fit=fit if start else None):
            return False
        k = first(k for k in x.lifted() if not start or k % K == 0)
        lie = mend and (lambda x: [[(t - w * SHIFT) % P for t, w in zip(x.links[0], x.weights[k])]] + x.links[1:])
        return x.wins(k, 0, link_lie=lie)
    return play


def last_secret(n):
    """A leaf holds a shifted share, and the weights of links lie below 8 in place of P. A cheater picks its secret of Toss after the honest one, and needs about 4,096 tries for four zeros at one coin."""
    n.small_link = 8
    x = Session(n, off={k: SHIFT for k in COINS})
    send = x.all

    def chosen(secrets): return first(y for y in (H(i) for i in range(40000)) if not any(n.link(H(x.lead.dg, [secrets[0], y] + secrets[2:]), 0))) or secrets[1]
    x.all = lambda name, **m: send(name, **(dict(secrets=[m["secrets"][0], chosen(m["secrets"])] + m["secrets"][2:]) if name == "tossed" else m))
    return x.run() and 0 in x.lifted() and x.wins(0, 0)


def ring(n):
    """Four sign with T = 3. Each honest party gets a list of shares with the true sum that is false at the cheater whose proof it does not test."""
    x = Session(n, (0, 2), off={k: SHIFT for k in COINS}, t=3)
    k = first(x.lifted()) if x.run() else None
    if k is None or not x.prove(k, 0):
        return False
    fix = lambda j: [[(t - w * SHIFT) % P for t, w in zip(l, x.weights[k])] if m == j else l for m, l in enumerate(x.links)]
    return None not in [x.h[i].weigh(block=k // K, links=fix(i + 1), eps=x.eps) for i in (0, 2)] and x.end(k // K) and x.off_window(k)


def two_blocks(n):
    """Four sign with T = 3. Each honest party answers another block, on a list of shares that is false at the cheater whose proof it does not test."""
    x = Session(n, (0, 2), off={k: SHIFT for k in COINS}, t=3)
    pair = x.run() and [first(x.lifted(b)) for b in range(BLOCKS)]
    if not pair or None in pair:
        return False
    for b, k in enumerate(pair):
        if not x.prove(k, b) or None in x.weigh(b, [[(t - w * SHIFT) % P for t, w in zip(l, x.weights[k])] if m == 2 * b + 1 else l for m, l in enumerate(x.links)], x.eps).values():
            return False
    got = [x.h[2 * b].answer(block=b, keys=x.keys) for b in range(BLOCKS)]
    return None not in got and got[0] == got[1] and all(x.off_window(k) for k in pair)


def two_keys(kind):
    def play(n):
        x = kind(n)
        pair = x.run() and [first(x.passing(b)) for b in range(BLOCKS)]
        if not pair or None in pair or not all([x.call(k, g) for g, k in enumerate(pair)]) or len(x.shown) < 2:
            return False
        (a, u), (b, v) = (m[2:] for _, m in x.shown)
        return a != b and (u * b - v * a) * inv(b - a) % P == x.lead.kappa
    return play


def again(h=(0,)):
    """A reply moves one opened value and leaves out an opening that reads it, so that the least honest party opens a mask twice. The shares of a second honest party are known."""
    def play(n):
        x = Session(n, h)
        x.start(), x.scored(0), x.scored(1)
        steps, p, m = x.rounds(), x.lead, ("m", 0, 0)
        next(steps)
        values = next(steps)
        j, old = first((j, f) for j, f in p.waiting[0].items() if m in f)
        read = lambda got, f: (got["shares"][0][j] - n.pad(0, p.dg, 0, j, among=x.bad) * ("pads on openings" not in n.drop) + sum(n.own(i, f) for i in S[1:])) % P
        one = read(x.got[0], old)
        got = p.program(values={k: {**{i: t for i, t in values[k].items() if (k, i) != (0, j)}, **({0: x.known[0][0] + 1} if k == 0 else {})} for k in COINS}, spares=None)
        if got is None:
            return False
        new = p.waiting[0][j]
        return (read(got, new) - one - new[None] + old[None]) * inv(new[m] - old[m]) % P == n.total(m)
    return play


def main_honest(h=(0,), merged=False):
    def play(n):
        x = MainSession(n, h, merged=merged)
        return x.run() and x.close() and all(x.call(k) and not x.off_window(k) for k in (first(x.passing(0)), first(x.passing(1))) if k is not None)
    return play


def main_void(j=None, **close):
    def play(n):
        x = MainSession(n)
        x.lie = lambda k, i, t: (t + 1) % P if i == j else (LEVEL + WIDTH // 2 - sum(x.o[k])) % P if i == MASKS and not inside(t + sum(x.o[k])) else t
        return x.run() and x.close(**close) and x.wins(first(x.lied()))
    return play


def main_leaf(fit, again=False):
    """A leaf holds a shifted share. With again, a second reply to Link brings the fitted sums after the final check."""
    def play(n):
        x = MainSession(n, off={k: SHIFT for k in COINS})
        if not (x.run() and x.close(fit)):
            return False
        if again:
            x.linked(True)
        return x.wins(first(x.lifted()))
    return play


def main_low(skip=False):
    def play(n):
        x = MainSession(n)
        return x.run() and x.close() and x.wins(first(x.low()), skip=skip)
    return play


def two_messages(t):
    """Two honest signers score two messages."""
    def play(n):
        x = MainSession(n, (0, 2), t=t)
        x.start()
        for b in range(BLOCKS):
            x.scored(b, lambda i: b"m%d" % i)
        return x.program() and x.close() and any(x.call(k) for k in x.passing()[:1])
    return play


def main_wide(**more):
    def play(n):
        x = MainSession(n, wide=True, **more)
        k = first(x.low()) if x.run() and x.close() else None
        if k is None:
            return False
        x.o[k][1] = (x.o[k][1] + LEVEL + 9 - x.v(k)) % P
        return x.wins(k)
    return play


def low_call(who=None, wide=False, last=False, kind=Session, **more):
    def play(n):
        x = kind(n, wide=wide, **more)
        k = first(x.low()) if x.run() else None
        if k is None:
            return False
        move = (LEVEL + 9 - x.v(k)) % P
        if who is not None:
            x.o[k][who] = (x.o[k][who] + move) % P
        return x.wins(k, 0, more={"last": (x.known[k][MASKS] + move) % P} if last else {})
    return play


def signs_show(x, a, b, old, new):
    """Each spare slot gives one equation between the two coins. A slot under two sources gives two signs at once. The other signs are listed, and both coins must give the same spare slots."""
    found = {a: {}, b: {}}
    for y, es, z, fs in zip(*old, *new):
        where = {p: i for i, p in enumerate(y["place"][:SRC])}
        for i, p in enumerate(z["place"][:SRC]):
            for s, r in product((1, -1), repeat=2) if p in where else ():
                j = where[p]
                if (z["h"][i] * s * root(x.opened[b][i]) - y["h"][j] * r * root(x.opened[a][j]) - fs[i] + es[j]) % P == 0:
                    found[b][i], found[a][j] = int(s == 1), int(r == 1)

    def listed(k, made, eps):
        names, out = [("s", k, i) for i in range(SRC)] + [("m", k, j) for j in range(MASKS)], {}
        for bits in product(*[(found[k][i],) if i in found[k] else (0, 1) for i in range(SRC)]):
            v = slots_of(x, k, dict(enumerate(bits)))
            out[tuple(sorted((p, (h * v[z] - e) % P) for p, h, z, e in zip(made[0]["place"], made[0]["h"], names, eps[0])))] = bits
        return out
    if min(map(len, found.values())) < 3:
        return False
    one, two = listed(a, *old), listed(b, *new)
    return [(one[y], two[y]) for y in one if y in two] == [(true_bits(x.n, a), true_bits(x.n, b))]


def group_twice(kind=Session, weigh=False):
    def play(n):
        x = kind(n)
        a, b = x.run() and first(x.passing(0)), first(x.passing(1))
        if a is None or b is None:
            return False
        x.call(a, 0, stop=not weigh)
        old = x.made, x.eps
        return x.call(b, 0) and signs_show(x, a, b, old, (x.made, x.eps))
    return play


def shared_slots(kind):
    """One call that follows the steps. Its lanes are read in pairs, as two calls on one group are."""
    def play(n):
        x = kind(n)
        k = first(x.passing()) if x.run() else None
        return k is not None and x.call(k, 0) and signs_show(x, k, k, (x.made[:-1], x.eps[:-1]), (x.made[1:], x.eps[1:]))
    return play


def lone(n):
    """Two honest signers, whose second has known shares. The first alone is called twice on one group."""
    x = Session(n, (0, 2))
    pair, seen = x.run() and [first(x.passing(b)) for b in range(BLOCKS)], []
    if not pair or None in pair:
        return False
    for k in pair:
        got = x.lead.prove(k=k, group=0, scores=x.o[k])
        if got is None:
            return False
        c = x.lead.calls[k // K]
        seen.append((c["made"], [[(got["eps"][l][i] - n.pad(0, c["view"], l, i, among=x.bad) * ("pads on differences" not in n.drop) + sum(n.own(j, f) for j in S[1:])) % P
                                  for i, f in enumerate(y["eps"])] for l, y in enumerate(c["made"])]))
    return signs_show(x, *pair, *seen)


def block_twice(n):
    x = Session(n)
    pair = x.run() and first(p for p in (x.passing(0), x.passing(1)) if len(p) > 1)
    if not pair:
        return False
    a, b = pair[:2]
    x.call(a, 0, stop=True)
    old = x.links[0]
    if not x.call(b, 1):
        return False
    (u, v), (p, q), d = x.weights[a][:2], x.weights[b][:2], [(s - t) % P for s, t in zip(x.links[0], old)]
    e = {a: (d[0] * q - d[1] * p) * inv(p * v - q * u), b: (d[0] * v - d[1] * u) * inv(p * v - q * u)}
    return all((x.o[k][0] - e[k] - x.h[0].theta[k]) % P == 0 for k in (a, b))


def handed(n):
    """Two honest signers. The functionality hands out the shares of the second."""
    x = Session(n, (0, 2))
    k = x.run() and first(x.passing())
    return k is not None and x.call(k, 0) and (x.o[k][2] - n.share(2, ("u", k)) - n.pad(2, x.sid, "e", k, among=x.bad) * ("pads on coins" not in n.drop) - x.h[2].theta[k]) % P == 0


def bare_sum(n):
    x = Session(n)
    k = x.run() and first(x.passing())
    if k is None or not x.call(k, 0):
        return False
    w, y, names = spare_weights(SRC, MASKS), x.made[0], [("s", k, i) for i in range(SRC)] + [("m", k, j) for j in range(MASKS)]
    fit = [bits for bits in product((0, 1), repeat=SRC) for v in [slots_of(x, k, dict(enumerate(bits)))]
           if (sum(w[p] * (h * v[z] - e) ** 2 for p, h, z, e in zip(y["place"], y["h"], names, x.eps[0])) - x.spares[0][0]) % P == 0]
    return fit == [true_bits(n, k)]


def after_failure(n):
    x, k = shifted(n)
    x.call(k, 0)
    return x.wins(first(j for j in x.lied() if j // K != k // K), 1)


def zero_square(n):
    x = Session(n)
    x.lie = lambda k, j, t: 0 if j == ("square", 0) else (LEVEL + 9 - sum(x.o[k])) % P if j == MASKS else t
    return x.run() and x.wins(0, 0)


def foreign_string(n):
    x, k = shifted(n, TossedSession)
    if k is None or not x.prove(k, 0):
        return False
    x.sent[0]["string"] = b"other"
    return None not in x.weigh(k // K, x.links, x.eps).values() and x.end(k // K) and x.off_window(k)


def too_soon(n):
    """A call before the last openings, on a value from the request."""
    x = Session(n)
    x.start(), x.scored(0), x.scored(1)
    for values in x.rounds():
        if MASKS in values[0]:
            k = first(x.low())
            return k is not None and x.wins(k, 0, more={"last": (LEVEL + 9 - sum(x.o[k])) % P})


def plain_weigh(n):
    """A tossed pool takes the plain step Weigh, so three lanes hash the view alone. With weights below 4, the coordinator looks for a lane and a source where the move on a sign meets three zeros."""
    n.small = 4
    x = TossedSession(n)
    k = first(x.passing()) if x.run() else None
    if k is None or not x.prove(k, 0):
        return False
    p, c = x.lead, x.c
    for l, i in product(range(LANES), range(SRC)):
        eps, at = flip(k, (l, i))(x), l * (SRC + MASKS) + i
        if not any(w[at] for w in n.chi(p.hashed(c, p.second(c, x.links, eps), p.found(c, x.links, eps)), 3, at + 1)):
            break
    return None not in x.all("weigh", block=k // K, links=x.links, eps=eps).values() and x.end(k // K)


def fifth_score(kind):
    def play(n):
        x = kind(n)
        k = first(x.low()) if x.run() and (kind is not MainSession or x.close()) else None
        if k is None:
            return False
        x.o[k] = x.o[k] + [(LEVEL + 9 - x.v(k)) % P]
        return x.wins(k, 0)
    return play


def fifth_share(kind):
    def play(n):
        x = kind(n, off={k: SHIFT for k in COINS})
        k = first(x.lifted()) if x.run() else None
        return x.wins(k, 0, link_lie=lambda x: x.links + [[-w * SHIFT % P for w in x.weights[k]]])
    return play


def key_row(proofs, r=random.Random(7)):
    """One row of a key block at the sizes of proofs/glaze-joined.md: 17 bits and five random values on a polynomial of degree 21, which each proof opens at five points.
    It gives the number of lists of bits that fit the opened values, and whether the true list is among them."""
    row = [r.randrange(2) for _ in range(17)] + [r.randrange(P) for _ in range(5)]
    at = [[functools.reduce(lambda y, b: y * (z - b) * inv(a - b) % P if b != a else y, range(1, 23), 1) for a in range(1, 23)] for z in (r.randrange(1 << 20, P) for _ in range(5 * proofs))]
    seen, fit = [sum(a * v for a, v in zip(w, row)) % P for w in at], range(1 << 17)
    for c in kernel(list(zip(*at))[17:]):
        sums = [0]
        for w in list(zip(*at))[:17]:
            step = sum(a * b for a, b in zip(c, w)) % P
            sums += [(y + step) % P for y in sums]
        total = sum(a * b for a, b in zip(c, seen)) % P
        fit = [i for i in fit if sums[i] == total]
    return len(fit), sum(b << i for i, b in enumerate(row[:17])) in fit


def spent(n):
    """Under all rules. A call outside the window spends its block and its group, and the other block and group still serve. It gives None if the pool has no such attempts."""
    x = Session(n)
    x.run()
    a, same, other = first(k for k in x.low() if k < K), first(x.passing(0)), first(x.passing(1))
    if None not in (a, same, other):
        return not x.call(a, 0) and not x.call(same, 1) and not x.call(other, 0) and x.call(other, 1)


def ended(n):
    """Under all rules. One false difference fails Check, and the other block and group serve no more."""
    x = Session(n)
    x.run()
    a, other = first(x.passing(0)), first(x.passing(1))
    if None not in (a, other):
        return not x.call(a, 0, eps_lie=flip(a)) and not x.call(other, 1) and n.refused[-1][2] == "ready"


T, M = TossedSession, dict(merged=True)
TABLE = [
    ("check", "no Check before Answer: a false last opening, opening, square or hidden slot", [void_call(), void_call(T), other_lie(3), other_lie(("square", 2))] + [hidden] * 4),
    ("family from the pool, sum of the link", "a late pool under the steps of a pool on session keys, with no test on a link that the pool does not keep", [other_kind] * 3),
    ("claims on lane", "no claim for the lanes", [void_call(), void_call(T), other_lie(MASKS - 2), other_lie(("square", 9))]),
    ("claims on eps", "no claims on the differences: a sign is tested", [tested_sign] * 8),
    ("claims on link", "no claims on the link: a leaf with a false share", [false_leaf(), false_leaf(kind=T)] * 2),
    ("weights formed", "weights from the request", [void_call(more={"zero": True})] * 2),
    ("masks bound at upload", "masks of Check that follow the weights", [void_call(eta=lambda m: m["gap"])] * 2),
    ("digest in the view", "a first view with no digest of the program", [early_weights] * 4),
    ("one answer", "a second list names key blocks that were made after the toss", [lists_again(Session), lists_again(T)] * 2),
    ("one answer", "main form: a second reply to Link, after the final check", [main_leaf(False, True)] * 3),
    ("spare sums with the first sums, one answer", "spare sums that come after Prove", [late_spares] * 3),
    ("claims in the lanes, sums in the second view", "lanes that hash neither the claims nor the sums", [fitted] * 30),
    ("shares in the second view", "more than T sign, and the second view holds the sum of the link only", [ring] * 4),
    ("one view in check, view in the label", "the same, if neither Check nor the label reads the view", [ring] * 4),
    ("view in the label", "two signers answer two blocks under one label", [two_blocks] * 4),
    ("toss after the sums", "a toss before the sums of samples", [false_leaf(order="toss first")] * 8),
    ("secrets open", "a secret of Toss that is chosen last, on small weights of the link", [last_secret] * 6),
    ("own commitment, own secret, sums in the digest", "a foreign commitment and secret at the own place, on a digest with no sums", [false_leaf(own=False)] * 8),
    ("own secret, secrets open, sums in the digest", "a foreign secret at the own place, on a digest with no sums", [false_leaf(own=None)] * 8),
    ("counts of openings", "a reply that leaves out an opening shows a mask", [again()] * 2),
    ("counts of lists", "no sums df, or a fifth score or share among four signers",
     [void_call(eps_lie=lambda x: []), void_call(T, eps_lie=lambda x: []), fifth_score(Session), fifth_score(T), fifth_score(MainSession), fifth_share(Session), fifth_share(T)]),
    ("own link", "a foreign share of the link at the own place", [false_leaf(mend=True), false_leaf(True, T)] * 2),
    ("own score", "a foreign score at the own place", [low_call(0)] * 2),
    ("proofs", "no test of proofs", [low_call(1), low_call(1, kind=T)]),
    ("key proofs", "no proof on the key block", [low_call(1, wide=True), low_call(1, True, kind=T), main_wide()] * 2),
    ("digest from List", "a key block that is made after the toss", [low_call(1, True, refit=True), low_call(1, True, kind=T, refit=True), main_wide(refit=True)] * 2),
    ("one proof on the key block, no call in the key statement", "a new proof on the key block at each call, on a statement that holds the call, shows kappa", [two_keys(Session), two_keys(T)] * 3),
    ("last from memory", "the last opening from the request", [low_call(last=True)] * 2),
    ("window", "no window", [low_call(), main_low()] * 2),
    ("a failure spends the block", "main form: Answer after a refusal at the window", [main_low(True)] * 3),
    ("group not called", "a group that serves two calls shows all signs of both coins", [group_twice(), group_twice(T)] * 3),
    ("spare slots for each lane", "lanes on one list of spare slots show all signs of the called coin", [shared_slots(Session), shared_slots(T)] * 2),
    ("one proof on a block", "two calls on one block show both scores", [block_twice] * 8),
    ("one call toss on a block", "tossed: two views on one call secret", [ground("again")] * 6),
    ("pads on coins", "no pads on coins, beside handed shares", [handed] * 2),
    ("mask on the spare sum", "a spare sum with no mask", [bare_sum] * 2),
    ("call secret after the view", "tossed: the own call secret leaves with Fix", [ground("string")] * 6),
    ("call secrets in the lanes", "tossed: lanes that leave out the call secret of the first member", [ground("string")] * 6),
    ("call secrets open", "tossed: a call secret that is chosen last", [ground("secret")] * 6),
    ("own node", "tossed: foreign commitments to call secrets at the own place", [ground("foreign")] * 6),
    ("proof from the row", "tossed: the plain step Weigh", [plain_weigh] * 8),
    ("final check", "main form: no final check", [main_void(), main_void(j=3)] * 2),
    ("ready at the pass", "main form: Prove before the final check", [main_void(check=False)] * 2),
    ("last opening in the final check", "main form: a last opening that the final check leaves out", [main_void()] * 2),
    ("links in the final check", "main form: links that the final check leaves out", [main_leaf(True)] * 3),
    ("sum of the link", "main form: shares that miss the link", [main_leaf(False)] * 3),
    ("content in the label, content in the statement, challenge in the statement", "main form: two messages under one label", [two_messages(4), two_messages(3)] * 2),
    ("range in a merged block", "a merged block with no range on kappa", [low_call(1, True, **M), low_call(1, True, kind=T, **M), main_wide(**M)] * 2),
    ("layout from the task", "a request that calls a plain block merged, or a plain block in a merged pool",
     [low_call(1, True, claim=M), main_wide(claim=M), low_call(1, True, plain=True, **M), low_call(1, True, kind=T, plain=True, **M), main_wide(plain=True, **M)]),
]
IDLE = [  # rules, text, plays, and the further rules beside which the plays work, or a list of them with one entry for each play
    ("a failed check ends the pool", "the end of a pool at a failed Check", [after_failure] * 2, "check"),
    ("family from the pool", "the family from the pool alone", [other_kind] * 3, "sum of the link"),
    ("a refusal ends the session", "the end of a session at a refusal", [main_void(skip=True)] * 2, "ready at the pass"),
    ("spare sums with the first sums", "the round of the spare sums", [late_spares] * 3, "one answer"),
    ("ready", "the test for a ready pool", [too_soon] * 2, "last from memory, check"),
    ("squares", "the test on opened squares", [zero_square], "check"),
    ("pads on differences", "pads on the differences", [lone] * 4, "group not called"),
    ("pads on openings", "pads on openings", [again((0, 2))] * 2, "counts of openings"),
    ("masks unspent", "the second mark of a group", [group_twice(weigh=True)] * 4, "group not called"),
    ("own string", "the own string at Call toss", [foreign_string] * 2, "check"),
    ("one proof on the key block", "one proof on the key block alone (its statement gives the same proof again)", [two_keys(Session), two_keys(T)] * 2, "no call in the key statement"),
    ("claims in the lanes", "the claims in the hash of the lanes alone", [fitted] * 12, "sums in the second view"),
    ("sums in the second view", "the sums in the second view alone", [fitted] * 12, "claims in the lanes"),
    ("one view in check", "one view in Check alone", [ring] * 3, "view in the label"),
    ("content in the label, content in the statement", "the content in the label and the statements of the main form", [two_messages(4), two_messages(3)] * 2, "challenge in the statement"),
    ("content in the label, challenge in the statement", "the content in the label and the challenge in the statements", [two_messages(4), two_messages(3)] * 2, "content in the statement"),
    ("content in the statement, challenge in the statement", "content and challenge in the statements", [two_messages(4), two_messages(3)] * 2, "content in the label"),
    ("own secret", "the own secret at the own place alone", [false_leaf(own=False), false_leaf(own=None)] * 3, ["own commitment, sums in the digest", "secrets open, sums in the digest"] * 3),
    ("sums in the digest", "the sums in the digest alone", [false_leaf(own=False), false_leaf(own=None)] * 3, ["own commitment, own secret", "own secret, secrets open"] * 3),
]
HONEST = [honest(), honest(early=False), honest((0, 2)), honest((1, 3), False), honest(mend=True), honest((0, 1, 2), mend=True), honest((0, 2), t=3), honest(**M), honest(kind=T), honest((0, 2), kind=T, t=3, **M),
          overlap, main_honest(), main_honest((0, 2), True)]
if __name__ == "__main__":
    failed = []

    def check(name, ok):
        print("ok  " if ok else "FAIL", name, flush=True)
        failed.extend([] if ok else [name])
    controls(check, [(rules, "%s (dropped: %s)" % (text, rules), plays) for rules, text, plays in TABLE], [row[:3] for row in IDLE], HONEST * 2, World)
    for rules, text, plays, more in IDLE:
        more = [more] * len(plays) if isinstance(more, str) else more
        for further in dict.fromkeys(more):
            some = [(i, p) for i, p in enumerate(plays) if more[i] == further]
            both, other = ([p for i, p in some if p(World(i, drop.split(", ")))] for drop in (rules + ", " + further, further))
            check("the play on %s works in %d of %d if these go too: %s (%d with these alone)" % (text, len(both), len(some), further, len(other)), all(p in both for _, p in some) and not other)
    for text, play, drop, runs in (("one sign, with no claims on the differences", tested_sign, ["claims on eps"], 24), ("three bits, with neither claims nor sums in the hash", fitted, ["claims in the lanes", "sums in the second view"], 60)):
        pairs = [(bool(play(n)), getattr(n, "right", False)) for n in (World(i, drop) for i in range(100, 100 + runs))]
        check("a guess of %s: right in %d of %d runs, and the call passes in these runs alone" % (text, sum(r for _, r in pairs), runs), all(a == r for a, r in pairs) and any(r for _, r in pairs))
    one, two = key_row(1), key_row(2)
    check("a row of a key block at its size: lists of 17 bits that fit one proof %d, and two proofs %d" % (one[0], two[0]), one == (1 << 17, True) and two == (1, True))
    for text, play in (("a call outside the window spends its block and its group", spent), ("a failed Check ends the pool", ended)):
        seen = [y for y in (play(World(i)) for i in range(12)) if y is not None]
        check("limit, under all rules: %s: %d of %d" % (text, sum(seen), len(seen)), seen and all(seen))
    print("all checks hold" if not failed else "FAILED: %s" % failed)
    sys.exit(1 if failed else 0)
