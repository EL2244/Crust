#!/usr/bin/env python3
# python3 code/calc/variants/lift_options_inputs.py   (about a minute)
"""The two options of proofs/seed-engine-quantum.md, section 8: holders take messages and keep the rows of Table A, and the rules of Table 5 are dropped in turn.

Three holders, f = 1, two signers and one approver. Real: runs for pair keys, set-ups in one run with them or apart, seeds, fresh runs, admissions, layer keys,
own keys, labels, approvals and restarts. Ideal: hashes, the KEM, key generation, batches and the signer, which releases once its tests hold. All calls are classical.
Without option 2 the labels of steps after the message name no set-up, and the duty of the caller in row A8 is a test. Judges read the log of honest calls.
"Unnamed": a hidden secret of the KEM is hashed with no ciphertext, beside another string, or beside two strings.
"Crowd": one input meets more hidden keys than the count allows, where a field tells keys apart only if it is a number, or a name that stood at the draw of the key.
The hash that forms a first key does not count as a call under the pair key.
"Forged": an honest signer releases on a message that the honest approver never approved. For the search of row A15, layer keys are cut to 16 bits.
"""
import sys
from collections import Counter
from functools import partial as P
from itertools import product

from _inputs_kit import *

N, CT, NAMES, ANY = 3, 1, 2, object()
BOTH, MOST = CT | NAMES, dict(pair=2, seed=1, layer=1, own=1, bytes=1)


class World(Net):
    def __init__(n, seed=0, drop=()):
        Net.__init__(n, seed, drop)
        n.tick, n.born, n.names, n.kind, n.serves, n.place, n.gave, n.made = 0, {}, set(), {}, Counter(), {}, [], set()
        n.calls, n.hashed, n.released, n.short, n.targets = set(), [], [], 0, 0

    def keeps(n, rule):
        """A rule on how a value is formed. Corrupt holders that run the code form it in the same way."""
        n.met.add(rule)
        return rule not in n.drop

    def stamp(n, x, kind=None, home=None):
        n.tick += 1
        n.born.setdefault(x, n.tick)
        if kind:
            n.kind.setdefault(x, (kind, home))
        return x

    def name(n, *a):
        n.names.add(H(*a))
        return n.stamp(H(*a))

    def card(n, giver, ek, form):
        """An entry in the record of callers: a key with its form, as the holder gave them. The last field serves the judges only."""
        n.gave.append(giver)
        return ek, form & CT, len(n.gave) - 1

    def some(n, *pairs): return tuple(x for rule, x in pairs if rule is True or rule and n.keeps(rule))

    def layer_label(n, opts, kid, setup, pair, tail):
        named = bool(opts & NAMES)
        return n.some((named and "kid under layer keys", kid), (named and "set-up under layer keys", setup)) + tuple(pair) + tail


def beside(n):
    """For each hidden secret with a place in a run that serves option 1: its ciphertext, and the strings beside which honest code hashed it."""
    known, out = n.close(), {}
    for c, e in (x for fields in n.hashed for x in fields):
        if e in n.place and e not in known and n.serves[n.place[e][1]] & CT:
            out.setdefault(e, set()).add(c)
    return [(n.place[e][0], cs) for e, cs in out.items()]


def unnamed(n): return any(cs != {ct} for ct, cs in beside(n))
def no_ciphertext(n): return any(None in cs for _, cs in beside(n))
def other_string(n): return any(cs - {ct, None} for ct, cs in beside(n))
def two_strings(n): return any(len(cs - {None}) > 1 for _, cs in beside(n))


def widest(cell, at=0):
    """The most keys that one input meets. A cell holds pairs of a key and the shape of a label, and an input has one value in each field."""
    keys = {k for k, _ in cell}
    if len(keys) < 2 or at == len(next(iter(cell))[1]):
        return len(keys)
    return max(widest({(k, b) for k, b in cell if b[at] is ANY or b[at] == v}, at + 1) for v in {b[at] for _, b in cell} - {ANY} or {ANY})


def counts(n, kinds, uses=None, every=False):
    """For each kind, use and length of a label, the most hidden keys that one input meets. Keys count if they serve option 2, or all of them."""
    known, cells = n.close(), {}
    for key, use, label in n.calls:
        kind, home = n.kind[key]
        if kind in kinds and key not in known and (not uses or use in uses) and (every or n.serves[home] & NAMES):
            shape = tuple(x if isinstance(x, int) or x in n.names and n.born[x] < n.born[key] else ANY for x in label)
            cells.setdefault((kind, use, len(label)), set()).add((key, shape))
    return [(kind, widest(c)) for (kind, _, _), c in cells.items()]


def crowd(n, *kinds, uses=None, every=False, most=MOST): return any(k > most[kind] for kind, k in counts(n, kinds, uses, every))


class Host(Party):
    def __init__(s, net, me, form, corrupt=False):
        Party.__init__(s, net, me, corrupt)
        s.me, s.peers, s.mem, s.ok = me, [l for l in range(N) if l != me], {}, set()
        s.disk = dict(runs={}, setups={}, keys={})
        s.rekey(form)

    def rekey(s, form):
        """The host makes an ML-KEM key. Its operator names the form, and callers take key and form into their record."""
        s.dk, s.ek = s.net.pair("kem")
        s.disk["note"] = form & CT
        s.card = s.give()
        if s.corrupt:
            s.net.tell(s.dk)

    @step("form?")
    def give(s, form=None): return s.net.card(s, s.ek, s.disk["note"] or 0 if form is None or s.keeps("form given") else form)

    def restart(s):
        s.mem = {}
        if not s.keeps("note kept"):
            s.disk["note"] = None

    def fall(s):
        s.corrupt = True
        s.net.tell(s.dk)
        s.net.show([s.disk, s.mem])

    def form(s, ok):
        if not ok:
            raise Refused("base")

    def turn(s, what, at):
        m = s.mem.get(what)
        s.form(m is not None and m["at"] == at)
        m["at"] += 1
        return m

    def F(s, key, use, label, whole=None):
        """The log holds a key that was cut short by its whole value, so that equal short keys stay two keys."""
        if not s.corrupt:
            s.net.calls.add((whole or key, use, label))
        return s.net.F(key, use, label)

    def ends(s, l): return min(s.me, l), max(s.me, l)

    def under_pair(s, rec, opts, l, use, *tail, later=False):
        named, n = bool(opts & NAMES), s.net
        head = n.some((named and "run under pair keys", rec["run"]), (("run in its MACs beside A14" if named else "run in its MACs") if rec.get("apart") else (named or not later) and "set-up under pair keys", rec["name"]))
        return s.F(rec["pair"][l], use, head + (s.ends(l) if n.keeps("pair under pair keys") else ()) + tail)

    def under_seeds(s, rec, opts, use, *tail, later=False):
        for U, k in rec["seeds"].items():
            s.F(k, use, s.net.some(((bool(opts & NAMES) or not later) and "set-up under seeds", rec["name"]), ("set under seeds", U)) + tail)

    def encaps(s, ek, run, whole):
        """An encapsulation takes a place only if an honest holder gave the key, or made it for this fresh run."""
        ct, e = s.net.encaps(ek, s.fresh())
        if not s.corrupt and whole:
            s.net.place[e] = (ct, run)
        return ct, e

    def hash_pair(s, use, run, opts, l, mine, theirs, told, *more):
        """mine and theirs are pairs of a ciphertext and its secret."""
        n, (a, b) = s.net, (mine[0], theirs[0])
        if told:
            a, b = a if s.keeps("own ciphertext") else told[l][0], b if s.keeps("peer ciphertext") else told[l][1]
        fields = [(a, mine[1]), (b, theirs[1])][::1 if s.me < l else -1]
        if not opts & CT:
            fields = [(None, e) for _, e in fields]
        elif not n.keeps("each beside its secret"):
            fields = [(H("both", fields[0][0], fields[1][0]), e) for _, e in fields]
        if not s.corrupt:
            n.hashed.append(fields)
        if opts & CT and not n.keeps("order"):
            fields = [(a, mine[1]), (b, theirs[1])]
        key = H(use, run, s.ends(l), fields, *more)
        n.rule((mine[1], theirs[1]) + more, key)
        return key

    # ---- a run for pair keys, alone or with the set-up
    @step("cards", "opts", "apart")
    def start(s, cards, opts, apart):
        """The caller gives the list, and its duty on forms is made a test here. A key with no note serves runs without option 1."""
        keys = [c[0] for c in cards]
        s.form(len(set(keys)) == N and keys[s.me] == s.ek)
        s.need(note=(s.disk["note"] or 0) == opts & CT, listed_forms=all(cards[l][1] == opts & CT for l in s.peers))
        s.mem["run"] = dict(at=1, keys=keys, tags=[c[2] for c in cards], opts=opts, apart=apart, salt=s.fresh())
        return s.mem["run"]["salt"]

    def named(s, m, word, salts, *terms):
        s.form(len(salts) == N and salts[s.me] == m.pop("salt"))
        m["name"] = s.net.name(word, terms, salts)
        if not s.corrupt:
            s.net.serves[m["name"]] |= m["opts"]

    @step("salts")
    def name_run(s, salts):
        m = s.turn("run", 1)
        s.named(m, "run", salts, m["keys"], None if m["apart"] else m["opts"])
        m["mine"] = {l: s.encaps(m["keys"][l], m["name"], not s.net.gave[m["tags"][l]].corrupt) for l in s.peers}
        return {l: x[0] for l, x in m["mine"].items()}

    def serve(s, run, opts):
        """A pair key serves the options that an honest end of it took."""
        for l in [] if s.corrupt else s.peers:
            s.net.serves[run, s.ends(l)] |= opts

    def seeds(s, m):
        """At f = 1 among three the two holders of a seed are its maker and the next holder."""
        m["seeds"] = {N - s.me - l: s.net.stamp(s.under_pair(m, m["opts"], l, "key", N - s.me - l), "seed", m["name"]) for l in s.peers}

    def echo(s, m, a, b): return s.under_pair(m, m["opts"], a + b - s.me, "echo", a, b)

    @step("cts", "told?")
    def pair(s, cts, told=None):
        m = s.turn("run", 2)
        s.form(set(cts) == set(s.peers) and all(len(c) == 32 for c in cts.values()))
        mine, m["run"] = m.pop("mine"), m["name"]
        m["pair"] = {l: s.net.stamp(s.hash_pair("pair", m["name"], m["opts"], l, mine[l], (cts[l], s.net.decaps(s.dk, cts[l])), told), "pair", (m["name"], s.ends(l))) for l in s.peers}
        s.serve(m["name"], m["opts"])
        if not m["apart"]:
            s.seeds(m)
        return {l: s.echo(m, s.me, l) for l in s.peers}

    @step("what", "macs")
    def store(s, what, macs):
        m = s.turn(what, 3)
        s.form(all(macs.get(l) == s.echo(m, l, s.me) for l in s.peers))
        if what == "run":
            s.disk["runs"][m["name"]] = m
        if "seeds" in m:
            s.disk["setups"][m["name"]] = m
        return s.mem.pop(what)["name"]

    @step("run", "opts")
    def start_setup(s, run, opts):
        s.form(run in s.disk["runs"])
        s.need(run_fits=s.disk["runs"][run]["opts"] == opts)
        s.mem["setup"] = dict(at=2, run=run, pair=s.disk["runs"][run]["pair"], opts=opts, salt=s.fresh())
        return s.mem["setup"]["salt"]

    @step("salts")
    def name_setup(s, salts):
        m = s.turn("setup", 2)
        s.named(m, "setup", salts, m["run"], m["opts"])
        s.seeds(m)
        return {l: s.echo(m, s.me, l) for l in s.peers}

    # ---- a fresh run on a stored set-up
    @step("setup")
    def start_fresh(s, setup):
        s.form(setup in s.disk["setups"])
        s.mem["fresh"] = dict(at=1, rec=s.disk["setups"][setup], opts=s.disk["setups"][setup]["opts"], salt=s.fresh())
        return s.mem["fresh"]["salt"]

    @step("salts")
    def fresh_key(s, salts):
        m = s.turn("fresh", 1)
        s.named(m, "fresh", salts, m["rec"]["name"])
        m["dk"], m["ek"] = s.net.pair("kem")
        if s.corrupt:
            s.net.tell(m["dk"])
        else:
            s.net.made.add((m["name"], s.me, m["ek"]))
        return m["ek"]

    def link(s, m, a, b, ct):
        l = a + b - s.me
        return s.under_pair(m["rec"], m["opts"], l, "link", m["name"], a, b, H(*(m["eks"][x] for x in (a, b)), ct))

    @step("eks")
    def fresh_send(s, eks):
        m = s.turn("fresh", 2)
        s.form(len(eks) == N and eks[s.me] == m["ek"])
        m["eks"], m["mine"] = eks, {l: s.encaps(eks[l], m["name"], (m["name"], l, eks[l]) in s.net.made) for l in s.peers}
        return {l: (x[0], s.link(m, s.me, l, x[0])) for l, x in m["mine"].items()}

    @step("links", "told?")
    def fresh_end(s, links, told=None):
        m = s.turn("fresh", 3)
        s.form(set(links) == set(s.peers) and all(t == s.link(m, l, s.me, c) for l, (c, t) in links.items()))
        first = {l: s.hash_pair("first", m["name"], m["opts"], l, m["mine"][l], (c, s.net.decaps(m["dk"], c)), told, m["rec"]["pair"][l]) for l, (c, _) in links.items()}
        s.mem["fresh"] = dict(at=4, first=first)
        return {l: H("seen", k) for l, k in first.items()}

    # ---- admissions, key generation and batches
    def take(s, opts, setup):
        rec = s.disk["setups"].get(setup)
        s.form(rec is not None)
        s.need(set_up_fits=rec["opts"] == opts)
        if not s.corrupt:
            s.net.serves[setup] |= opts
            s.net.serves[rec["run"]] |= opts
        s.serve(rec["run"], opts)
        return rec

    @step("kid", "setup")
    def admit(s, kid, setup):
        key = s.disk["keys"].get(kid)
        s.form(key is not None)
        rec, n = s.take(key["opts"], setup), s.net
        cut = lambda k: (int.from_bytes(k, "little") % (1 << n.short)).to_bytes(32, "little") if n.short else k
        key["layer"][setup] = {}
        for l in s.peers:
            full = s.under_pair(rec, key["opts"], l, "layer", kid)
            n.rule((full,), cut(full))
            key["layer"][setup][l] = cut(full), n.stamp(full, "layer", kid)
        return True

    @step("kid", "setup")
    def salt(s, kid, setup):
        """kid is a stored key, or the options of a profile in key generation."""
        if kid in s.disk["keys"]:
            s.form(setup in s.disk["keys"][kid]["layer"])
        else:
            s.take(kid, setup)
        s.mem["batch"] = dict(at=1, kid=kid, setup=setup, salt=s.fresh())
        return s.mem["batch"]["salt"]

    @step("kid", "setup", "S", "salts")
    def join(s, kid, setup, S, salts):
        m = s.turn("batch", 1)
        s.form((kid, setup) == (m["kid"], m["setup"]) and len(salts) == N and salts[s.me] == m.pop("salt") and len(S) == 2 and rising(S))
        key, rec, n = s.disk["keys"].get(kid), s.disk["setups"][setup], s.net
        m |= dict(S=S, rec=rec, opts=key["opts"] if key else kid, rid=H("name", kid, setup, S, salts))
        s.under_seeds(rec, m["opts"], "src", m["rid"])
        if key and s.me in S:
            named = bool(m["opts"] & NAMES)
            s.F(key["own"], "piece", n.some((named and "kid under own keys", kid), (named and "set-up under own keys", setup), (named and "owner under own keys", s.me)) + (m["rid"],))
        for l in s.peers:
            s.under_pair(rec, m["opts"], l, "pad", 1, m["rid"])
        return {l: s.under_pair(rec, m["opts"], l, "join", m["rid"], s.me, l) for l in s.peers}

    @step("macs")
    def passed(s, macs):
        m, n = s.turn("batch", 2), s.net
        s.form(all(macs.get(l) == s.under_pair(m["rec"], m["opts"], l, "join", m["rid"], l, s.me) for l in s.peers))
        g = H("chain", m["rid"])
        if m["kid"] in s.disk["keys"]:
            s.mem[g] = s.mem.pop("batch")
            return g
        kid = n.name("kid", g)
        if not s.corrupt:
            n.serves[kid] |= m["opts"]
        own = s.F(n.stamp(s.fresh(), "bytes", kid), "own", n.some(("kid in own key", kid), ("owner in own key", s.me)))
        s.disk["keys"][kid] = dict(opts=m["opts"], own=n.stamp(own, "own", kid), layer={})
        s.admit(kid=kid, setup=m["setup"])
        return kid

    # ---- after the message
    @step("g", "msg")
    def run(s, g, msg):
        """A later step under seeds and pair keys: masks of a run and MACs of approval."""
        m = s.mem.get(g)
        s.form(m is not None and (m["kid"], msg) in s.ok)
        g0 = H("run", g, msg)
        s.under_seeds(m["rec"], m["opts"], "runmask", m["rid"], later=True)
        mac = lambda a, b: s.under_pair(m["rec"], m["opts"], a + b - s.me, "agree", g0, a, b, later=True)
        return {l: (mac(s.me, l), mac(l, s.me)) for l in s.peers}

    def under_layer(s, kid, setup, l, use, pair, tail, names):
        key = s.disk["keys"][kid]
        shown = (kid, setup) if names is None or s.keeps("names formed") else names
        short, whole = key["layer"][setup][l]
        return s.F(short, use, s.net.layer_label(key["opts"], *shown, pair, tail), whole)

    @step("kid", "setup", "S", "g", "msg", "names?")
    def approve(s, kid, setup, S, g, msg, names=None):
        s.form((kid, msg) in s.ok and setup in s.disk["keys"][kid]["layer"] and len(S) == 2 and rising(S) and s.me not in S and len(g) == 32)
        return {j: s.under_layer(kid, setup, j, "approve", (s.me, j), (g, H(msg)), names) for j in S}

    @step("g", "msg", "mac", "names?")
    def sign(s, g, msg, mac, names=None):
        m = s.turn(g, 3)
        kid, setup, S = m["kid"], m["setup"], m["S"]
        a, l = N - sum(S), sum(S) - s.me
        s.form(s.me in S and (kid, msg) in s.ok and mac == s.under_layer(kid, setup, a, "approve", (a, s.me), (g, H(msg)), names))
        pad = s.under_layer(kid, setup, l, "top", s.ends(l) if s.net.keeps("numbers") else (0, 1), (H("d", g, msg),), names)
        if not s.corrupt:
            s.net.released.append((kid, msg, a))
        return pad


# ---- the coordinator
def hosts(n, form, bad=()): return [Host(n, j, form, j in bad) for j in range(N)]
def turned(n, out): return [{l: out[l][j] for l in range(N) if l != j} for j in range(N)] if all(n.show(out)) else None
def each(n, xs): return xs if all(x is not None for x in n.show(xs)) else None


def setup(n, hs, opts, apart=False, told=None, inner=None):
    """A run for pair keys and a set-up. opts may differ by holder. inner gives the options of a set-up that stands apart, or "none" for a run alone."""
    salts = each(n, [h.start(cards=[x.card for x in hs], opts=opts[h.me] if isinstance(opts, tuple) else opts, apart=apart) for h in hs])
    cts = salts and turned(n, [h.name_run(salts=salts) for h in hs])
    macs = cts and turned(n, [h.pair(cts=cts[h.me], **(dict(told=told(cts, h.me)) if told else {})) for h in hs])
    names = macs and each(n, [h.store(what="run", macs=macs[h.me]) for h in hs])
    if not names or not apart or inner == "none":
        return names and names[0]
    return later(n, hs, names[0], opts if inner is None else inner)


def later(n, hs, run, opts):
    salts = each(n, [h.start_setup(run=run, opts=opts) for h in hs])
    macs = salts and turned(n, [h.name_setup(salts=salts) for h in hs])
    names = macs and each(n, [h.store(what="setup", macs=macs[h.me]) for h in hs])
    return names and names[0]


def batch(n, hs, kid, su, S=(0, 1)):
    """Key generation if kid is the options of a profile."""
    salts = each(n, [h.salt(kid=kid, setup=su) for h in hs])
    macs = salts and turned(n, [h.join(kid=kid, setup=su, S=S, salts=salts) for h in hs])
    out = macs and each(n, [h.passed(macs=macs[h.me]) for h in hs])
    return out and out[0]


def admit(hs, kid, su): return all([h.admit(kid=kid, setup=su) for h in hs])


def fresh(n, hs, su, told=None):
    salts = each(n, [h.start_fresh(setup=su) for h in hs])
    eks = salts and each(n, [h.fresh_key(salts=salts) for h in hs])
    links = eks and turned(n, [h.fresh_send(eks=eks) for h in hs])
    cts = links and [{l: x[0] for l, x in d.items()} for d in links]
    out = links and each(n, [h.fresh_end(links=links[h.me], **(dict(told=told(cts, h.me)) if told else {})) for h in hs])
    return bool(out) and all(out[a][b] == out[b][a] for a in range(N) for b in range(a))


def signed(n, hs, kid, su, S, msg=b"m"):
    for h in hs:
        h.ok.add((kid, msg))
    g, a = batch(n, hs, kid, su, S), N - sum(S)
    agree = g and each(n, [h.run(g=g, msg=msg) for h in hs])
    macs = agree and n.show(hs[a].approve(kid=kid, setup=su, S=S, g=g, msg=msg))
    pads = macs and [n.show(hs[j].sign(g=g, msg=msg, mac=macs[j])) for j in S]
    return bool(pads) and pads[0] == pads[1] is not None and all(agree[x][y][0] == agree[y][x][1] for x in range(N) for y in range(N) if x != y)


def life(n, opts=BOTH, apart=False, sets=3, keys=2, falls=None):
    """Several set-ups and keys, each key on each set-up, with signatures under all signer sets, a fresh run and a restart."""
    hs = hosts(n, opts)
    runs, sus = [], []
    for _ in range(sets):
        runs.append(setup(n, hs, opts, apart, inner="none"))
        sus.append(runs[-1] and (later(n, hs, runs[-1], opts) if apart else runs[-1]))
    sus.append(all(sus) and later(n, hs, runs[0], opts))      # a second set-up on the first run
    good = all(sus)
    kids = [batch(n, hs, opts, sus[0]) for _ in range(keys)] if good else []
    good = good and all(kids) and all([admit(hs, k, u) for k in kids for u in sus[1:]]) and fresh(n, hs, sus[0])
    for i, (k, u) in enumerate((k, u) for k in kids for u in sus if good):
        good = good and all([signed(n, hs, k, u, S) for S in ((0, 1), (0, 2), (1, 2))])
        if i == 1:
            hs[0].restart()
        if i == 2 and falls is not None:
            hs[falls].fall()
    return good


def honest(n, opts, apart, falls):
    return life(n, opts, apart, falls=falls) and not unnamed(n) and not crowd(n, *MOST) and not crowd(n, "seed", uses=("src",), every=True)


def resent(n):
    """A ciphertext is replayed, one is copied to another place and one is sent back to its sender, in a run with option 1."""
    hs, seen = hosts(n, BOTH), []
    su = setup(n, hs, BOTH, told=lambda cts, j: seen.append(cts) or {l: (cts[l][j], cts[j][l]) for l in cts[j]})
    salts = each(n, [h.start(cards=[x.card for x in hs], opts=BOTH, apart=False) for h in hs])
    cts = turned(n, [h.name_run(salts=salts) for h in hs])
    cts[2] = {0: seen[0][2][0], 1: seen[0][2][0]}
    cts[0][1] = cts[1][0]
    return bool(su) and all([h.pair(cts=cts[h.me]) for h in hs]) and not unnamed(n) and not crowd(n, *MOST)


def false_fresh(n):
    """The plain key of an honest host comes in place of a fresh key. The secret toward it takes no place, and no first key is formed."""
    hs, other = hosts(n, BOTH), Host(n, 2, 0)
    su = setup(n, hs, BOTH)
    salts = each(n, [h.start_fresh(setup=su) for h in hs])
    eks = each(n, [h.fresh_key(salts=salts) for h in hs])
    links = turned(n, [hs[0].fresh_send(eks=eks[:2] + [other.ek])] + [h.fresh_send(eks=eks) for h in hs[1:]])
    return hs[0].fresh_end(links=links[0]) is None and not replay(n, other, links[2][0][0])


def copied(n):
    """Corrupt holder 2 gives the plain key of an honest host as its own, with option 1. The secret toward it takes no place."""
    hs, other = hosts(n, BOTH, (2,)), Host(n, 2, 0)
    cards = [hs[0].card, hs[1].card, n.card(hs[2], other.ek, CT)]
    salts = each(n, [h.start(cards=cards, opts=BOTH, apart=False) for h in hs[:2]])
    return not replay(n, other, n.show(hs[0].name_run(salts=salts + [n.rng.bytes(32)]))[2]) and not n.refused


# ---- plays
def crowded(n, kind, apart=False): return life(n, BOTH, apart) and crowd(n, kind)
def anything(n, apart): return not honest(n, BOTH, apart, None)      # a stall, or a finding of the judges on secrets and on all kinds of keys


def joined(n, opts, again):
    """Three runs that are one with their set-ups. A key signs on each set-up, where the count holds with option 2 or without, or on a later set-up on each run. The judge reads labels of batches."""
    hs = hosts(n, opts)
    sus = [setup(n, hs, opts) for _ in range(3)]
    sus = [later(n, hs, u, opts) for u in sus] if again else sus
    kid = batch(n, hs, opts, sus[0])
    return all([admit(hs, kid, u) for u in sus[1:]]) and all([signed(n, hs, kid, u, (0, 1)) for u in sus]) and crowd(n, "pair", uses=("pad", "join"), every=not again)


def unlike(n):
    """The callers of a run that stands apart give unlike options, in all 60 ways. Its name does not hash them."""
    for opts in product(range(4), repeat=N):
        hs = [Host(n, j, opts[j]) for j in range(N)]
        setup(n, hs, opts, True, inner="none")
        if any(opts[a] != opts[b] and hs[a].disk["runs"].keys() & hs[b].disk["runs"].keys() for a in range(N) for b in range(a)):
            return True


def alone(n, inner):
    """Three runs with both options that stand apart, alone or under set-ups with other options."""
    hs = hosts(n, BOTH)
    return all([setup(n, hs, BOTH, True, inner=inner) for _ in range(3)]) and crowd(n, "pair")


def plain_ends(n, opts, most):
    """Three runs that stand apart, where no end has option 2, so the count is 2R' = 6. A ciphertext is changed on its way, so that two ends form unlike keys. The judge reads the MACs."""
    hs = hosts(n, opts)
    for _ in range(3):
        salts = each(n, [h.start(cards=[x.card for x in hs], opts=opts, apart=True) for h in hs])
        cts = turned(n, [h.name_run(salts=salts) for h in hs])
        cts[0][1] = n.rng.bytes(32)
        macs = turned(n, [h.pair(cts=cts[h.me]) for h in hs])
        [h.store(what="run", macs=macs[h.me]) for h in hs]
    return crowd(n, "pair", uses=("echo",), every=True, most=dict(pair=most))


def mixed(n, opts=(BOTH, CT, CT)):
    """Three runs that stand apart, whose ends differ in option 2 alone. If the ends store a run, they start a set-up on it."""
    hs = [Host(n, j, opts[j]) for j in range(N)]
    for run in filter(None, [setup(n, hs, opts, True, inner="none") for _ in range(3)]):
        salts = [h.start_setup(run=run, opts=opts[h.me]) for h in hs]
        [h.name_setup(salts=salts) for h in hs]
    return crowd(n, "pair")


def replay(n, victim, ct, restart=False):
    """The ciphertext comes again in a run with no ciphertexts in the input, beside two corrupt parties of another list."""
    if restart:
        victim.restart()
    hs = [victim if j == victim.me else Host(n, j, 0, True) for j in range(N)]
    salts = each(n, [h.start(cards=[x.card for x in hs], opts=0, apart=False) for h in hs])
    cts = salts and turned(n, [h.name_run(salts=salts) for h in hs])
    if cts:
        victim.pair(cts=cts[victim.me] | {victim.peers[0]: ct})
    return no_ciphertext(n)


def second_form(n, restart):
    hs, seen = hosts(n, BOTH), []
    su = setup(n, hs, BOTH, told=lambda cts, j: seen.append(cts) or {l: (cts[l][j], cts[j][l]) for l in cts[j]})
    return bool(su and batch(n, hs, BOTH, su)) and replay(n, hs[2], seen[0][2][0], restart)


def listed_plain(n, asked=False):
    """Holder 2 serves the plain form. It stands on the list of a named run and sends nothing there. Callers may ask for its key with option 1."""
    hs = [Host(n, 0, BOTH), Host(n, 1, BOTH), Host(n, 2, 0)]
    if asked:
        hs[2].card = hs[2].give(form=CT)
    salts = each(n, [h.start(cards=[x.card for x in hs], opts=BOTH, apart=False) for h in hs[:2]])
    cts = salts and n.show(hs[0].name_run(salts=salts + [n.rng.bytes(32)]))
    return bool(cts) and replay(n, hs[2], cts[2])


def other_copy(n, side, late):
    """The message holds a copy of both ciphertexts for the input, and one of them is another string."""
    x, hs = n.rng.bytes(32), hosts(n, BOTH)
    told = lambda cts, j: {l: ((x, cts[j][l]), (cts[l][j], x))[side] for l in cts[j]}
    su = setup(n, hs, BOTH, told=None if late else told)
    if late and su:
        fresh(n, hs, su, told)
    return other_string(n)


def again(n):
    """A ciphertext of one run with option 1 comes again in a second one, beside a new ciphertext of the receiver."""
    hs, seen = hosts(n, BOTH), []
    su = setup(n, hs, BOTH, told=lambda cts, j: seen.append(cts) or {l: (cts[l][j], cts[j][l]) for l in cts[j]})
    salts = each(n, [h.start(cards=[x.card for x in hs], opts=BOTH, apart=False) for h in hs])
    cts = turned(n, [h.name_run(salts=salts) for h in hs])
    return bool(su and hs[2].pair(cts=cts[2] | {0: seen[0][2][0]})) and two_strings(n)


def stall(n): return not setup(n, hosts(n, BOTH), BOTH)


def plain_run(n):
    """A set-up with both options stands on a run with none."""
    hs = hosts(n, 0)
    su = setup(n, hs, 0, True, inner=BOTH)
    return bool(su and batch(n, hs, BOTH, su)) and no_ciphertext(n)


def plain_setup(n, first):
    """The holders have new ML-KEM keys of the plain form, and a set-up on them is taken for a key with both options."""
    hs = hosts(n, BOTH)
    kid = BOTH if first else batch(n, hs, BOTH, setup(n, hs, BOTH))
    for h in hs:
        h.rekey(0)
    su = setup(n, hs, 0)
    return bool(batch(n, hs, kid, su) if first else admit(hs, kid, su)) and no_ciphertext(n)


def shared(n, kind, uses, apart=False):
    """Set-ups with both options also serve a key without option 2. Its later labels name no set-up, and on runs that stand apart its labels of batches name no run."""
    hs = hosts(n, BOTH)
    sus = [setup(n, hs, BOTH, apart) for _ in range(3)]
    kid = batch(n, hs, CT, sus[0])
    return bool(kid) and all([admit(hs, kid, u) for u in sus[1:]]) and all([signed(n, hs, kid, u, (0, 1)) for u in sus]) and crowd(n, kind, uses=uses)


def search(n, how, opts=BOTH, count=64, bits=16, calls=2048):
    """Holder 1 is corrupt. Approver 2 answers on one value of g under many layer keys, and one search meets all keys that the label does not tell apart.
    A judge counts these keys in the honest calls. The play gives True at a release that the approver did not approve."""
    n.short, hs, g, m, m2 = bits, hosts(n, opts, (1,)), n.rng.bytes(32), b"m", b"other"
    sus = [setup(n, hs, opts) for _ in range(count if how != "keys" else 1)]
    kids = [batch(n, hs, opts, sus[0]) for _ in range(count if how == "keys" else 1)]
    both = [(k, u) for k in kids for u in sus if u == sus[0] or admit(hs, k, u)]
    names = dict(names=both[0]) if how == "told" else {}
    shown = lambda k, u: both[0] if names else (k, u)
    seen = {}
    for k, u in both:
        hs[2].ok.add((k, m))
        seen.setdefault(n.layer_label(opts, *shown(k, u), (2, 0), (g, H(m))), {})[hs[2].approve(kid=k, setup=u, S=(0, 1), g=g, msg=m, **names)[0]] = (k, u)
    label, macs = max(seen.items(), key=lambda x: len(x[1]))
    n.targets = max(k for _, k in counts(n, ("layer",), ("approve",), True))
    for x in n.rng.choice(1 << bits, calls, replace=False):
        key = int(x).to_bytes(32, "little")
        if flow(32, "F", key, ("approve", label)) in macs:
            k, u = macs[flow(32, "F", key, ("approve", label))]
            hs[0].ok.add((k, m2))
            g2 = batch(n, hs, k, u)
            hs[0].sign(g=g2, msg=m2, mac=flow(32, "F", key, ("approve", n.layer_label(opts, *shown(k, u), (2, 0), (g2, H(m2))))), **names)
            break
    return any((k, msg) not in hs[a].ok for k, msg, a in n.released)


def many(n, how): return search(n, how) and n.targets > 1


NONE, OTHER, FORGED = "a hidden secret is hashed with no ciphertext", "a hidden secret is hashed beside another string", "a search meets many layer keys at each call, and a signer releases with no approval"
more = lambda what: "more hidden %s under one address than the count allows" % what
TABLE = [
    ("run fits", NONE, [plain_run]), ("run fits", more("pair keys"), [P(alone, inner=CT)]),
    ("set up fits", NONE, [P(plain_setup, first=True), P(plain_setup, first=False)]),
    ("set up fits", more("pair keys") + ", in labels of approvals", [P(shared, kind="pair", uses=("agree",))]),
    ("set up fits", more("seeds") + ", in labels of runs after the message", [P(shared, kind="seed", uses=("runmask",))]),
    ("set up fits", more("pair keys") + ", in labels of batches on runs that stand apart", [P(shared, kind="pair", uses=("pad", "join"), apart=True)]),
    ("note", NONE, [P(second_form, restart=False)]), ("note kept", NONE, [P(second_form, restart=True)]), ("listed forms", NONE, [listed_plain]),
    ("form given", NONE, [P(listed_plain, asked=True)]),
    *[(r, OTHER + (", in a fresh run" if late else ", in a run for pair keys"), [P(other_copy, side=i, late=late)]) for i, r in enumerate(("own ciphertext", "peer ciphertext")) for late in (False, True)],
    ("each beside its secret", OTHER, [lambda n: life(n, sets=1, keys=1) and other_string(n)]),
    ("each beside its secret", "after a replay a hidden secret is hashed beside two strings", [again]),
    ("order", "honest runs stall", [stall]),
    ("set-up under pair keys", more("pair keys") + ", without option 2", [P(joined, opts=CT, again=False)]), ("pair under pair keys", more("pair keys"), [P(crowded, kind="pair")]),
    ("set-up under pair keys", more("seeds") + ", with option 2", [P(crowded, kind="seed"), P(crowded, kind="seed", apart=True)]),
    ("run in its MACs", more("pair keys") + ", at ends without option 2 beside an end with it", [mixed]),
    ("run in its MACs beside A14", more("pair keys") + ", after ends with unlike options store one run", [mixed]),
    ("run in its MACs beside A14", "ends with unlike options store one run", [unlike]),
    ("run in its MACs beside A14, run under pair keys", more("pair keys"), [P(alone, inner="none")]),
    ("run under pair keys", more("pair keys"), [P(crowded, kind="pair", apart=True), P(joined, opts=BOTH, again=True)]),
    ("run under pair keys", "ends with unlike options store one run", [unlike]),
    ("set-up under seeds", more("seeds"), [P(crowded, kind="seed")]), ("set under seeds", more("seeds"), [P(crowded, kind="seed")]),
    ("kid under layer keys", FORGED, [P(many, how="keys")] * 3), ("set-up under layer keys", FORGED, [P(many, how="set-ups")] * 3),
    ("names formed", FORGED, [P(many, how="told")] * 3), ("numbers", more("layer keys"), [P(crowded, kind="layer")]),
    ("kid under own keys", more("own keys"), [P(crowded, kind="own")]), ("owner under own keys", more("own keys"), [P(crowded, kind="own")]),
    ("kid in own key", more("fresh bytes"), [P(crowded, kind="bytes")]), ("owner in own key", more("fresh bytes"), [P(crowded, kind="bytes")]),
]
IDLE = [("set-up under own keys", "the set-up under own keys", [P(anything, apart=False), P(anything, apart=True)])]

if __name__ == "__main__":
    bad = []

    def check(text, ok):
        print("ok  " if ok else "FAIL", text)
        bad.extend([] if ok else [text])

    runs = [P(honest, opts=o, apart=a, falls=f) for o in range(4) for a in (False, True) for f in (None, 0, 1, 2)]
    controls(check, [(r, r + ": " + t, p) for r, t, p in TABLE], IDLE, runs + [resent, copied, false_fresh], World)
    print("rows %d with %d plays, idle rows %d, releases in honest runs %d" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE), sum(p(w) and len(w.released) for i, p in enumerate(runs) for w in [World(i)])))
    got = [next(k for k in range(9) if not plain_ends(World(i, ("run in its MACs",)), o, k)) for i, o in enumerate((0, CT))]
    check("with no name in the MACs of three runs where no end has option 2, pair keys under one address, with option 1 or without (2R' = 6): %d; %d" % tuple(got[::-1]), got == [6, 6])
    w = World(0, ("listed forms",))
    check("with no list of one form, ends with unlike options still store no run, and only the test of MACs refuses", not unlike(w) and {r[1] for r in w.refused} == {"store"})

    def tries(how, opts, drop, count=64):
        """Forgeries in count searches, and the least and most layer keys that a call meets."""
        worlds = [World(100 + i, drop) for i in range(count)]
        return sum([search(w, how, opts) for w in worlds]), min(w.targets for w in worlds), max(w.targets for w in worlds)

    print("a search of 2,048 calls finds a given key of 16 bits with chance 1/32, and one of 64 keys with chance %.2f" % (1 - (1 - 1 / 32) ** 64))
    for how, rule in (("keys", "kid under layer keys"), ("set-ups", "set-up under layer keys"), ("told", "names formed")):
        kept, gone = tries(how, BOTH, ()), tries(how, BOTH, (rule,))
        check("%s: forgeries in 64 searches, and layer keys at a call: %d, %d to %d under all rules; %d, %d to %d without the rule" % (rule, *kept, *gone),
              kept[0] <= 7 and kept[1:] == (1, 1) and gone[0] >= 45 and gone[1:] == (64, 64))
    for how in ("keys", "set-ups"):
        got = tries(how, CT, ())
        check("without option 2 the search over %s works under all rules: forgeries in 64 searches, and layer keys at a call: %d, %d to %d" % (how, *got), got[0] >= 45 and got[1:] == (64, 64))
    sys.exit(1 if bad else 0)
