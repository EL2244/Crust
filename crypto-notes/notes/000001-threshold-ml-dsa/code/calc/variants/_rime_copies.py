"""Parties for rime_copies_inputs.py. They run the Python reference of Rime (code/rime/reference) on bytes, behind a host that the specification leaves to the caller.

The code of the reference is not changed. To drop a rule, a test of the reference or of the host is skipped, a field of a hash leaves, joins or is replaced, a key or an output turns to zeros,
the host forms or keeps a value in another way, or the game leaves out a premise.
The game gives the adversary chosen bytes, copies and falls, logs what honest parties send, and says whether a play stays inside Theorems 4 and 5.
"""
import copy
import importlib
import sys
from functools import lru_cache
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _inputs_kit import Net, Party, Refused, step

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "rime" / "reference"))
fips, core, K, sign, suites = map(importlib.import_module, "fips core keygen sign suites".split())
Record, le, split, xor, q, code = core.Record, core.le, core.split, core.xor, core.q, core.set_code
RAW, NOW, BASE = Record(H=core.H, HK=core.HK, F=core.F, best=core._best_offset), Record(net=None, who=None, wanted=(), missing=0), set()

# Tests of the reference that have a row, by the words with which they refuse.
TESTS = {"core": {"a state of another key": "gid of a state"}, "keygen": {"the own entry was changed": "own entry", "signature": "signed entry", "coin": "coin opens", "tag": "tag of a deal", "deal": "digest of a deal", "opening": "zeros", "pair key": "pair identifiers",
                    "piece": "images", "the data hold another description": "own description"},
         "sign": {"the own handle is not listed": "own handle", "another signer set": "kept set", "the own digest is not listed": "own digest", "a seed does not open its digest": "seeds open", "tag": "tags"}}
# Fields of hashes that have a row, by tag and place.
FIELDS = {b"run": {0: "seed in run"}, b"round": {0: "view in round", 3: "entry in round"}, b"pair": {1: "view in pair"}, b"open": {1: "view in lock"},
          b"group": {1: "view in gid", 2: "public in gid"}, b"certify": {0: "gid in certify", 2: "box in certify"}, b"box": {0: "seed in box"},
          b"piece/key": {1: "sid in piece key"}, b"piece": {0: "sid in piece label"}, b"commit": {0: "gid in commit", 1: "place in commit"}, b"mask": {0: "lb in mask", 1: "j in mask"},
          b"token": {0: "gid in token", 1: "party in token", 4: "set in token", 5: "handles in token", 6: "bytes in token"},
          b"session": {0: "gid in ssid", 1: "mu in ssid", 2: "set in ssid", 3: "digests in ssid", 4: "sum in ssid", 5: "handles in ssid"}, b"challenges": {0: "ssid in lb", 1: "picks in lb"}}


class Stop(Refused, core.Abort):
    def __init__(e, why): Exception.__init__(e, why); e.party = 0


def uses(rule):
    """False if a rule on how a value is formed is dropped. All parties form it alike."""
    NOW.net.met.add(rule)
    return rule not in NOW.net.drop


def tests(module):
    def require(holds, why, party=0):
        rule, who = TESTS.get(module, {}).get(why), NOW.who
        if why == "certification":      # with the rule dropped, one certification may be missing
            NOW.missing += not holds
            rule, holds = "all certify", holds or not uses("all certify") and NOW.missing < 2
        elif rule:
            holds = holds or not uses(rule)
        else:
            BASE.add(why)
        if not holds and not (who and who.corrupt and why not in ("too short", "too long")):
            raise Stop(rule or "base " + why)
    return require


def cut(tag, parts): return [x if k not in FIELDS.get(tag, ()) or uses(FIELDS[tag][k]) else b"" for k, x in enumerate(parts)]


def HK(tag, parts, size=64):
    if tag == b"draw":
        parts = [parts[0], parts[1] * uses("view in draw"), *parts[2:]]
        if parts[2] == b"m":
            parts[3:] = parts[3] * uses("place in coins"), parts[4] * uses("key in coins")
    return bytes(size) if tag == b"open" and not uses("locks") else RAW.HK(tag, cut(tag, parts), size)


def H(P, tag, parts, size=64):
    if tag == b"dkg/draw" and parts[1] == b"opening":
        parts = [*parts[:2], parts[2] * uses("view in op")]
    if tag == b"coin" and not uses("coins formed"):
        parts = [*parts, NOW.net.rng.bytes(32)]
    if tag == b"challenges" and not uses("all picks"):
        parts = [parts[0], b"".join(x if k in NOW.wanted else bytes(48) for k, x in enumerate(split(parts[1], 48)))]
    return RAW.H(P, tag, cut(tag, parts), size)


def seed_of_pad(key, purpose, counter, label): return RAW.F(key if purpose != core.TAG or uses("key of sd") else bytes(32), purpose, counter, label)
def nonce(P, key, tk, j): return drawn(P, key if uses("key of nonces") else bytes(32), core.NONCE, H(P, b"nonce", [tk, le(j, 2)]), (32 * P.places[0].V, 1), (P.places[0].V, 1))


@lru_cache(2048)
def few(P, rho, w):
    """Steering on the first 512 offsets. The proof takes any public score."""
    a0, a1, turns = core.columns(65, rho)
    w, r = core.phase(np.frombuffer(w, np.int64)), (core.isqrt(P.hid**2 + 49 * 2**26 // 12) * 24 // 10 * 4096 + q // 2) // q
    near = core.excess(r, (turns + core.coarse(w + a1).astype(np.int16)) % 256 - 128).astype(np.float32)
    e = int(np.argmin(np.einsum("ep,ep->e", near, near)))
    return e, w + a1 + core.rotate(a0, e)


def checked(data):
    NOW.missing = 0
    return RAW.check(data)


drawn, RAW.check, RAW.key_check, MEMO = lru_cache(512)(core.sample), K.check, core.key_check, {}
K.check, K.key_check = checked, lambda P, place, s: MEMO[k] if (k := (P.T, P.N, s.tobytes())) in MEMO else MEMO.setdefault(k, RAW.key_check(P, place, s))
core._best_offset = lambda P, rho, w: (RAW.best if NOW.net.full else few)(P, rho, w)
sign.F, sign.mask = seed_of_pad, lambda P, key, i, j, label: core.mask(P, key if uses("key of masks") else bytes(32), i, j, label)
for m in (core, K, sign):
    m.require, m.H = tests(m.__name__), H
core.HK = K.HK = HK


def passes(P, key, maker, ssid, hds):
    """A tag and a gate. Under all rules both come from one input, and a dropped rule changes the input of one of them."""
    part = lambda x: RAW.F(key, core.TAG, maker * uses("maker in " + x), ssid if uses("ssid in " + x) else RAW.H(P, b"list", [hds]))
    return part("tags")[:32] + (part("gates")[32:80] if uses("gates") else bytes(48))


class Signer(sign.Signer):
    """The signer of the reference, which tells the game what it binds, tests and sends."""

    def nonce(s, st, k): return nonce(s.P, s.a.key, st.tk, k)
    def tag_gate(s, st, j, maker): return passes(s.P, s.a.pair[j], maker, st.ssid, b"".join(st.hds))
    def name(s, y): return s.i, RAW.HK(b"log", [y.tobytes()])

    def keep(s, st, step):
        st.at = getattr(st, "at", (s.i, s.g.gid))
        super().keep(st, step)

    def take(s, r, step):
        st = super().take(r, step)
        core.require(st.at == (s.i, s.g.gid), "a state of another key")
        return st

    def set_flags(s, st, nonces):
        NOW.wanted = set(nonces)
        out = super().set_flags(st, nonces)
        NOW.net.flags += [(s.name(y), st.picks[k].ctilde, int(st.flags[k])) for k, y in nonces.items()]
        return out

    def responses(s, st, nonces, wanted):
        NOW.net.sent += [(s.name(nonces[k]), st.picks[k].ctilde, (s.g.gid, st.S, st.lb, k)) for k in map(int, np.flatnonzero(wanted))]
        return super().responses(st, nonces, wanted)


def acts(f):
    def run(s, **msg):
        was, NOW.who = NOW.who, s
        try:
            return f(s, **msg)
        finally:
            NOW.who = was
    run.__name__ = f.__name__
    return run


class Host(Party):
    """One party. Seed, description, counts, words, recovery data and stored replies lie on disk, and runs and processes in memory.
    The field chosen is a move of the larger games. The field told is a field of the request."""

    def __init__(s, net, i, seed, corrupt=False):
        super().__init__(net, i, corrupt)
        s.seed, s.desc, s.in_use, s.cap, s.words, s.data, s.book = seed, None, None, dict(runs=99, sessions=99), {}, {}, {}
        s.disk, s.runs, s.proc = {}, {}, {}

    def bytes(s, size, chosen, what, told=None):
        if chosen is not None:
            s.net.hits.add((s.name, what))
        return chosen or (s.fresh(size) if s.keeps("own source") or told is None else told)

    def holds(s, x):
        if x is None:
            raise Refused("not held")
        return x

    def restart(s):
        s.runs, s.proc = {}, {}
        s.disk.update({k: v * s.keeps(k[0] + " on disk") for k, v in s.disk.items()})

    def leaves(s, what, act, crash, drop):
        """A counted message. Once the step has passed, the cap is tested and the count rises. crash ends the process once the message has left."""
        early = not s.keeps("refusals count nothing")
        s.disk[what] = s.disk.get(what, 0) + early
        out = act()
        if not s.keeps("stored last"):
            s.book[s.at] = out
        if s.keeps(what[0] + " capped") and s.disk[what] - early >= s.cap[what[0]]:
            drop()
            raise Refused(what[0] + " capped")
        first = early or s.keeps(what[0] + " raised first")
        s.disk[what] += first and not early
        if what[0] == "sessions":
            s.disk["uses", s.word] += 1
        if crash:
            s.restart()
        else:
            s.disk[what] += not first
        return out

    def filed(s, new, act, *at):
        """A step runs if new is set. Else it is a repeat, which gets stored bytes."""
        if new:
            s.at = at
            s.book[at] = act()
        return s.holds(s.book.get(at))

    def under(s, name): return name if s.keeps("names") or s.corrupt else None      # With no names, runs and stored replies are found by the requester alone.

    def named(s, act, step, gid, name):
        at = step, gid, s.under(name)
        return s.filed(at not in s.book, act, *at)

    def on_state(s, act, step, gid, req):
        """A waiting state runs, also on bytes that came before. A host that looks for stored bytes first meets the same moves from a new requester."""
        p = s.holds(s.proc.get(gid))
        return s.filed(getattr(p.states.get(req[:64]), "step", 0) == step, lambda: act(p), step, gid, req if s.keeps("filed by request") else req[:64])

    @step("run", "chosen?", "told?")
    @acts
    def start(s, run, chosen=None, told=None):
        def act():
            s.runs[run] = K.Party(s.seed, s.desc, x := s.bytes(32, chosen, "run", told))
            s.net.drawn[s.name, run] = None if chosen else x
            s.net.served.add((s.name, chosen))
            return s.runs[run].message()
        run = s.under(run)
        return s.named(act, "start", None, run)

    @step("run", "round", "reply", "crash?")
    @acts
    def takes(s, run, round, reply, crash=False):
        def act():
            out = s.leaves(("runs",), lambda: r.step(reply), crash, lambda: s.runs.pop(run)) if r.k == 1 else r.step(reply)
            if r.k > 4:
                s.net.certified.add((s.name, run, K.group(r.d, r.views[4], r.public).gid))
            return out
        r = s.runs.get(run := s.under(run))
        return s.filed(r and (r.k == round or not s.keeps("round of a reply")), act, run, round, reply)

    def reply(s, run, reply, crash=False, round=0): return s.takes(run=run, round=round or getattr(s.runs.get(s.under(run)), "k", 0), reply=reply, crash=crash)      # The sender names the open round unless a play names another.

    @step("data")
    @acts
    def recover(s, data):
        a = K.recover(s.seed, s.desc, data)
        s.need(own_description=a.i == s.name)
        s.proc[a.g.gid], s.data[a.g.gid] = Signer(a), data
        return a.g.gid

    @step("gid")
    @acts
    def ack(s, gid): return s.filed(("ack", gid) not in s.book, lambda: K.acknowledge(s.seed, s.desc, gid, s.holds(s.data.get(gid)), s.fresh(32)), "ack", gid)

    @step("gid", "name", "chosen?", "told?")
    @acts
    def offer(s, gid, name, chosen=None, told=None): return s.named(lambda: s.holds(s.proc.get(gid)).offer(s.bytes(48, chosen, "offer", told)), "offer", gid, name)

    @step("gid", "req", "chosen?", "told?")
    @acts
    def commit(s, gid, req, chosen=None, told=None):
        def act(p):
            out = p.commit(req, s.bytes(48, chosen, "commit", told))
            p.states[req[:64]].made = object()
            return out
        return s.on_state(act, sign.COMMIT, gid, req)

    def approves(s, *ask):
        named = [s.keeps(x + " approved") for x in ("gid", "set", "context", "message")]
        left = [w for w, k in s.words.items() if all(a == b or not x for a, b, x in zip(w, ask, named)) and (s.disk.setdefault(("uses", w), 0) < k or not s.keeps("uses counted"))]
        s.need(gid_in_use=ask[0] == (s.in_use or ask[0]), approved=left)
        s.word = left[0] if left else None
        s.disk.setdefault(("uses", s.word), 0)
        return True

    @step("gid", "req", "crash?")
    @acts
    def reveal(s, gid, req, crash=False):
        def act(p):
            out = s.leaves(("sessions", gid), lambda: p.reveal(req, s.approves), crash, lambda: p.states.pop(req[:64]))
            st = p.states[req[:64]]
            s.net.bound.append(Record(i=s.name, gid=gid, tk=st.tk, ssid=st.ssid, S=st.S, list=(gid, st.S, *st.hds), listed=st.cms[st.S.index(s.name)] == st.cm, made=st.made, mu=st.mu))
            return out
        return s.on_state(act, sign.REVEAL, gid, req)

    @step("gid", "req")
    @acts
    def sign(s, gid, req): return s.on_state(lambda p: p.sign(req), sign.SIGN, gid, req)

    @step("gid", "req")
    @acts
    def respond(s, gid, req): return s.on_state(lambda p: p.respond(req), sign.RESPOND, gid, req)

    def say(s, *word, times=1): s.words[word] = s.words.get(word, 0) + times * (word not in s.words or s.keeps("words add"))


class Desk(Party):
    """The group. Its operators give pid and their word on one gid."""

    def __init__(s, net, pid): super().__init__(net, "group"); s.pid, s.word, s.published = pid, None, None

    @step("record")
    @acts
    def publish(s, record):
        gid = K.confirmed(s.pid, record).gid
        s.need(word_of_the_group=gid == s.word)
        s.published = gid
        return gid


class Reader(Party):
    """A relying party. It has pid and gid from the group."""

    def __init__(s, net, pid, gid): super().__init__(net, "reader"); s.pid, s.gid = pid, gid

    @step("data", "ctx", "msg", "sig")
    @acts
    def accepts(s, data, ctx, msg, sig):
        g = K.check(data)
        s.need(pid_at_reader=g.d.pid == s.pid, gid_at_reader=g.gid == s.gid)
        try:
            MLDSA65PublicKey.from_public_bytes(g.pk).verify(sig, msg, ctx)
            return True
        except InvalidSignature:
            return False


class Game(Net):
    def __init__(n, seed=0, drop=(), full=False):
        super().__init__(seed, drop)
        n.seed, n.full, n.hits, n.C, n.fell = seed, full, set(), set(), set()
        n.drawn, n.served, n.copied, n.certified, n.bound, n.flags, n.sent = {}, set(), set(), set(), [], [], []
        NOW.net, NOW.who = n, None

    def name(n): return n.rng.bytes(8)

    # Moves of the larger games
    def twin(n, h, run, name):
        h.runs[name] = copy.deepcopy(h.runs[run])
        n.copied |= {(h.name, run), (h.name, name)}

    def save(n, h, gid, hd):
        n.hits.add((h.name, "copy"))
        return copy.copy(h.proc[gid].states[hd])

    def resume(n, h, gid, saved): h.proc[gid].states[saved.hd] = copy.copy(saved)

    def beside(n, h):
        """A second process of the host, on the same disk."""
        x = Host(n, h.name, h.seed)
        x.disk, x.cap, x.words, x.desc = h.disk if uses("one count") else dict(h.disk), h.cap, h.words, h.desc
        return x

    def fall(n, h):
        h.corrupt = True
        n.fell.add(h.name)

    # Premises
    def bad(n, rule): return n.C | (n.fell if uses(rule) else set())

    def four(n):
        """The play has not lost by the rule of Theorem 4, or one of the conditions holds that must keep it from losing."""
        C = n.bad("final set in sessions")
        mine = [b for b in n.bound if b.i not in C]
        done = [b for b in mine if set(b.S) - C <= {x.i for x in mine if x.ssid == b.ssid}]
        most = lambda key, bs: max([len({x.ssid for x in bs if key(x) == key(b)}) for b in bs], default=0)
        lost = most(lambda b: (b.i, b.tk), [b for b in done if b.listed]) > 1
        once = all(any(len({x.ssid for x in mine if (x.i, x.list) == (i, b.list)}) < 2 for i in set(b.S) - C) for b in done)
        sound = all(set(b.S) - C - {i for i, _ in n.hits} for b in done)
        fresh = most(lambda b: id(b.made), mine) < 2 and not any(w == "commit" and i not in C for i, w in n.hits)
        return not uses("rule of loss") or not lost or once or sound or fresh

    def five(n, gid):
        """A sound run certified gid, or some honest party made sound runs only."""
        C = n.bad("final set in runs")
        sound = {r for r, x in n.drawn.items() if x and r[0] not in C and r not in n.copied and (r[0], x) not in n.served}
        every = {i for i, _ in sound} - {r[0] for r in n.drawn.keys() | n.copied if r not in sound}
        return not uses("one sound run") or bool(every) or any((i, r) in sound for i, r, g in n.certified if g == gid)

    # What shows
    def honest(n, log): return [x for x in log if x[0][0] not in n.C]

    def released(n):
        sent = n.honest(n.sent)
        return {(y, c) for y, c, at in sent if set(at[1]) - n.C <= {z[0] for z, d, to in sent if (d, to) == (c, at)}}

    def twice(n): return any(a[0] == b[0] and a[1] != b[1] for a in n.released() for b in n.released())
    def tested_twice(n): return any(a[0] == b[0] and a[1] != b[1] for a in n.honest(n.flags) for b in n.honest(n.flags))
    def retried(n): return any((y, c, 0) in n.flags for y, c in n.released())
    def foretold(n, named): return any(c in named for _, c in n.released())
