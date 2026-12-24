"""Majority Moulin with keys for one run, on messages.

Run:  python3 moulin_sketches_blame.py   (under a minute)

A resharing among 4, 7 or 10 on each side, with values as linear forms, so that the rank of the view says whether the key shows.
Hashes, signatures and the KEM are ideal. Each row is played among 4 with one cheater and among 7 with two.
"""
import sys

from _inputs_kit import controls
from _moulin_fresh_keys import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def falls(W): return W.fixes() > 0
def others(W, *n): return [x for x in W.all if x not in n]


def stand_in(W, N, how):
    """Honest side 1 shows its seed while the other honest sides can still take a task, and the adversary plays it toward them."""
    W.start(N, False)
    old = Run(W).open().failed(W.all) if how == "run" else []
    r, coins = Run(W), None
    if how == "list":
        r.nonces(W.all)
        r.cipher(others(W, 1)), r.cipher([1], lambda n: {x: r.two[x] for x in [1] + W.bad})
        coins = r.forge(1)
        r.hand(others(W, 1))
    else:
        r.open()
    if how == "after":
        r.deal(others(W, 1), W.old, W.new)
    if how == "restart":
        [r.p[n].save() for n in W.good]
    sigs = dict(none=lambda: [], run=lambda: old, list=lambda: r.failed([1] + W.bad), repeat=lambda: r.failed(W.bad[:1]) * len(W.all), after=lambda: r.failed(W.all), task=lambda: r.failed(W.all),
                restart=lambda: r.failed(W.all), hash=lambda: Run(W).open().failed(W.all, h=lambda n: r.h), bare=lambda: [])[how]()
    got = (r.ask("bare", [1]) if how == "bare" else r.reveal([1], sigs)).get(1, {})
    if how == "restart":
        [r.p[n].restart() for n in W.good if n != 1]
    r.ghost(1, got.get("seed"), coins or got.get("coins"))
    r.go([1] if how == "after" else None)
    return falls(W)


def plant(W, N, how):
    """The first committee reshares to itself. The old sides are told of a dispute, the honest ones show their seeds, and the new sides are handed a false key.
    name: one signature serves both numbers. ask, first: an old side is asked for both numbers, in either order. cross: each side is asked for the number of the other."""
    r, other = Run(W.start(N, True)).open(), lambda n: n - NEW if n > NEW else NEW + n
    sigs = r.failed(W.old, **(dict(number=other) if how in ("first", "cross") else {}))
    sigs += dict(name=lambda: [(NEW + n, g) for n, g in sigs], ask=lambda: r.failed(W.old, number=other), first=lambda: r.failed(W.old), cross=lambda: r.failed(W.new, number=other))[how]()
    honest = [n for n in W.old if n not in W.bad]
    got = r.reveal(honest, sigs)
    [r.ghost(n, got.get(n, {}).get("seed"), got.get(n, {}).get("coins")) for n in honest]
    r.go(plant=0 * W.key + 7)
    return r.planted()


def disclosed(W, N):
    """After the task side 1 discloses, and the adversary sends the echo of the commit point in its name."""
    r = Run(W.start(N, False)).open()
    r.deal(W.all, W.old, W.new)
    r.ask("dealt", W.all, lambda n: dict(points={i: r.points[i][n] for i in W.old if i != n}))
    got = r.ask("disclose", [1])[1]
    g = r.ghost(1, got["seed"])
    g.task(old=W.old, new=W.new), g.dealt(points=dict.fromkeys(W.old[1:], 0))
    r.rest(dealt=False)
    return falls(W)


def false_key(W, N, how):
    """List 2 holds, at the number 1, a key whose seed the adversary knows."""
    W.start(N, how == "swap")
    seed, (sk, vk) = W.rng.bytes(32), W.pair("sig")
    W.tell(seed)
    if how == "run":
        q = Run(W).open()
        seed = W.dk(q.reveal([1], q.failed(W.all))[1]["seed"], q.h, 1)
    r = Run(W)
    r.nonces(W.all, **(dict(vks={1: vk}) if how == "view" else {}))
    ek, true = W.ek(seed), dict(r.two)
    if how == "swap":
        r.two |= {1: true[NEW + 1], NEW + 1: true[1]}
        r.cipher(two=lambda n: r.two | {n: true[n]}), r.hand(), r.go()
        return falls(W) or r.false()
    if how == "own":
        r.cipher(two=lambda n: r.two | ({1: (ek, bytes(32))} if n == 1 else {})), r.hand(), r.go()
        return falls(W)
    r.two[1] = q.two[1] if how == "run" else (ek, W.sign(dict(view=sk, signer=W.sk[W.bad[0]], none=seed)[how], *W.on_key(r.h, 1, ek)))
    r.cipher(others(W, 1))
    coins = r.forge(1)
    r.hand(others(W, 1)), r.ghost(1, None, coins, dk=seed), r.go()
    return falls(W)


def unlisted(W, N):
    """Lists 2 and 3 leave side 1 out, and the task holds it."""
    r = Run(W.start(N, False))
    r.nonces(W.all)
    del r.two[1]
    r.cipher(), r.hand(), r.ghost(1), r.go()
    return falls(W)


def kept(W, N):
    """One run fails and shows all coins, and the next run ends well."""
    q = Run(W.start(N, False)).open()
    q.reveal(W.all, q.failed(W.all))
    Run(W).open().go()
    return falls(W)


def judged(W, N, how):
    """An honest coordinator beside one cheater c. Gives the coordinator with its findings."""
    W.start(N, how == "number")
    p, c, L, slow = W.sides(), W.bad[0], Lead(W, "lead"), ()
    seed, x = W.rng.bytes(32), p[W.bad[0]]
    first = x.keys

    def keys(two):
        ek = W.ek(W.dk(seed, x.r["h"], c))
        own = ek, W.sign(x.sk, *W.on_key(x.r["h"], c, ek))
        x.lie = dict(copy=dict(to={1: W.ek(seed)}, shown=dict(copies=two | {1: (W.ek(seed), bytes(32))})), number=dict(to={NEW + 1: two[1][0]}, shown=dict(copies=two | {NEW + 1: two[1]})),
                     second=dict(bits=[1], shown=dict(own=own, seed=seed)), record=dict(bits=[1], shown=dict(cts={1: (bytes(32),) * 3})), fails=dict(coins={1: FAIL + bytes(30)}), slow=dict(hash=[1]),
                     hash=dict(hash=[1]), complaint=dict(bits=[1]), failed={"hash": [1], "bad failed": 1}, silent={}, none={}, self=dict(bits=[c]), mute=dict(bits=[NEW + 1]))[how]
        return None if how == "silent" else first(two=two)
    if how == "key":
        x.lie = {"bad key": 1}
    else:
        x.keys = keys
    L.r = L.run(W, p, [1] if how == "slow" else (), [NEW + 1] if how == "mute" else ())
    return L


def weak(W, N):
    """Anyone can sign under the identity key of one new line."""
    W.start(N, False)
    sk, vk = W.pair("sig")
    W.view[NEW + 1], W.sk[NEW + 1], W.weak = vk, sk, {vk}
    Run(W, W.sides() | {NEW + 1: Side(W, NEW + 1, True)}).open().go()
    return falls(W)


def relisted(W, N):
    """List 1 of a failed run comes again, with its signatures on failed."""
    q = Run(W.start(N, False)).open()
    sigs, r = q.failed(W.all), Run(W)
    r.inv, r.one, r.h = q.inv, q.one, q.h
    r.ask("invite", W.all, lambda n: dict(inv=r.inv))
    r.two = {n: m["key"] for n, m in r.ask("listed", r.one, lambda n: dict(one=r.one)).items()}
    if 1 not in r.two:
        return False
    r.cipher(), r.hand()
    got = r.reveal([1], sigs).get(1, {})
    r.ghost(1, got.get("seed"), got.get("coins")), r.go()
    return falls(W)


def stall(W, N):
    """A validator that is corrupt on both sides has found one failing pair of key and coins, and uses it in three runs."""
    W.start(N, False)
    dk, coins, c, out = W.rng.bytes(32), b"\1" + W.rng.bytes(31), W.bad[0], []
    W.pairfail = W.ek(dk), coins
    for _ in range(3):
        p, L = W.sides(), Lead(W, "lead")
        p[c].lie, p[NEW + c].lie = dict(coins={NEW + c: coins}), dict(dk=dk)
        out.append(not L.run(W, p).true() and not L.named)
    return all(out)


def ended(W, N, how): L = judged(W, N, how); return not L.named and not L.r.true()
def framed(W, N, how): return bool(judged(W, N, how).named & set(W.good))
def free(W, N, how): L = judged(W, N, how); return not L.named and set(W.good) <= L.late
def moved(N, launch): return lambda W: (lambda L: L.run(W.start(N, launch), W.sides()).true() and not falls(W) and not L.named | L.late)(Lead(W, "lead"))
def found(N, how, named, pairs, true=False): return lambda W: (lambda L: (L.named, L.pairs) == ({W.bad[0]} if named else set(), {(W.bad[0], 1)} if pairs else set()) and L.r.true() == true and not falls(W))(judged(W, N, how))


def again(W, N):
    """After a run that showed all seeds, the nonce of honest side 1 repeats, and the shown seeds play all others toward it."""
    W.start(N, False)
    q = Run(W).open()
    shown, p = q.reveal(W.all, q.failed(W.all)), W.sides()
    first, fresh = [] if W.builds("draws serve once") else [q.one[1]], p[1].fresh
    p[1].fresh = lambda size=32: first.pop() if first else fresh(size)
    r = Run(W, p)
    r.inv, r.one, r.h = q.inv, q.one, q.h
    r.ask("invite", [1], lambda n: dict(inv=r.inv))
    got = r.ask("listed", [1], lambda n: dict(one=r.one))
    if 1 not in got:
        return False
    r.two = q.two | {1: got[1]["key"]}
    r.cipher([1])
    coins = {n: r.forge(n) for n in others(W, 1)}
    r.hand([1], three=W.all)
    for n in others(W, 1):
        g = r.ghost(n, shown[n]["seed"], coins[n], L=W.all)
        g.share = W.share.get(n, g.share) if n in W.bad else g.share
    r.go()
    return falls(W)


both = lambda f, *a: [lambda W, N=N: f(W, N, *a) for N in (4, 7)]
KEYS = (("memory only", "a restart drops the run: the key", both(stand_in, "restart")), ("identity keys from the view", "identity keys come from the view: the key", both(false_key, "view")),
        ("signature on the key", "the signature on a key: the key", both(false_key, "none")), ("key under its number's identity key", "it is that of this number: the key", both(false_key, "signer")),
        ("key names the run", "it names the run: the key", both(false_key, "run")), ("fresh coins", "fresh coins: the key", both(kept)),
        ("sets in list 3", "the sets lie in list 3, with empty keys where a half is missing: the key", both(unlisted)), ("no task after failed", "no task after failed: the key", both(stand_in, "task")),
        ("erasure at the task, no KEM seed in a disclosure", "the erasure at the task, and no KEM seed in a disclosure: the key", both(disclosed)), ("no failed after the task", "no failed after the task: the key", both(stand_in, "after")),
        ("own hash", "failed reads the hash in memory: the key", both(stand_in, "hash")), ("own number, same bytes on a repeat", "the own number, and the same bytes on a repeat: a planted key is stored", both(plant, "ask")),
        ("gate", "the gate: the key", both(stand_in, "none")), ("gate on list 1", "it reads list 1: the key", both(stand_in, "list")), ("each number once", "each number: the key", both(stand_in, "repeat")),
        ("failed names the run", "failed names the run: the key", both(stand_in, "run")), ("failed names the number", "and the number: a planted key is stored", both(plant, "name")),
        ("no weak identity key", "no signature under a key that all can sign under: the key", both(weak)), ("own nonce", "the own nonce in list 1: the key", both(relisted)),
        ("key reads the run", "the key reads h and the number: three runs end with a pair, and nobody is named", both(stall)),
        ("bits on peers only", "bits on peers only: the run ends, and nobody is named", both(ended, "self")), ("disputes between full answers", "disputes between full answers: the same", both(ended, "mute")),
        ("draws serve once", "a nonce serves once: the key, after a run that showed all seeds", both(again)),
        ("keys tested before the list", "keys are tested before the list: all honest sides are late, and nobody is named", both(free, "key")),
        ("failed tested", "the coordinator tests failed: the same", both(free, "failed")), ("ciphertext from the record", "ciphertexts come from the record: an honest side is named", both(framed, "record")),
        ("copies tested", "copies are tested: the same", both(framed, "copy")), ("key names the number", "a key names its number: the same", both(framed, "number")),
        ("two keys, sender's copy", "two keys name the receiver, and the ciphertext is read on the sender's copy: the same", both(framed, "second")),
        ("missing means silent", "a missing answer is silence: the same", both(framed, "slow")), ("pair on a failed decapsulation", "a failed decapsulation gives a pair: the same", both(framed, "fails")))
KEYS_IDLE = (("own key", "the test of the own key in list 2", both(false_key, "own")), ("key names the number", "the number of a key at a sender", both(false_key, "swap")),
             ("no bare request", "the refusal of the base's request for coins", both(stand_in, "bare")), ("two keys", "the rule on two keys alone", both(framed, "second")),
             ("sender's copy", "the sender's copy alone", both(framed, "second")), ("erasure at the task", "the erasure at the task alone", both(disclosed)),
             ("no KEM seed in a disclosure", "the rule on disclosures alone", both(disclosed)), ("own number", "the own number in failed alone", both(plant, "first") + both(plant, "cross")),
             ("same bytes on a repeat", "the same bytes on a repeat alone", both(plant, "ask")))
KEYS_HONEST = [moved(N, launch) for N in (4, 7, 10) for launch in (False, True)] + [found(N, *x) for N in (4, 7) for x in (
    ("silent", False, False, True), ("key", True, False, True), ("hash", True, False), ("complaint", True, False), ("copy", True, False), ("number", True, False), ("second", True, False), ("record", True, False),
    ("failed", True, False), ("fails", False, True))]


controls(check, KEYS, KEYS_IDLE, KEYS_HONEST, World)
sys.exit(bool(bad))
