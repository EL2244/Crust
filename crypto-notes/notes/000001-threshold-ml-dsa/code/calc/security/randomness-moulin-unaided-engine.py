"""Unaided Moulin: a repeated string or a copied process in preprocessing, key generation and resharing.

Run: python3 randomness-moulin-unaided-engine.py   (about three minutes)

The parties are those of the second program, at full size (_moulin_unaided_plays.py). The session that is attacked runs on the lattice engine, but for the lies in rounds 4 and 6,
which read the program alone and run on the plain engine. Keys for batches and resharings come from a key generation on the plain engine.
Three parties compute. Case A: two are corrupt and one is hit. Case B: nobody is corrupt and all are hit. Case C: one is corrupt, one is hit and one is good. The good party runs once,
and the coordinator hands on its recorded messages. No move needs an approved message. Three rows first spend the batch on one, and do not read these requests.
"The key" means that the adversary signs a message that nobody approved, for the stock verifier. In case C the lie to round 1 aims at the secret of the hit party, also on a build with no pad on the key step.
For the lies to rounds 4 and 6 the rows of case C show only that the sum lacks the move of the good party. randomness-moulin-unaided-stores.py tests the pads under the lie to round 4.
"""
import itertools

import numpy as np

import _moulin_unaided_plays as K
import _moulin_unaided_replay as R
from _moulin_unaided_plays import P, q, WHOLE
from _moulin_unaided_replay import N

UNPADDED = K.Rule("the pad on the key step (engine, 4.2)", ("lattice", "if j != run.idx:", "if False:"))
CASES = {"A": ({2, 3}, None), "B": ((), None), "C": ({3}, 2)}       # the corrupt parties and the good one
S = [1, 2, 3]
ring, E = WHOLE.ring, WHOLE.engine


def group(name, case, keyed=True):
    g = K.Group(WHOLE, name, 3, 3, CASES[case][0])
    if keyed:
        g.keygen()
    return g, CASES[case][1]


# ---- A false sum in the reply to round 1

def false_kb(rno, to, reply):
    """Adds 2^60 to Kb, so the key step of each party moves by 2^60 times its secret."""
    if rno == 1 and "Kb" in reply:
        one = np.zeros(N, dtype=object)
        one[0] = 2**60
        reply = reply | {"Kb": E.rns_pack(E.rns_unpack(reply["Kb"], 2, (N,)) + ring.R.of(2, one))}
    return reply


def key_steps(s):
    return sum(np.asarray(E.unpack_wide(s.message(2, i, "Ko"), N, 77), dtype=object) for i in S)


def secret(true, false):
    """The summed secret, from the sums of the key steps on the true and on the false reply."""
    d = (false - true) * 2**41 % ring.Q2
    sk = E.rnd(np.where(d > ring.Q2 // 2, d - ring.Q2, d), 2**60)
    return sk.astype(np.int64) if E.within(sk, 3 * 48) else None


def key_from(g, kind, s, sk):
    """The secret opens the summed ciphertexts and so the masks, and the key less its masks is public."""
    if sk is None:
        return False, "the difference of the key steps is no small multiple of 2^60"
    less = R.opened(s, *{"key": (17, "open"), "batch": (17, "load"), "reshare": (11, "load")}[kind], 1280)
    return K.judge_key(g.pk, K.centred(less + R.masks(kind, s.got[1][0], sk), P))


def start(g, kind, new):
    return {"key": lambda: g.open_keygen(True), "batch": lambda: g.open_batch(S, lattice=True), "reshare": lambda: g.open_reshare(S, new, None, True)}[kind]()


def again(g, kind, new, first, running, repeating):
    """New processes on the task of the session first, up to round 2 and on the false reply. The applications consent to a retry of a key generation or a move, and all other parties are replayed."""
    word = ("keygen", g.com) if kind == "key" else ("reshare", g.com, new.com, g.name)
    make = {"key": lambda p: p.build.keygen.keygen(p, g.com, g.task), "batch": lambda p: p.build.batch.batch(p, g.task),
            "reshare": lambda p: p.build.reshare.reshare(p, "old" if p.i else "coordinator", g.task, *word[1:], g.public.rho, g.public.t)}[kind]
    for i in running:
        g[i].told += [word] * (kind != "batch")
        if i in repeating:
            g[i].rand.repeat()
    s = K.Session({i: (g[i], lambda p=g[i]: make(p)) for i in [0, *running]}, True)
    for i in first.places.keys() - s.places.keys():
        R.replay(s, i, R.recorded(first, i, (0, 1)))
    return s.run(until=2, lie=false_kb)


def later_repeat(kind, case, repeats=True):
    """A session passes, and a batch is spent. Then the strings of the hit parties return on the same task."""
    (g, _), new = group(kind, case), K.Group(WHOLE, "new", 2, 3, order=1)
    first = start(g, kind, new).run()
    for a in sorted(g.coord.batches[first.out[0]].att) if kind == "batch" else ():
        g.sign(S, first.out[0], [a], K.framed(b"an earlier message"))
    second = again(g, kind, new, first, S, [i for i in S if repeats or g[i].corrupt])
    return key_from(g, kind, first, secret(key_steps(first), key_steps(second)))


def first_copy(kind, case):
    """The hit processes are copied before the reply to round 1. In a resharing the new parties are honest and run once."""
    g = group(kind, case, kind != "key")[0]
    while True:
        new = K.Group(WHOLE, "new", 2, 3, order=1)
        s = start(g, kind, new).run(until=1)
        with K.Copy(new.places, lambda _: s.step(false_kb) and key_steps(s)) as copy:
            if s.run().passed():
                g.name = g.name or s.out[0]
                return key_from(g, kind, s, secret(key_steps(s), copy.resume()))


def keygen_repeat(case):
    """The coordinator lies in a first key generation and ends it. The strings of the hit parties return in the retry, which passes."""
    g = group("retry", case, False)[0]
    while True:
        first = g.open_keygen(True).run(until=2, lie=false_kb)
        for i in S:
            g[i].rand.repeat()
        second = g.open_keygen(True).run()
        if second.passed():
            g.name = second.out[0]
            return key_from(g, "key", second, secret(key_steps(second), key_steps(first)))


def own_step(s):
    """Both readings of the key step of party 1: as it stands, and less its pad with corrupt party 3."""
    run, x = s.memory(3)["run"], ring.R.of(2, np.asarray(E.unpack_wide(s.message(2, 1, "Ko"), N, 77), dtype=object) * 2**41 % ring.Q2)
    stream = WHOLE.encoding.PRF(run.keys[1], "prep", 1, 3, 2, run.dg)
    return x, x - ring.R(2, np.stack([stream.uniform(N, p).astype(np.uint64) for p in x.primes]))


def beside_good(b, kind, copied):
    """Case C. Party 1 answers the true and the false reply, from a copy or on a repeated string. The judge counts the coefficients of its secret that the difference shows."""
    g, new = K.Group(b, "beside " + kind, 3, 3, {3}), K.Group(b, "new", 2, 3, order=1)
    if kind != "key":
        g.keygen()
    s = start(g, kind, new).run(until=1)
    if copied:
        with K.Copy([g[2]] + new.places, lambda _: s.step(false_kb) and [x.res for x in own_step(s)]) as copy:
            false = [ring.R(2, x) for x in copy.resume()]
    else:
        second = again(g, kind, new, s, [1, 3], [1, 3])
        assert second.message(1, 1, "Ka") == s.message(1, 1, "Ka")
        false = own_step(second)
    true, sk = own_step(s.run(until=2)), K.judge_memory(s, 1)["mpc"].p.sk
    right = max(int((E.rnd((x - y).centred(), 2**60) == sk).sum()) for x, y in zip(false, true))
    return right == N, "%d of %d coefficients" % (right, N)


# ---- False openings in the program

def fourth(case):
    """A copy before the reply to round 4. The difference between first and later keys of the product row moves by 1, so round 5 moves by the masks of this row.
    These open the masks on the key, but for three values, which are guessed and tested on the public vector t."""
    g, good = group("fourth", case)
    B, s = R.layout("batch", 4, False, 0), g.open_batch(S).run(until=4)
    later = sorted((p, row.name) for row in B.row_list for p in row.places[1:])
    shift = np.zeros(len(R.summed(s, 4, "open")), dtype=np.int64)
    shift[[3 * k for k, (_, name) in enumerate(later) if name == ("prod",)]] = 1

    def branch(messages):
        s.step(lambda rno, to, reply: {"open": K.shifted(reply["open"], shift)})
        R.replay(s, good, messages)
        return R.summed(s, 5, "open")[:1280]
    with K.Copy([g[i] for i in S if i == good], branch) as copy:
        s.run()
        moved = copy.resume(R.recorded(s, good, (5,)))
    at = 3 * len(later) + 2946
    s1 = K.centred(R.opened(s, 17, "load", 1280) + R.opened(s, 4, "open", at + 1280)[at:] + moved - R.opened(s, 5, "open", 1280), P)
    A = WHOLE.signing.matrix(g.public.rho)
    for head in itertools.product(range(-4, 5), repeat=3) if np.abs(s1[3:]).max() <= 4 else ():
        s1[:3] = head
        if np.abs(K.centred(g.public.t - WHOLE.fips204.matvec(A.hat, s1.reshape(5, 256)), q)).max() <= 4:
            return K.judge_key(g.pk, s1), "1 resumption"
    return False, "1 resumption"


def sixth(case):
    """A copy before the reply to round 6. The ties of polynomial b of one nonce move by 16^b, so round 7 moves by this sum of the masks on s1. With the loading it is the sum of 16^b s1_b."""
    g, good = group("sixth", case)
    s = g.open_batch(S).run(until=6)
    shift = np.zeros(len(R.summed(s, 6, "open")), dtype=np.int64)
    shift[:1280] = np.repeat(16 ** np.arange(5), 256)

    def branch(messages):
        s.step(lambda rno, to, reply: {"open": K.shifted(reply["open"], shift)})
        R.replay(s, good, messages)
        return R.summed(s, 7, "open")[:256]
    with K.Copy([g[i] for i in S if i == good], branch) as copy:
        s.run()
        moved = copy.resume(R.recorded(s, good, (7,)))
    slots = K.mul((moved - R.opened(s, 7, "open", 256))[::-1] % P, pow(5, -1, P))          # the scale of s1 in the test is 5
    x, s1 = K.centred(WHOLE.field.INTT_P(slots) + K.mul(R.opened(s, 17, "load", 1280), shift[:1280]).reshape(5, 256).sum(axis=0), P), []
    for _ in range(5):
        s1.append(K.centred(x, 16))
        x = (x - s1[-1]) // 16
    return K.judge_key(g.pk, np.concatenate(s1)), "1 resumption"


def main():
    KEY, SK, bare = ("the key", "no key"), ("the secret of the hit party shows", "it stays hidden"), K.build(UNPADDED)
    names = {"batch": "batch", "key": "key generation", "reshare": "resharing"}
    rows = [("event", "batch, case A, the string repeats after the batch was spent", lambda: later_repeat("batch", "A"), KEY),
            ("event", "batch, case B, all strings repeat", lambda: later_repeat("batch", "B"), KEY),
            ("control", "batch, two corrupt parties and no repeat", lambda: later_repeat("batch", "A", False), KEY),
            ("event", "batch, case A, a copy before the reply to round 1", lambda: first_copy("batch", "A"), KEY)]
    rows += [("event", "%s, case %s, a copy before the reply to round 1" % (names[kind], case), lambda kind=kind, case=case: first_copy(kind, case), KEY) for kind in ("key", "reshare") for case in "AB"]
    rows += [("event", "key generation, case %s, strings repeat in a retry" % case, lambda case=case: keygen_repeat(case), KEY) for case in "AB"]
    rows += [("event", "resharing, case %s, strings repeat in a retry" % case, lambda case=case: later_repeat("reshare", case), KEY) for case in "AB"]
    rows += [("control", "resharing, two corrupt parties and no repeat", lambda: later_repeat("reshare", "A", False), KEY)]
    for kind in names:
        rows += [("control", "%s, case C, a %s" % (names[kind], "copy" if copied else "repeat"), lambda kind=kind, copied=copied: beside_good(WHOLE, kind, copied), SK) for copied in (True, False)]
        rows += [("event", "the same with no pad on the key step", lambda kind=kind: beside_good(bare, kind, False), SK)]
    for name, play in (("4", fourth), ("6", sixth)):
        rows += [("control" if case == "C" else "event", "batch, case %s, a copy before the reply to round %s" % (case, name), lambda play=play, case=case: play(case), KEY) for case in "ABC"]
    K.table(rows)


main()
