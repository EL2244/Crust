"""Unaided Moulin beside committees that the adversary holds: the gate of a move, and order numbers (proofs/second-committees.md, section 4).

Run: python3 attacks-moulin-unaided-gate.py   (about a minute)

The parties are those of the second program, at full size (_moulin_unaided_plays.py). Real: all messages, ML-KEM, pads, tags, checks and the verifier.
The lines marked so run on the lattice engine. The others run on the plain engine, which has no final check, and no event among them lies about a value that the engine opens.
The coordinator is the adversary's, and no holder of the key is corrupt. "The key" means that the adversary signs a message that nobody approved, for the stock verifier.
1. The gate. Each of two holders of 2 of 3 consents to one move, toward a target of its own that the adversary holds wholly, so no move is agreed.
2. Order numbers. The program keeps none, so an application is a short model of step 5 for old shares and of the limits in section 9 of specs/moulin-unaided.md.
"""
import dataclasses
import itertools

import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, q, WHOLE

TEST = 'self.need(tag == self._tag(f.name, j, self.idx, vals[f.senders.index(j)]), "C4", f.name)'
TARGET = K.Rule("the name of a session hashes the new committee (3.1)",
                ("channel", 'Hash("sid", *task, *nonces)', 'Hash("sid", *task[:6], *task[7:], *nonces)'))
TAGS = K.Rule("in a resharing an old party tests the tags of old parties (C4)",
              ("channel", TEST, TEST.replace("(tag ==", "(self.split and not self.new and j <= 128 or tag ==")))
LOAD = K.Rule("the loading of a resharing is padded (9, step 3)",
              ("channel", "if self.computes:\n            for j in self.S:", 'if self.computes and not (self.split and purpose == "load"):\n            for j in self.S:'))
PADS = K.Rule("all sums of a resharing are padded (3.2)",
              ("channel", "if self.computes:\n            for j in self.S:", "if self.computes and not self.split:\n            for j in self.S:"),
              ("lattice", "if j != run.idx:", "if j != run.idx and not run.split:"))
CHEAT = K.Rule("corrupt processes test nothing, share a fixed key among themselves, and may read another task toward a peer",
               ("channel", 'RAW = "bytes"', 'RAW = "bytes"\nOURS, TASKS = set(), {}'),
               ("channel", "if not ok:\n            raise Abort(check, why)", "pass"),
               ("channel", "ctx = [context] + (", "if {i, j} <= OURS:\n                self.keys[j] = bytes(32)\n                continue\n            ctx = [TASKS.get(j, context)] + ("))
NK, DEALT = 5895, 5901
TEXT = b"pay one coin"


def why(s):
    return "refused by " + ", ".join("%s at party %d" % (c, i) for i, c in sorted(s.aborts.items()) if i and not s.places[i].corrupt)


def made(b, name, T, N, corrupt=(), lattice=False):
    g = K.Group(b, name, T, N, corrupt)
    g.keygen(lattice)
    return g


# ---- 1. The gate

def two_targets(rules):
    """Holder 1 is told target A and holder 2 target B, which list the same keys of the adversary under other labels. The coordinator joins both runs in one session."""
    b, cheat = K.build(*rules), K.build(CHEAT, *rules)
    g = made(b, "two targets", 2, 3)
    A = K.Group(b, "A", 2, 2, {1, 2}, order=1, cheat=cheat)
    B = K.Group(b, "B", 2, 2, order=2, places=A.places)
    k = g.public
    other = b.party.task(3, 0, g.com, [1, 2], g.name, B.com, b.party.key_hash(k.rho, k.t, k.img))
    cheat.channel.TASKS[2] = b.encoding.Hash("task", *other)
    s = g.open_reshare([1, 2], A, approve={1})
    g[2].told.append(("reshare", g.com, B.com, g.name))
    s.start(2, g[2], lambda: b.reshare.reshare(g[2], "old", other, g.com, B.com, g.name, k.rho, k.t))
    if not s.run(lie=K.onward).passed():
        return False, why(s)
    return K.judge_key(g.pk, sum(w * p.shares[s.out[0]].sq % q for p, w in zip(A.places, K.lagrange([1, 2], q))) % q)


def fitted(s):
    """The coordinator fits the opened value of C9 to the points of its own new parties, and stops once a holder has refused."""
    def lie(rno, to, reply):
        if any(s.aborts):
            return None
        if "c9/open" in reply:
            points = [K.unpack(x, 6, P) for x in reply["c9/points"]]
            reply["c9/open"] = K.pack(sum(K.mul(x, w) for x, w in zip(points, K.lagrange([1, 2], P))) % P, P)
        return reply
    return lie


def beside_a_ghost(b, cheat, g, h, lattice, zero):
    """Holder h runs beside a process of the adversary at the index of holder 3, which has the public values and no key or share.
    With zero the coordinator puts zeros for the sum Ko, which pass its test of range. Gives a guess of the share of h."""
    target, S, real = K.Group(b, "target of %d" % h, 2, 2, {1, 2}, order=h, cheat=cheat), [h, 3], g.places[2]
    ghost = K.place(cheat, 3, "ghost", True)
    ghost.ek = real.ek
    ghost.shares[g.name] = dataclasses.replace(g.public, i=3, sh=np.zeros(NK, dtype=np.int64), sq=np.zeros(1280, dtype=np.int64), keys={1: bytes(32), 2: bytes(32)})
    cheat.channel.OURS |= {3, 129, 130}
    g.places[2] = ghost
    s = g.open_reshare(S, target, approve={h}, lattice=lattice)
    if zero:
        s._sums[2] = {"Ko": bytes(16384 * 78 // 8)}
    s.run(until=11, lie=fitted(s))
    g.places[2] = real
    if h in s.aborts:
        return None, why(s)
    assert not set(s.aborts) - {0}, s.aborts
    cut = (44 * DEALT + 7) // 8
    point = lambda j: K.unpack(s.message(2, h, "dealt")[j][:cut], DEALT, P) - s.memory(j)["run"]._pad(h, j, DEALT, 1301)[0]
    masks = sum(K.mul(point(128 + j)[:NK] % P, w) for j, w in zip((1, 2), K.lagrange([1, 2], P)))
    return K.mul((K.unpack(s.message(11, h, "load"), NK + 1301, P)[:NK] + masks) % P, pow(int(K.lagrange(S, P)[0]), -1, P)), ""


def ghosts(rules, lattice=False, zero=False):
    b, cheat = K.build(*rules), K.build(CHEAT, *[r for r in rules if r is not TAGS])
    g, got = made(b, "ghosts", 2, 3, lattice=lattice), []
    for h in (1, 2):
        share, remark = beside_a_ghost(b, cheat, g, h, lattice, zero)
        if share is None:
            return False, remark
        got.append(share)
    right = sum(judge_share(g, h, x) for h, x in zip((1, 2), got))
    key = sum(K.mul(x, w) for x, w in zip(got, K.lagrange([1, 2], P))) % P
    return K.judge_key(g.pk, K.centred(key[:1280], P)), "both holders load, and %d of 2 shares show" % right


def judge_share(g, i, got):
    return bool((got == g[i].shares[g.name].sh).all())


# ---- 2. Order numbers

STEP, TOP = 2**32, 2**64 - 1


@dataclasses.dataclass
class Application:
    """The highest number that it accepted for the key, with the committee."""
    number: int
    com: object

    def consents(self, com):
        return self.number < com.number() <= self.number + STEP or com == self.com

    def joins(self, com, words):
        """words holds the highest numbers that T parties of the old committee say they have accepted, with their committees."""
        if com.number() > self.number and all(n < com.number() <= n + STEP or c == com for n, c in words):
            self.number, self.com = com.number(), com
        return self.com == com


def key_file(g, S):
    Mp, (sid, live) = WHOLE.party.key_file(g.com, g.name, g.public.rho, g.public.t), g.batch(S, 8)
    return any(K.judge_file(g.pk, Mp, sig) for sig in g.sign(S, sid, live, Mp).values())


def raised(T, N, machines, ask=False):
    """An impostor deals to a new place on each of these machines, on a list of its own at the top number, whose other line is foreign. With ask, an application first wants a valid key file on the impostor's sharing."""
    g, x = made(WHOLE, "true", T, N), made(WHOLE, "impostor", 2, 2, {1, 2})
    for p in [x.coord] + x.places:
        p.shares[x.name] = dataclasses.replace(p.shares[x.name], rho=g.public.rho, t=g.public.t, img=g.public.img)
    apps, marked = {i: Application(0, g.com) for i in range(1, N + 1)}, 0
    for i in machines if not ask or key_file(x, [1, 2]) else ():
        target = K.Group(WHOLE, "false target %d" % i, 2, 2, {2}, order=TOP)
        if apps[i].joins(target.com, [(TOP, target.com)] * 2):
            x.reshare([1, 2], target)
            marked += target[1].shares[target.name].mark
    moved, remark = judge_moves(g, apps)
    return not moved, "%d marked false shares; %s" % (marked, remark)


def judge_moves(g, apps):
    """Whether the holders can move the key to a new committee of honest machines that signs. The numbers stay, or all take the least answer of T holders, and the order is the next above one of them."""
    T, holders, last = g.com.T, sorted(apps), None
    told = {min(apps[i].number for i in S) for S in itertools.combinations(holders, T)}
    for least in sorted({0} | told):
        now = {i: Application(max(a.number, least), a.com) for i, a in apps.items()}
        for order in sorted({min(a.number + 1, TOP) for a in now.values()}):
            new = K.Group(WHOLE, "new %d %d" % (least, order), 2, 3, order=order)
            willing = [i for i in holders if now[i].consents(new.com)]
            S = sorted((willing + [i for i in holders if i not in willing])[:T])
            last = g.open_reshare(S, new, approve=set(willing)).run()
            if last.passed():
                new.name = last.out[0]
                sid, live = new.batch([1, 2], 8)
                if any(K.judge_valid(g.pk, TEXT, sig) for sig in new.sign([1, 2], sid, live, K.framed(TEXT)).values()):
                    return True, "holders %s move it at order %d" % (S, order)
            for i in holders:
                g[i].told.clear()
    return False, "each try is refused, the last by " + why(last)[11:]


def main():
    KEY, STUCK = ("the key", "no key"), ("the key cannot move", "the key moves")
    K.table([("event", "1. no target in the name of a session, two runs are joined", lambda: two_targets([TARGET]), KEY),
             ("control", "1. all rules", lambda: two_targets([]), KEY),
             ("event", "1. lattice engine, no tags among dealers and no pad on any sum, a false second dealer", lambda: ghosts([TAGS, PADS], True), KEY),
             ("control", "1. lattice engine, no tags among dealers and no pad on the loading", lambda: ghosts([TAGS, LOAD], True, True), KEY),
             ("control", "1. no tags among dealers, and no final check", lambda: ghosts([TAGS]), KEY),
             ("control", "1. no pad on any sum", lambda: ghosts([PADS]), KEY),
             ("control", "1. all rules", lambda: ghosts([]), KEY),
             ("event", "2. no key file is asked, 2 of 3, two machines take the top number", lambda: raised(2, 3, (1, 2)), STUCK),
             ("control", "2. one machine", lambda: raised(2, 3, (1,)), STUCK),
             ("control", "2. two machines, their applications ask for a key file", lambda: raised(2, 3, (1, 2), True), STUCK),
             ("event", "2. 3 of 4, two machines take the top number", lambda: raised(3, 4, (1, 2)), STUCK),
             ("control", "2. one machine", lambda: raised(3, 4, (1,)), STUCK)])


main()
