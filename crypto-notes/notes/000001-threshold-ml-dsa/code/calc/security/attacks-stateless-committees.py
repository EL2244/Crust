"""Two committees alive after a resharing, and seeds that are kept across a refresh
(proofs/stateless-keygen.md, section 7; proofs/adaptive-robust.md, section 3, the first attack).

Run: python3 attacks-stateless-committees.py   (one to two minutes)
Keys and moves run on the parties of _stateless_reshare.py, which says what is real and what is ideal. The signing engine is ideal: parties hand their stored
keys to a box that gives the signature of the message, among four by _stateless_clear.py and among seven by the form on fixed groups in variants/_seven_values.py.
"""
import hashlib

import _stateless_clear as four
from _stateless_reshare import *

seven = importlib.import_module("_seven_values")


def groups(K, seeds, fin, s1):
    """The rules of the form on fixed groups, on these seeds and this key."""
    w = seven.World(0, z=seven.FULL, N=7)
    w.seed = {tuple(k - 1 for k in K.all if k not in A): v for A, v in seeds.items()}
    w.rho, w.A, w.t, w.kd, w.pk = fin["rho"], seven.matrix(seven.FULL, fin["rho"]), fin["t"], fin["kd"], public_key(fin["rho"], fin["t"])
    w.s1 = ML.centre(s1)
    w.s2, (w.t1, w.t0) = ML.centre(w.t - w.A @ (w.s1 % Q)), ML.power2round(w.t)
    return w


def in_order(K, seeds): return [seeds[tuple(k for k in K.all if k != j)] for j in K.all]      # piece j comes from the seed that all but j hold


def engine(K, message, approves=lambda k: True):
    """A party takes part if it stores a final state and, if honest, its caller approves the message. The box needs 2f + 1 parties."""
    who = [k for k in K.all if "final" in K.P[k].disk and (k in K.C or approves(k))]
    if len(who) <= 2 * K.f:
        return None
    fin, seeds = K.P[who[0]].disk["final"], {A: v for k in who for A, v in K.P[k].stored()[1].items()}
    s1 = K.net.read([(K.x(k), K.P[k].disk["final"]["share"]) for k in who[:K.f + 1]], 0)
    if K.N == 7:
        ct, z, h = seven.story(groups(K, seeds, fin, s1), message)[1]
        return ML.sig_encode(ct, z, h.reshape(6, 256))
    return four.signature(in_order(K, seeds), fin["kd"], ML.expand_a(fin["rho"]), fin["t"].reshape(6, 256), s1.reshape(5, 256), ML.message_hash(public_key(fin["rho"], fin["t"]), message))


def alive(net, how, rounds=64):
    """A move from four parties to four ends, with all final signatures at the callers of the new committee. The value of a round is the hash of a signature on its number, and the adversary wants its first bit set.
    Gives the rounds with two valid signatures, and those in which the bit is set."""
    A, B = pair(net, 4, 1, 4, 1)
    B.send()
    _, d, fin = B.move(B.list, B.sigs)
    kd, pk, two, won = moved(kd0_of(B, B.list), d, B.p), public_key(B.p["rho"], B.p["t"]), 0, 0
    assert sum(net.signed(B.p, ("new", k), v, "final", kd) for k, v in fin.items()) == 4
    if how == "shown":
        assert B.retire(kd, [(("new", k), kd, v) for k, v in fin.items()]) == A.good
    for r in range(1, rounds + 1):
        message = r.to_bytes(8, "little")
        got = {engine(A, message, lambda k: how != "ended" or r <= 32), engine(B, message)} - {None}
        assert got and all(stock(pk, message, sig) for sig in got)
        two, won = two + (len(got) == 2), won + any(hashlib.sha3_256(sig).digest()[0] & 1 for sig in got)
    return two, won


print("Two committees of four, 64 rounds")
bits = []
for kind, text, how, want in (("event", "the coordinator withholds the final signatures from the old parties", "withheld", 64), ("control", "it shows them, and the old parties erase", "shown", 0),
                              ("control", "it withholds them, and the callers end the approvals of the old committee after round 32", "ended", 32)):
    two, won = run(alive, how)[0]
    bits.append(won)
    print(f"{kind:7} | {text} | all rules | rounds with two valid signatures: {two} | rounds with the wanted bit: {won}", flush=True)
    if two != want or not bits[0] >= won or how == "shown" and won + 8 > bits[0]:
        sys.exit("unexpected result")


def from_signature(K, seeds, fin, message, sig):
    """The seeds give the nonce of the attempt whose challenge the signature holds."""
    mu = ML.message_hash(public_key(fin["rho"], fin["t"]), message)
    if K.N == 4:
        s1 = four.key_from_signature(in_order(K, seeds), fin["kd"], ML.expand_a(fin["rho"]), mu, sig)
        return None if s1 is None else s1.reshape(-1)
    w, (said, z, _) = groups(K, seeds, fin, np.zeros(1280, np.int64)), ML.sig_decode(sig)
    h = seven.Holder(w, None)
    for nu in range(6):
        v = [h.value(Us, j, mu, nu) for j, (_, Us) in enumerate(w.groups(w.shift(mu, nu)))]
        g = (sum(x[0] for x in v) + w.n // 2 >> 17) % 8
        for a in range(24):
            t = [h.value(Us, j, mu, (nu, a), g) for j, (_, Us) in enumerate(w.groups(w.shift(mu, nu)))]
            if ML.challenge(mu, (sum(x[0] for x in t) + w.n // 2 >> 15) % 16)[0] == said:
                y = 8 * (z.reshape(-1) + four.G + sum(x[4] for x in t)) - g + sum(x[3] - x[1] for x in v)
                return ML.divide(y.reshape(5, 256), 8 * ML.sample_in_ball(said)).reshape(-1)


def epochs(net, N, f, route, more=0):
    """Nobody is corrupt at first. The adversary reads f places in the first epoch. Then the key moves onto new seeds by R1 to R3 with erasure, and it reads f + more new places.
    Without this rule the seeds are kept, an ideal refresh adds a fresh sharing of zero to the shares, and it reads one more place. It takes zeros for a seed that it lacks."""
    A, fresh = born(net, N, f, ()), net.has("new seeds")
    take = lambda K, k: {(K, k): net.show(copy.deepcopy(K.P[k].disk["final"]["share"])) if route == "shares" else steal(K.P[k])}
    read = {key: v for k in A.all[:f] for key, v in take(A, k).items()}
    if fresh:
        B = Com(net, N, f, (), old=A).greet()
        B.approve(), B.send()
        B.list = B.lst(B.all[:f + 1])
        _, d, fin = B.move(B.list, B.commits(B.list, B.all))
        assert B.retire(kd := moved(kd0_of(B, B.list), d, B.p), [(("new", k), kd, v) for k, v in fin.items()]) == A.all
    else:
        B, zero = A, [net.values(net.rng.bytes(32), net.width, "zero") for _ in range(f)]
        for k, p in A.P.items():
            p.disk["final"]["share"] = (p.disk["final"]["share"] + sum(v * pow(A.x(k), e, net.p) % net.p for e, v in enumerate(zero, 1))) % net.p
    read |= {key: v for k in (B.all[f:2 * f + more] if fresh else B.all[f:f + 1]) for key, v in take(B, k).items()}
    fin = {k: v for k, v in B.stored()[N].items() if k in ("kd", "rho", "t")}

    def compute():
        if route == "shares":
            return net.read([(K.x(k), v) for (K, k), v in read.items()][:f + 1], 0)
        seeds = lambda X: {S: bytes(32) for S in sets(X.p)} | {S: v for (K, k), disk in read.items() if K is X for S, v in puppet(K, k, disk).stored()[1].items()}
        if route == "signature":
            return from_signature(B, seeds(B), fin, b"a message", engine(B, b"a message"))
        tries = [ending(net, A.p, seeds(A), kd0_of(A, A.list), A.run["x"], 0, A.run["o"])[2]]      # from the replies of part B, and after a move from the value that R2 opened
        tries += [(net.rand(B.p, seeds(B), 0, net.width, "share", kd0_of(B, B.list)) + d) % Q] if fresh else []
        return min(tries, key=lambda v: np.abs(ML.centre(v)).max())
    return the_key(net, fin, compute)


sizes = lambda *a: [(4, 1, *a), (7, 2, *a)]
print("Reads in two epochs, at N = 4 and 7")
table([("event", "f reads and one more, with one public signature", ["new seeds"], epochs, sizes("signature")),
       ("control", "f reads in each epoch, with one public signature", [], epochs, sizes("signature"))], ranks=False)
table([("event", "f reads and one more, with the public replies of part B", ["new seeds"], epochs, sizes("replies")),
       ("control", "the same, where only the shares are read", ["new seeds"], epochs, sizes("shares")),
       ("control", "f reads in each epoch, with all opened values", [], epochs, sizes("replies")),
       ("event", "f reads, and f + 1 in the second epoch", [], epochs, sizes("replies", 1))])
