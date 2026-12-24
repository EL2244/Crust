#!/usr/bin/env python3
"""The key generation of Glaze in eight signed steps (proofs/glaze.md, Key generation): what a coalition or a coordinator can still do, and moves that need a dropped rule, a copy or a read.

Run: python3 attacks-glaze-eight-steps.py   (about a minute; needs numpy, numba and cryptography)
The parties and helpers are those of variants/glaze_joined_inputs.py, at 3 of 5 with values of ML-DSA-87's full size, on classes that only this toy admits. The KEM, the identity
signatures, the pools and the proofs are ideal, draws are rounded normals, and responses are taken modulo 2^20 - 3 (variants/_glaze_made.py). A stock verifier judges each signature.
The least holder of a piece deals its seed. The adversary reads messages and the state of cheaters. Lines that say "judge" read honest parties, and so do the moves that are granted a read. Each move stands beside a control.
"""
import importlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("glaze_joined_inputs")).items() if not k.startswith("_")})      # LOW is (1, 2), and HIGH is (4, 5)


class Party8(Eight):
    """The same party, with three more switches: the test at a load that pair keys differ, the pair in a pair key beside the places of its seeds, and bytes that repeat."""
    stuck = None

    def fresh(s, size=32): return s.stuck or super().fresh(size)

    def must(s, *tests):
        if sys._getframe(1).f_code.co_name == "load":      # the one test of load that has no name
            return s.need(keys_differ=all(tests))
        super().must(*tests)

    def go(s, **a):
        out, g = super().go(**a), s.gen
        if g and g["r"] == 5 and not s.forms("pair beside places"):
            both = lambda j: [U for U in g["p"].mine(g["i"]) if j in U]
            g["key"]["pair"] = {j: s.net.join(tuple(g["all"][U] for U in both(j)), "pair", g["key"]["salt"], both(j)) for j in g["out"]}
        return out


def ring(net, C, cls="3/5"): return Made(net, Party8, describe(cls, "eight"), C)
def signs(K, S, msg=b"m"): return bool(play(lambda net: K.signs(S, msg))(K.net))
def word(x): return "signs" if x else "does not sign"


def one_key(net):
    """Parties 1 and 2 deal all pieces but the hidden one, from one seed. The middle signer of the three honest ones adds one mask and takes one off."""
    K, S, a = ring(net, LOW), (3, 4, 5), net.alg
    for c in LOW:
        K.p[c].lie = dict(seeds={U: ZERO for U in K.plan.mine(c) if U[0] == c})
    K.eight(8)
    keys = "distinct keys on the 3 honest pairs: %d" % len({K.p[i].gen["key"]["pair"][j] for i in S for j in S if i != j})      # judge
    if None in [p.go(entries=list(K.out.values())) for p in K.p.values()]:
        return keys + "; honest parties refuse the certified key"
    (c, z, *_), = run(K, S, 1)
    known = sum(6 // len(set(U) & set(S)) * pieces(K, {U: x}) for U, x in seeds(K).items() if 4 in U)
    left = z[4] - a.ml.times(c[3], known[:N1] % PP * pow(6, -1, PP) % PP)
    guess = np.argmin([abs(mid(left - r * pow(3, -1, PP), PP)) for r in range(3)], 0)
    right = (guess == a.ml.times(c[3], hidden(K)[0][:N1]) % 3).sum()      # judge
    return keys + "; a guess at c times the hidden piece modulo 3 from one response is right in %d of %d values" % (right, N1)


def taped(K, last=9):
    """A run, with a recording of its steps 1 and 2."""
    first = K.ask(K.p, "begin", lambda j: dict(desc=K.desc))
    second = K.rounds(first, 2, 2)
    K.out = K.rounds(second, 3, last)
    return first, second


def opened(K, tape, read, U):
    """What the lasting ML-KEM keys of these parties open in the recording, on the way from the dealer to each other holder."""
    (first, second), net, did, i = tape, K.net, H("eight", K.desc), U[0]
    shared = lambda i, j: net.decaps(K.p[j].dk if j in read else ZERO, first[i][0][1][j])
    key = lambda j: net.join((shared(i, j), shared(j, i)), "step 1", did, H("view", did, list(first.values())), i, j)
    return [xor(second[i][0][j, U], net.F(key(j), "seal", U)) for j in U[1:]]


def recorded(net, read):
    """A later read of lasting keys, beside two cheaters."""
    K, U = ring(net, LOW), (3, 4, 5)
    got = opened(K, taped(K), read, U)
    right = state(K, 3)["seeds"][U] in got      # judge
    return "the seed %s; %s" % ("shows" if right else "does not show", "a forgery" if any(K.forged(pieces(K, seeds(K) | {U: x})[:N1]) for x in got) else "no forgery")


def false_part(net, first, second, size):
    """Party 1 adds x to its first contribution, the image of x to its second, or both, before it commits."""
    K, a, x, S = ring(net, (1,), "3/5c"), net.alg, np.random.default_rng(1).integers(-size, size + 1, N1 + N2), (1, 2, 3)

    def add_(K, out):
        g = K.p[1].gen
        g["parts"] = [(g["parts"][0] + second * a.image(g["key"]["A"], x)) % Q, (g["parts"][1] + first * x) % Q]
        K.say(out, 1, K.p[1].bound(g, 1, g["parts"], g["sd"]))
    K.eight(8, r5=add_)
    psi = {j: p.gen["psi"][0] for j, p in K.p.items()}      # judge
    K.rounds(K.out, 9)
    fits = mid(pieces(K, {U: y for j in K.p for U, y in state(K, j)["seeds"].items()}) - K.key["u0"], Q)      # judge: the sum of all pieces less u_0
    out = ["t %s" % ("stays" if (K.key["t"] == a.image(K.key["A"], -sum(psi.values()))).all() else "moves"), "u_0 %s" % ("stays" if (fits == -sum(psi.values())).all() else "moves"),
           "preimage of t from the shares: %s" % ("values up to %d" % abs(fits).max() if (a.image(K.key["A"], fits) == K.key["t"]).all() else "none"),
           "honest set %s" % word(signs(K, (2, 3, 4))), "set with the cheater %s" % word(signs(K, S, b"plain"))]
    K.p[1].values[K.name, S]["share"] = K.p[1].values[K.name, S]["share"] + 6 * x
    out.append("and %s if it adds c x" % word(signs(K, S, b"test")))
    # The other four parties hold all seeds and their own noises, and they try two guesses: all pieces less u_0, and their noises alone.
    out.append("the others, pooled: %s" % ("a guess signs" if K.forged(fits[:N1]) or K.forged(-sum(psi[j] for j in net.good)[:N1]) else "neither of two guesses signs"))
    K.key = K.key | dict(u0=(K.key["u0"] - x) % Q)
    return "; ".join(out + ["honest set %s if the coordinator adds c x" % word(signs(K, (2, 3, 4), b"again"))])


def lost(net, left):
    """The coordinator alone shows the certificate to a relying party, and delivers it to all parties but these, whose runs end."""
    K = ring(net, (), "3/5")
    tape = taped(K, 8)
    true = {U: state(K, U[0])["seeds"][U] for U in K.plan.holders}      # judge
    [p.restart() if j in left else p.go(entries=list(K.out.values())) for j, p in K.p.items()]
    took = Outsider(net, 0).accept(desc=K.desc, named=K.name[1] if K.named() else ZERO, **K.key) == K.name[1]
    held = {U for p in K.p.values() for x in p.stores.values() for U in x["seeds"]}      # judge
    back = all(true[U] in opened(K, tape, U, U) for U in set(true) - held) if set(true) - held else "nothing is missing"
    return "it %s the key; %d of %d seeds are in stores; %d of %d sets sign; a recording of steps 1 and 2 and the holders' ML-KEM keys give back what is missing: %s" % (
        "takes" if took else "refuses", len(held), len(true), sum(signs(K, S) for S in K.plan.sets), len(K.plan.sets), back)


def again(net, who):
    """A second run, in which these parties take the bytes of the first."""
    K = ring(net, ())
    for j, p in K.p.items():
        p.stuck = net.rng.bytes(32)
    K.eight(8)
    for j, p in K.p.items():
        p.stuck = p.stuck if j in who else net.rng.bytes(32)
    L = Made(net, None, K.desc, (), K.p.items()).eight(8)
    return "the same key" if L.name == K.name else "another key, with %s" % ("the same matrix" if L.key["A"] == K.key["A"] else "another matrix")


def copied(net, good, lend, cls):
    """The play of variants/glaze_joined_inputs.py: copies from after step 5 stay back, the first runs open, and a cheater commits again for the copies."""
    if play(replay, HIGH, good, cls, lend)(net):
        return "a forgery under a certified key"
    return "no forgery; party %d refuses" % net.refused[0][0][1] if net.refused else "no forgery"


def restarts(net, bits, keys=16):
    """A cheater sees the honest coins, and sends its own only if the seed of the matrix starts with zero bits."""
    K, runs, made_ = ring(net, (1,)), 0, 0
    while made_ < keys:
        runs, L = runs + 1, Made(net, None, K.desc, (1,), K.p.items()).eight(4)
        if H("rho", L.p[1].gen["view1"], [e[0] for e in L.out.values()])[0] >> 8 - bits == 0:
            made_ += bool(play(lambda net: L.rounds(L.out, 5))(net)) and L.key["A"][0] >> 8 - bits == 0
    return "%.0f" % (runs / keys)


if __name__ == "__main__":
    def line(text, body, *a, drop=()): print("%s: %s" % (text, body(Land(1, drop), *a)), flush=True)
    print("A coalition deals all its seeds equal")
    for text, drop in (("all rules", []), ("no pair in a pair key", ["pair beside places"]), ("no pair, and no test that pair keys differ", ["pair beside places", "keys differ"]),
                       ("no pair and no places", ["pair named"]), ("no pair, no places, and no test that pair keys differ", ["pair named", "keys differ"])):
        line("  " + text, one_key, drop=drop)
    print("A recorded run and lasting ML-KEM keys, for the seed that party 3 deals to 4 and 5")
    for read in ((3, 4), (3, 5), (4, 5), (3,), (4,)):
        line("  the keys of %s" % " and ".join(map(str, read)), recorded, read)
    print("One cheater opens contributions that do not fit its pieces, on a recentred class, under all rules. Each key is certified")
    for text, *a in (("no change", 0, 0, 0), ("the first, by values up to 2", 1, 0, 2), ("the first, by values up to 2^15", 1, 0, 2 ** 15), ("the second, by the image of values up to 2", 0, 1, 2),
                     ("both, by values up to 2", 1, 1, 2), ("both, by values up to 2^21", 1, 1, 2 ** 21)):
        line("  " + text, false_part, *a)
    print("The coordinator withholds the certificate")
    line("  from 3 parties, and the relying party reads the N signatures alone", lost, (3, 4, 5), drop=["trusted name"])
    line("  from 2 parties, the same", lost, (4, 5), drop=["trusted name"])
    line("  from 3 parties, and the relying party waits until all N report a load", lost, (3, 4, 5))
    print("Runs are copied before the echo, beside two cheaters")
    for text, good, lend, cls in (("all three honest runs", (), False, "3/5"), ("the same, recentred", (), False, "3/5c"), ("two, and the third waits", (3,), False, "3/5"),
                                  ("two, and the third echoes the first list", (3,), True, "3/5")):
        line("  " + text, copied, good, lend, cls, drop=["never copied"])
    print("Bytes repeat")
    for who in ((1, 2, 3, 4, 5), (1, 2, 3, 4)):
        line("  at %d of 5 parties" % len(who), again, who)
    print("Runs for each certified key with 0, 2, 4 and 6 chosen bits of the seed of the matrix, in the mean of 16 keys:", ", ".join(restarts(Land(b), b) for b in (0, 2, 4, 6)))
