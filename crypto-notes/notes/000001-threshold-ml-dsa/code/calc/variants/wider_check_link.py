"""Four rules on the link (proofs/pingo-wider-check.md, section 6): own messages, the second lock, twins before the toss, and weights on the pool values.

Run: python3 wider_check_link.py   (about two minutes)

Five signers run the parties of wider_check_inputs.py on dealt masks, and two of them are corrupt. Key generation and the engine for coins are ideal.
Part 2 plays false scores on the small attempt, with 12 parities. Part 1 has true sizes: kappa of 128 values, 160 parities and 96 rows at the wider scales of section 3.4.
There a pool has one block, so a signer has 13 twins. The signers 3 and 5 are corrupt, and 3 is a keeper.
The coordinator adds 1 to one masked row mask in the link of the honest signer 1, in the list that all get, and calls one attempt on an approved message.
The keeper takes its keys, its blind and the weights off the sum toward its own lock, and is left with one element of K.
From the messages alone it forms a matrix A of 3 by 128 residues and a function F. The judge tests that the element is A kappa + F(twins), for the true kappa and twins of 1.
The twins stay hidden, so the run does not solve for kappa. wider_check_inputs.py does so on the small attempt, where kappa is one value.
"""
from sympy import GF
from sympy.polys.matrices import DomainMatrix

import _wider_parties
import wider_check_inputs
from wider_check_inputs import *


class Linked(Signer):
    def tests(s, o, i, n):
        """With the rule dropped the matrix of the link is a hash of the name, which all know before they deal their twins."""
        return super().tests(o if s.holds("twins before the toss") else {**o, "toss": o["pid"]}, i, n)

    def link(s, **m):
        """With the rule dropped each weight of the two pool values is 1."""
        if s.holds("weights on the pool values"):
            return super().link(**m)
        _wider_parties.big, FK.coins = (lambda *label: 1), lambda n, *label: FK.one if len(label) == 2 and type(label[1]) is int else Field.coins(FK, n, *label)
        out = super().link(**m)
        _wider_parties.big = big
        del FK.coins
        return out


def locked(m, n, *label):
    """With the rule dropped a lock expands the key in K alone."""
    return draw(m, n, *label[:3], label[3][0]) if label[0] == "lock" and locked.one else draw(m, n, *label)


wider_check_inputs.Signer, _wider_parties.draw, locked.one = Linked, locked, False
FULL = Full()
over = lambda a, b: FK.mul(a, power(b, p**3 - 2))


def read(net, d):
    """The pool and one call. Gives the run, the link of 1 as sent and as listed, and the element that the keeper reads, or None."""
    box = {}
    r = start(net, "dealt", (3, 5), (24,), lambda stage, i, m: box.update(m) or {**m, "links": moved(m["links"], "rows", d)} if stage == "link" else m)
    if not r:
        return None
    agree(r, (1,))
    r.signed = bool(r.sign((1, 3, 5), TEXT))
    o, vw = r.o(3), r.got["answer"][3]["vw"]
    shown = (FK.read(r.sums[3][0]) - sum(FK.coins(1, r.K[3].pair(j), "key", vw, 3, j) for j in r.S if j != 3)) % p
    return r, box["links"][1], moved(box["links"], "rows", d)[1], over(shown, FK.mul(FK.read(o["blocks"][0]["values"][1]), FK.mul(FK.coins(1, vw, 0), FK.coins(1, o["tr"], 1))))


def forms(x, o, sent, listed):
    """A and F, from the state of the cheater x and the two messages."""
    L, T, count = x.L, x.tests(o, 1, x.L.tests), len(sent["halves"])
    first = lambda m: H("rows", H("link", o["toss"], 1, m["parity"], m["halves"], m["root"]), m["rows"])
    R, h = signs(first(sent), L.rows, L.nk), H("second", first(sent), sent["z"])
    size = L.bits + L.tests + count
    masks = unmask(size, h, sent["fold"])

    def value(kappa, b):
        """The check value of the listed link for these values. All masks follow from them and the sent link."""
        nu = (T @ b + sent["parity"]) % 2
        w, halves, y = obj([*b, *ints(nu)]), obj(int(v) >> u & 1 for v in (T @ b + nu) // 2 for u in range(count // L.tests)), obj(sent["z"]) - R.astype(object) @ kappa
        fm = masks(*link_claim(np.concatenate([w, halves]), kappa, y % p, 0 * FK.one, T, sent["parity"], h, R, obj(sent["z"])))
        return x.link_point(o, 1, listed, np.concatenate([kappa, w]) % p, np.concatenate([(halves - obj(sent["halves"])) % p, (y - obj(sent["rows"])) % p, fm]))
    zero, unit = obj([0] * L.nk), lambda j: obj(int(n == j) for n in range(L.nk))
    weights = FK.coins(size + L.tests + L.rows, "weights", H("second", first(listed), listed["z"]))[:, -L.rows:]
    rows = weights @ (signs(first(listed), L.rows, L.nk) - R).astype(object) % p
    step_ = lambda j, b: (value(unit(j), b) - value(zero, b)) % p
    A = FK.mul(over(step_(0, [0] * L.bits), rows[:, :1]), rows)  # the folding scales all rows by one factor
    assert ints(step_(77, [1] * L.bits)) == ints(A[:, 77])
    return A, lambda b: value(zero, b)


def other_bit(how):
    """The cheater 5 proves its score under a mask whose bit 6 is not the one in d, and moves the score by 64 into the window."""
    def play(net):
        K, locked.one = born(net, "dealt", (4, 5)), "second lock" in net.drop

        def absorbed(x):  # bit 6 of both blocks flips, and each further twin takes up the change of its parity under the matrix that the name gives
            o = list(K[5].pools.values())[-1]
            R = K[5].tests({**o, "toss": o["pid"]}, 5, 12)
            return [v ^ (n in (6, 14)) for n, v in enumerate(x[:16])] + [v ^ int(R[t, 6] ^ R[t, 14]) for t, v in enumerate(x[16:])]
        lie = dict(twins=dict(twins=absorbed), chi=dict(chi=lambda x: x[:6] + [x[6] ^ 1] + x[7:]),
                   even=dict(twins=lambda x: [v ^ (n in (6, 14)) for n, v in enumerate(x)], parity=lambda sums, x: ints(sums % 2)))[how]
        while True:  # pools until an attempt fits and, with parities that are true modulo p, an even number of them is false in L
            r = start(net, "dealt", (4, 5), (12, 12), K=K, lies={5: lie})
            if how != "even" or 0 < (count := (K[5].tests(r.o(5), 5, 12)[:, [6, 14]].sum(axis=1) % 2).sum()) == count // 2 * 2:
                out = call(r, (1, 4, 5), 5, lambda b, k, v: 64 * (2 * K[5].rho(r.o(5), b, k)[6] - 1)) and not net.refused
                if "answer" in r.got:
                    break
        vw, keys = r.got["answer"][1]["vw"], [(K[1].pair(j), j) for j in r.S[1:]]
        net.opens = [len(r.got["answer"]), r.sums[1][0] == ints(sum(FK.coins(1, y, "key", vw, 1, j) for y, j in keys) % p), r.sums[1][1] == reduce(int.__xor__, (big(y, "key", vw, 1, j) for y, j in keys))]
        return out
    return play


if __name__ == "__main__":
    check.bad, world = 0, lambda seed, *drop: World(seed, drop, FULL, FULL.window)
    kept = [read(net := world(seed), 1) or net.refused for seed in range(3)]
    check("1. under all rules signer 1 refuses the list at the test of its own link in %d of 3 pools" % (n := kept.count([(1, "link", "own link")])), n == 3)
    still = [read(world(seed, "own link"), 0) for seed in range(3)]
    check("1. control: with the test dropped and no value moved, the keeper reads zero in %d of 3" % (n := sum(not any(ints(x[3])) for x in still)), n == 3)
    fits, rank, other, signed = [], [], [], []
    for seed in range(3):
        r, sent, listed, seen = read(world(seed, "own link"), 1)
        A, F = forms(r.K[3], r.o(3), sent, listed)
        kappa, b = obj(r.o(1)["aux"][r.A]["kappa"]), r.o(1)["twin"][:13]
        test = lambda k, b: ints((A @ k + F(b)[:, 0]) % p) == ints(seen)
        fits.append(test(kappa, b) and not r.net.refused), signed.append(r.signed)
        rank.append(DomainMatrix([[GF(p)(int(v)) for v in row] for row in A], A.shape, GF(p)).rank())
        other += [test(kappa + obj(int(n == 5) for n in range(128)), b), test(kappa, [1 - b[0]] + b[1:])]
    check("1. with the test dropped nobody refuses, and the keeper reads A kappa + F(twins) in %d of 3 pools, with A of rank %s modulo a prime of 80 bits" % (sum(fits), " ".join(map(str, rank))), all(fits) and rank == [3] * 3)
    check("1. control: another value of kappa or another twin fits in %d of 6" % sum(other), not any(other))
    check("1. the locks of the honest keepers stay shut, so these calls sign in %d of 3" % sum(signed), not any(signed))
    for rule, text, how in (("second lock", "2. the second lock: a false chi", "chi"), ("twins before the toss", "2. twins before the toss: twins that differ", "twins"),
                            ("weights on the pool values", "2. weights on the pool values: twins that differ, under parities that are true modulo p and false in L an even number of times", "even")):
        nets = [World(seed) for seed in range(4)]
        kept, gone = [other_bit(how)(net) for net in nets], [other_bit(how)(World(seed, (rule,))) for seed in range(4)]
        check("%s, and a release on a total outside the window: %d of 4 with the rule dropped, and %d under it" % (text, sum(gone), sum(kept)), all(gone) and not any(kept))
        shut = [5, how != "twins", how == "twins"]
        check("2. control: under the rule all five answer, and the key of the honest keeper 1 stays shut in %s alone in %d of 4" % ("LK"[how == "twins"], n := sum(net.opens == shut for net in nets)), n == 4)
    raise SystemExit(check.bad > 0)
