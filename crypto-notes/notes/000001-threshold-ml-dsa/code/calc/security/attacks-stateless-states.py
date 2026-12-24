"""Stolen states, the first honest share and a second version of the stateless signer on the Gyre circuit (proofs/stateless.md, section 7; ideas/test-opened/stateless.md, Limits).

Run:  python3 attacks-stateless-states.py   (about a minute)

Four parties, f = 1, at ML-DSA-65's sizes, under all rules, as a beacon whose last step needs a word for its round. Checks run in a field of degree 2, which no move here reads.
The thief holds the stored records of two parties and sends no request. It runs the circuit in the clear as a party at the point 0, which holds all seeds.
The seed of a round is SHAKE256 of its signature. A stock verifier judges each signature. _stateless_full.py says what is ideal.
"""
from _stateless_full import *

CTX = b"beacon"


def thief(n, records):
    """A party at the point 0 on the seeds and shares of the stolen records. Seeds that the records lack are left out."""
    x, first = Signer(n, 0, True), next(iter(records.values()))
    rec = dict(first, seeds={B: k for r in records.values() for B, k in r["seeds"].items()}, s1=at({j: r["s1"] for j, r in records.items()}, 0))
    x.disk, x.code = {first["kd"]: (rec, None)}, n.code
    return x


def ahead(n, x, msg):
    """The signature of the first accepted attempt, with each opened value formed in the clear."""
    c = dict(x.setting(n.key["kd"], CTX, msg, {}), at=msg)
    for a in range(40):
        x.restart()
        st = x.start(c, a)
        while (now := st["plan"][0][0]) != "end":
            st = x.absorb(c, st, dict(o=x.points(c, st)) if now == "round" else dict(v=x.vector(c, st)) if now == "open" else None, True)
        if not x.failed(c, st):
            return n.p.sign(c["rho"], c["t"], challenge(c["mu"], st["w1"]), st["w1"], st["psi"], packed((st["m"] + n.p.off) % Q, 1024, 2), n.p.off)


def released(n, msg):
    """The signature of the parties, through the honest coordinator."""
    for x in n.P.values():
        x.restart(), x.approve(n.key["kd"], CTX, msg), x.release(n.key["kd"], msg)
    return sign(n, msg, CTX)[0]


def opened_by(n, msg, words):
    """The corrupt party 4 coordinates. All parties approve the round, and only the listed honest ones hold the word for its last step."""
    rej = {j: {} for j in n.all}
    for j, x in n.P.items():
        x.restart(), x.approve(n.key["kd"], CTX, msg), j in words and x.release(n.key["kd"], msg)
    for a in range(40):
        r = Path_(n, a, msg, CTX)
        r.rej = rej
        if (sig := r.end()) != "rejected":
            return sig
        [rej[j].update({a: r.last[j]["rejected"]}) for j in n.all]


def seed(sig): return hashlib.shake_256(sig).digest(32)


n = Full(5, degree=2)
n.code = GATED
n.born(yes=())
two, one_ = thief(n, {j: n.record(j) for j in (1, 3)}), thief(n, {3: n.record(3)})
report("event", "two stored states", n, n.wins(two.disk[n.key["kd"]][0]["s1"]))
report("control", "one stored state, with its share taken for the key", n, n.wins(one_.disk[n.key["kd"]][0]["s1"]))
rounds = [b"round %d" % k for k in (7, 8, 9)]
one_.disk[n.key["kd"]][0]["s1"] = two.disk[n.key["kd"]][0]["s1"]
early, lone = [ahead(n, two, m) for m in rounds], [ahead(n, one_, m) for m in rounds]
true_ = [released(n, m) for m in rounds]
SAME = ("the bytes that the parties release", "%d valid signatures with other bytes" % sum(n.signed(m, s, CTX) for m, s in zip(rounds, lone)))
report("event", "honest runs on three rounds", n, all(n.signed(m, s, CTX) for m, s in zip(rounds, true_)), ("the stock verifier accepts", "refused"))
report("event", "two states, three signatures formed before any party is asked", n, early == true_, SAME)
report("control", "the same steps with the key and the three seeds of one state", n, any(a == b for a, b in zip(lone, true_)), SAME)
s1 = two.disk[n.key["kd"]][0]["s1"]
others = [alone(n.pub, s1, rounds[0], CTX, k) for k in range(16)]
valid = {s for s in others if n.signed(rounds[0], s, CTX)} - {true_[0]}
report("event", "two states, 16 more signatures on round 7", n, len(valid) == 16, ("16 other valid values", "fewer"))
tries = next(k for k in range(5000) if seed(alone(n.pub, s1, rounds[0], CTX, k))[0] == 0)
report("event", "two states, a value of round 7 whose seed starts with a zero byte, after %d signatures" % (tries + 1), n, n.signed(rounds[0], alone(n.pub, s1, rounds[0], CTX, tries), CTX), ("valid", "refused"))
report("control", "all parties lose their memory and sign round 7 again", n, released(n, rounds[0]) != true_[0], ("a second valid value", "the same bytes"))
for kind, words in (("control", ()), ("event", (2,))):
    report(kind, "round 10, a corrupt party and %d honest word for the last step" % len(words), n, n.signed(b"round 10", opened_by(n, b"round 10", words), CTX), ("the value opens", "no value"))
for x in n.P.values():
    x.code = ("the next rules of a beacon",) + GATED[1:]
second = released(n, rounds[0])
report("event", "a second version on the same stored keys signs round 7", n, second != true_[0] and n.signed(rounds[0], second, CTX), ("a second valid value", "the same bytes"))
