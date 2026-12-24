"""Range keys: a vouch that does not need the hold of the plan lets the coordinator certify a key of its own.

Run: python3 attacks-out-of-order-vouch.py

Left out: the vouch step asks a party to test each opening against its commitment and sign the key. It does not ask
that the party holds the plan, that is, echoed the same key sum as N - f - 1 others, nor that it ran the opening round.
The attack: the coordinator keeps the plan back from one honest party and opens the kept key lots with the others.
It then sends the held-back party a sum equal to a key of its own plus the pads, which are now known. That party's
openings pass, it computes the coordinator's key and vouches for it, and with f corrupt vouches the card has its f +
1 signatures. The mend: only a party that holds the plan and ran the opening round vouches.
The steps are rounds 7 to 9 of section 3 in specs/range-keys.md. Signatures are modelled by keyed hashes, tags by a
table of who echoed what, and the key by a vector modulo q that the coordinator draws.
"""
import hashlib
import random

Q, WIDTH = 8380417, 8  # the modulus, and the values of the key vector t in this model
H = lambda *parts: hashlib.sha3_256(repr(parts).encode()).digest()
add = lambda *vs: [sum(col) % Q for col in zip(*vs)]
minus = lambda v: [-x % Q for x in v]


def pad(opening):
    data = hashlib.shake_256(b"pad" + opening.to_bytes(4, "little")).digest(4 * WIDTH)
    return [int.from_bytes(data[4 * k : 4 * k + 4], "little") % Q for k in range(WIDTH)]


def at_zero(points):
    total = 0
    for a, y in points:
        num = den = 1
        for b, _ in points:
            if b != a:
                num, den = num * -b % Q, den * (a - b) % Q
        total += y * num * pow(den, -1, Q)
    return total % Q


def run(n, needs_hold, rng, lie=True):
    f = (n - 1) // 3
    quorum, d = n - f, f + 1
    parties, corrupt = list(range(1, n + 1)), list(range(n - f + 1, n + 1))
    honest = [i for i in parties if i not in corrupt]
    late = honest[-1]
    identity = {i: rng.randbytes(32) for i in parties}
    sign = lambda i, pk: H(identity[i], "vouch", pk)
    # The D kept key lots: a body x + pad(op), a commitment to the opening op, and shares of op of degree f.
    lots = range(d)
    x = [[rng.randrange(Q) for _ in range(WIDTH)] for _ in lots]
    op = [rng.randrange(Q) for _ in lots]
    cm = [H(o) for o in op]
    lines = [[o] + [rng.randrange(Q) for _ in range(f)] for o in op]
    share = {l: [sum(c * l**e for e, c in enumerate(line)) % Q for line in lines] for l in parties}
    key_sum = add(*(add(xk, pad(o)) for xk, o in zip(x, op)))
    # Round 7: the plan (the key sum) goes to all but one honest party. A party holds a plan when quorum - 1 others echo
    # it with valid tags; corrupt parties echo anything.
    echoed = {l: key_sum for l in parties if l != late}

    def holds(l, plan):
        tags = sum(echoed.get(i) == plan or i in corrupt for i in parties if i != l)
        return echoed.get(l) == plan and tags >= quorum - 1

    # Round 8: the parties that hold the plan send their shares of the openings, and D of them give op.
    senders = [l for l in parties if holds(l, key_sum)][:d]
    opened = [at_zero([(l, share[l][k]) for l in senders]) for k in lots]
    # The late party gets a sum that gives the coordinator's own key.
    own = [rng.randrange(Q) for _ in range(WIDTH)] if lie else add(*x)
    late_sum = add(own, *(pad(o) for o in opened))
    echoed[late] = late_sum
    vouches = {i: sign(i, repr(own)) for i in corrupt}
    if (holds(late, late_sum) or not needs_hold) and all(H(o) == c for o, c in zip(opened, cm)):
        t = add(late_sum, *(minus(pad(o)) for o in opened))  # the late party's key: the sum less the pads
        vouches[late] = sign(late, repr(t))
    valid = [i for i, s in vouches.items() if s == sign(i, repr(own))]
    if len(valid) >= d:
        return f"a card with {len(valid)} signatures passes on {'the key of the coordinator' if lie else 'the true key'}"
    return f"the late party does not vouch, and the card has {len(valid)} of {d} signatures"


rng = random.Random(10)
for n in (4, 7):
    for needs_hold in (False, True):
        rule = "needs the hold" if needs_hold else "does not need the hold"
        print(f"N = {n}, the vouch {rule}: {run(n, needs_hold, rng)}")
    print(f"N = {n}, the vouch needs the hold, and the late party gets the true sum: {run(n, True, rng, lie=False)}")
