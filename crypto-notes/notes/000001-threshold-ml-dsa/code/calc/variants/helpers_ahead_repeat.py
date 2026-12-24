"""Random bytes that repeat at one honest signer of Pingo with helpers ahead (proofs/pingo-helpers-ahead.md, section 3). Such repeats lie outside the model.

Run: python3 helpers_ahead_repeat.py   (seconds)

The parties are those of _ahead_parties.py, under all rules, on the small attempt of _pingo_small.py, where key and response are one residue.
Key generation and both engines are ideal. An engine gives the same values again under a name that repeats, which stands for recorded replies.
Signer 1 is honest, and signers 2 and 3 cheat. The helpers 4 and 5 are honest, take part in the first pool and get no message in a replay.
"""
from _ahead_powers import Powered
from helpers_ahead_inputs import *


class Again(Ahead):
    """A holder whose source gives the same bytes each time at the steps in same."""
    same = ()

    def source(s, n, *more): s.rng = np.random.default_rng(num(H("source", s.i, n, more) if n in s.same else s.net.rng.bytes(32)))
    def fresh(s, size=32): return s.rng.bytes(size)
    def begin(s, **m): return s.source(1) or super().begin(**m)
    def roots(s, **m): return s.source(3) or super().roots(**m)
    def commit(s, **m): return s.source(5, m["b"]) or super().commit(**m)

    def laid(s, *a):
        out = super().laid(*a)
        s.last_claim = out[1]
        return out
    prove = Powered.prove  # a cheater that knows the folding coin moves one value of its first part


class Twice(Here):
    party = Again


def replay(old, form):
    """A new pool among the signers alone, on the recorded names and messages of the helpers. Gives it if signer 1 is ready."""
    S, A = old.S, old.A
    r = Leave(old.K, S, A, form, 1, 1, old.sizes, lambda stage, i, m: m if i in A or not i else None)
    r.ask("listed", A, lambda i: dict(names=[old.h[j] for j in S]))
    lists = r.ask("roots", A, lambda i: {})
    if 1 in lists:
        line = coefficients(P, r.ask("toss", A, lambda i: dict(lists=lists)))  # three points give the true polynomial
        r.left = {**old.left, **r.ask("ready", A, lambda i: dict(line=line))}
        return r if 1 in r.ask("confirm", A, lambda i: dict(macs={j: m["macs"][i] for j, m in r.left.items() if j != i})) else None


def signed(r, only=None):
    """A signature on an attempt in the window, as its number, the challenge and the response less the nonces of the cheaters."""
    for k, x in enumerate(r.scores(0, r.A, TEXT)):
        if inside(r, r.total(0, k, x)) and only in (None, k):
            (pick, _), z = r.call(0, k, x)
            return k, num(pick[:6]), z[0] - sum(r.o(i)["blocks"][0]["tries"][k]["y"] for i in (2, 3))


def first(form, same, edit=None):
    K = born(Twice(), "five", (2, 3))
    K[1].same, K[2].same, K[3].same = same, (1, 3), (1, 3)  # the cheaters repeat their roots and draw new nonces
    old = Leave(K, ALL(5), (1, 2, 3), form, 1, 1, [32], edit)
    old.pool(), agree(old, old.A)
    return old, old.net, signed(old)


def ahead(again):
    """Step 8b of the first pool shows the folding coin. A cheater fits a false score to it, in a replay or in a new pool on fresh bytes."""
    seen = []
    old, _, _ = first("coin", (1, 3) if again else (), lambda stage, i, m: seen.append(m) or m if stage == "z" else m)
    r = replay(old, "coin") if again else Leave(old.K, old.S, old.A, "coin", 1, 1, old.sizes)
    old.K[3].lie = dict(coins=seen)
    return bool(r and (again or r.pool())), far(r, r.A, 3)


def play(form, same):
    old, net, (k, c, z) = first(form, same)
    for _ in range(40):
        if not (r := replay(old, form)):
            return "not ready, refused at %s by %s" % net.refused[0][1:]
        if again := signed(r, k):
            key = (z - again[2]) * inv(SMALL.q, (c - again[1]) % SMALL.q) % SMALL.q
            return "ready, and two signatures on one attempt give the key: %s" % (key == sum(x[0] for _, x in net.pieces) % SMALL.q)


if __name__ == "__main__":
    check.bad = 0
    for same, want in (((1, 3, 5), "key: True"), ((1, 3), "key: False"), ((1, 5), "echo of the toss"), ((3, 5), "listed by base")):
        for form in ("plain", "coin"):
            check("bytes repeat in steps %s, form %s: %s" % (", ".join(map(str, same)), form, out := play(form, same)), out.endswith(want))
    check("bytes repeat in steps 1, 3: ready, and a false score passes on the folding coin that the first pool showed: %s" % (out := ahead(True),), out == (True, True))
    check("control, the same move in a new pool on fresh bytes: %s" % (out := ahead(False),), out == (True, False))
    raise SystemExit(check.bad > 0)
