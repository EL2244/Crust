"""Computes each line of vectors/*.txt again from the stored seeds and the coordinator's stored choices.
A control then flips one bit of a seed in each file, or changes one integer of the rows, and must fail. Changed heads, replies
and values of key generation must end a run at the test that their list names. Usage: python3 check.py [files]"""
import sys
from bisect import bisect
from copy import copy
from hashlib import shake_256
from multiprocessing import Pool
from unittest.mock import patch

import party
from heavy import heavy
from party import *
from rows import Row


def digest(b): return shake_256(b).hexdigest(32)


def refused(x, head, matrices):
    try:
        Counts(x.g, x.key.i).load(head, matrices)
    except Abort:
        return True


def least(holds):
    """The least coin from which a test holds, or 2^96."""
    lo, hi = 0, 2**96
    while lo < hi:
        lo, hi = (lo, (lo + hi) // 2) if holds((lo + hi) // 2) else ((lo + hi) // 2 + 1, hi)
    return le(lo, 16)


def parts(given, change):
    """The lines of parts.txt. A control adds 1 to one integer of each row."""
    def values(n, a, size): return (a * np.arange(n)**2 + np.arange(n)) % size - size // 2
    def places(m, n): return [256 * rho + x for rho in range(6) for x in sorted((7 * i + 11 * rho + n) % 256 for i in range(m))]
    def words(x): return digest(x.astype("<i4").tobytes())

    def sums(g):
        end, D = g.N * g.D + g.e, g.D
        W = [Weights(g, A)[1] for A in (0, D - 1, 2 * D + D // 3, end // 3 + 17, end // 2, end - 3 * D, end - g.e - 1, end - 1)]
        return digest(b"".join(le(min(sum(w[:i + 1]), 2**96), 16) for w in W for i in range(2 * g.h)))

    def check(P, x, **values):
        """The arguments of KeyCheck on row P with some values changed."""
        Q = copy(P)
        Q.__dict__.update(values)
        return Q, bytes([P.number] * 32), bytes([P.number] * 64), b"\1", x, 0

    def norm(P, x, name, top={"nr": 2**40, "nb1": 24, "nb2": 24}):
        """The least value at which line 1 holds, with the other two bounds out of the way."""
        return bisect(range(top[name]), False, key=lambda v: KeyCheck(*check(P, x, **top | {name: v, "nc": 0})))

    def counts(P, x, first, dl):
        """The least count at each level that line 7 passes on 200 samples, with line 1 and the other levels out of the way."""
        hits = Hits(*check(P, x, lv=7 * P.lv // 8, dl=dl, nc=first + 200), first)
        def holds(z, v): return KeyCheck(*check(P, x, nr=2**40, nb1=24, nb2=24, counts=[v if a == z else 200 for a in range(len(hits))]))
        with patch.object(party, "Hits", lambda *_: hits):
            return " ".join(str(bisect(range(200), False, key=lambda v: holds(z, v))) for z in range(len(hits)))

    def ranges(P):
        """Line 1 on vectors with one coefficient on either side of either end of its range, at each place."""
        Q, key, sid, U, _, r = check(P, None, nr=2**40, nc=0)
        ends = [2**(P.nb1 if p < N1 else P.nb2) for p in range(N1 + N2)]
        return digest(bytes(KeyCheck(Q, key, sid, U, v * (np.arange(N1 + N2) == p), r) for p, e in enumerate(ends) for v in (e - 1, e, -e, -e - 1)))

    for r in range(1, 9):
        P = Row(r)
        if change:
            setattr(P, change, getattr(P, change) + 1)
        yield from ((f"coarse {r}", sums(coarse(P))), (f"fine {r}", sums(fine(P))))
        yield f"first {r}", words(First(P, Bytes(bytes([r] * 64), FIRST, 0, 0, 0, first_size(P))))
        label = HR(b"piece", [bytes([r] * 64), b"\1", b"\0"])
        x = sample(Record(n1=N1, n2=N2), bytes([r] * 32), PIECE, label, (P.X1, 1), (P.X2, 1))
        yield from ((f"piece {r}", words(x)), (f"norm {r}", " ".join(str(norm(P, x, name)) for name in ("nr", "nb1", "nb2"))))
        yield from ((f"hits {r}", counts(P, x, 0, P.dl)), (f"late {r}", counts(P, x, P.nc - 200, P.dl)), (f"flat {r}", counts(P, x, 0, 0)))
        lower = check(P, x, lv=7 * P.lv // 8, nc=70000)
        if r == 4:
            yield "long 4", dict(given)["long 4"] if change else " ".join(map(str, Hits(*lower)))  # A control takes the stored value, for time.
        for at in 40, 56 + 6 * P.m, 408:  # The bytes run out in the challenge, in the last row of places, and not at all.
            b = shake_256().digest(at) + b"\xff" * (408 - at)
            with patch.object(party, "F", lambda key, purpose, n, label: b[136 * (n % 3):][:136]):
                yield f"short {r} {at}", " ".join(map(str, Hits(*lower, 69999)))
        yield f"ranges {r}", ranges(P)
        for made in 1000, 2500:
            n, amounts = Counts(Record(P=P, way=1, start=1000, end=1000 + 2**24), 1, made), []
            for now in (5000, 999), (5000, 3000), (7000, 2**20), (6000, 2**21), (2**25, 1000 + 2**24), (2**26, 1001 + 2**24):
                n.tick(*now)
                amounts += [n.Qa, n.Q, n.B1, n.B2]
            yield f"amounts {r} {made}", " ".join(map(str, amounts))
        for made in 999, 1001 + 2**24:  # Counts are made within the dates alone.
            try:
                assert not Counts(Record(P=P, way=1, start=1000, end=1000 + 2**24), 1, made)
            except Abort:
                pass
        yield from ((f"admit {r} {n}", "%d %d" % Margin(P, places(P.m, n), Ball(bytes([n] * 48)))) for n in range(3))
        W, I = values(N1 + N2, 7, 60001), places(P.m, 0)
        yield f"exponent {r}", f"{E(P, I, W)} {e(P, I, W, values(N1, 3, 90001), values(N2, 5, 30001))}"
    for x in [1, 2**40, 2**70 + 3] + [k * 2**83 - k for k in range(1, 16)]:
        yield f"accept {x}", least(lambda U: not Accept(x, le(U, 12))).hex()
    g = Record(P=row(4), rho=bytes(32))
    for name in (k for k, _ in given if k.startswith("places")):  # The sum cancels the offset, so that all gains are 0.
        v = Record(S=[-((Offset(g, 0)[1] + g.P.dA // 2) // g.P.dA)], p=[], vw=bytes(64), sd=[le(int(name[7:]), 8)])
        yield name, bytes(x % 256 for x in Places(g, v, 0, 0) or []).hex()
    yield from ((f"reset {r}", heavy(Counts, 49, r)) for r in range(6))
    for name in (k for k, _ in given if k.startswith("redraw")):  # A key on row 255, for which a draw fails line 7.
        seeds = {i: bytes([i] * 32) for i in (1, 2, 3)}
        description = describe(255, b"", [identity(x)[0] for x in seeds.values()])
        yield name, digest(KeyGen(description, seeds, {i: bytes([int(name[7:])] * 32) for i in seeds}))


def compute(given, out, log, change=lambda name, i, value: value, made={}):
    """Appends the lines that the specification gives for the inputs among the given lines: values, and messages."""
    one = dict(given)
    def raw(name): return bytes.fromhex(one[name])
    def keep(name, b): log.append((name, digest(b)))
    P, head = row(int(one["row"])), raw("description head")
    parties = range(1, P.T + 1)
    seeds = {i: raw(f"seed {i}") for i in parties}
    dates = [num(head[7:15]), num(head[15:23])] if head[6] else None
    description = describe(P.number, head[len(head) - head[4]:], [identity(seeds[i])[0] for i in parties], dates)
    data = made.get("data") or KeyGen(description, seeds, {i: raw(f"run {i}") for i in parties}, keep, dates[0] if dates else 0, change)
    nodes = [Party(Recover(seeds[i], change("trusted description", i, description), change("data", i, data)), now=tuple(map(int, one["now"].split()))) for i in parties]
    out += [("description", digest(description)), ("description head", description[:-2592 * P.T].hex())]
    out += [("recovery data", digest(data)), ("public key", digest(nodes[0].g.pk))]
    choices, s, m = [bytes.fromhex(v) for k, v in given if k == "choice"], 0, 0

    def offsets(g, v):
        r = Reader(choices.pop(0)[73 + 48 * P.T:])
        return change("offsets", 2, {j: r.number(2) for j, bit in enumerate(r.codes(1, P.K)) if bit})

    def wanted(g, v): return [num(x) for x in split(choices.pop(0)[73:], 2)] if choices and choices[0][:65] == b"\6" + v.cm else []

    def run(msg): return session(nodes, raw(f"session {s}"), [raw(f"fresh {s} {i}") for i in parties], b"ctx", msg, offsets, wanted, keep, None, True, change)

    def counts(name):
        for x in nodes:
            if not dates:  # A load gives the same counts, and refuses a changed head.
                head, matrices = x.counts.head(), x.counts.matrices()
                assert Counts(x.g, x.key.i).load(head, matrices).head() == head and refused(x, head[:-1] + bytes([head[-1] ^ 1]), matrices)
                for i in (x.key.i, x.key.i + 1):  # The own name loads, and that of another party's matrices does not.
                    body = head[:1122] + H(b"matrices", [x.g.gid, le(i, 2), matrices]) + head[1186:-64]
                    assert bool(refused(x, body + H(b"counts", [body]), matrices)) == (i != x.key.i)
            out.extend([(f"head {name} {x.key.i}", digest(b"" if dates else x.counts.head())),
                        (f"matrices {name} {x.key.i}", digest(b"" if dates else x.counts.matrices()))])

    while f"signature {m}" in one:
        sig = None
        while not sig:
            sig, s = run(le(m, 8)), s + 1
        out.append((f"signature {m}", digest(sig)))
        counts(m)
        m += 1
    if "head open 1" in one:  # The sessions that are left stop after step 3 and stay open.
        while choices:
            _, s = run(None), s + 1
        counts("open")
    return data


def cheats(P):
    """Changes to the seed and to the requests and replies of party 2, each with the test that must end the session and the party that it names."""
    def flip(at): return lambda b: b[:at % len(b)] + bytes([b[at] ^ 1]) + b[at % len(b) + 1:]
    def fewer(e): return {j: x for j, x in e.items() if j < P.K - 1}  # The last attempt gets no offset.
    def bit(j, more=b""): return lambda b: b[:16 + j // 8] + bytes([b[16 + j // 8] | 1 << j % 8]) + b[17 + j // 8:] + more
    def drop(b): return b[:16] + bytes([b[16] ^ 1 << P.K - 1]) + b[17:-enc_size(P.L2, 6 * P.m)]  # Party 2 does not keep the last attempt.
    steps = ["reply to " + x for x in STEPS]
    return [("seed", 0, {"seed": lambda b: bytes(32)}), *[("step 0", 0, {"Commit": f}) for f in (flip(0), flip(64), lambda b: b + b"\0", lambda b: b[:-1])],
            *[("C0", 0, {x: f}) for x in STEPS[1:] for f in (flip(0), lambda b: b[:72])],
            *[("echo", 0, {x: flip(72)}) for x in STEPS], *[("echo", 0, {x: f}) for x in steps for f in (flip(0), flip(15), lambda b: b[:15])],
            *[("too long", 2, {x: lambda b: b + b"\0"}) for x in steps], *[("silence", 0, {x: lambda b: b""}) for x in steps],
            *[("too short", 2, {x: lambda b: b[:-1]}) for x in steps],
            ("a group is too large", 2, {steps[0]: lambda b: b[:912] + b"\xff" * 8 + b[920:]}),
            ("low opening", 2, {steps[1]: flip(16)}), ("high opening", 2, {steps[3]: flip(16)}),
            ("a bit out of play", 2, {"offsets": fewer, steps[2]: bit(P.K - 1, bytes(enc_size(P.L2, 6 * P.m)))}),
            ("a bit out of play", 2, {steps[2]: drop, steps[4]: bit(P.K - 1)}), ("silence", 0, {steps[0]: flip(16)}),
            *[("padding bits are set", 2, {x: bit(at)}) for x, at in ((steps[2], P.K), (steps[4], P.K), (steps[5], 1))], ("far", 2, {steps[5]: flip(-1)})]


def key_cheats(P, head, seed):
    """The same for key generation and Recover among three parties. The word all makes each party change its value."""
    def flip(at): return lambda b: b[:at % len(b)] + bytes([b[at] ^ 1]) + b[at % len(b) + 1:]
    def put(at, x): return lambda b: b[:at] + x + b[at + len(x):]
    def narrow(P): return Record(**vars(P) | {"nb1": 1})  # No draw passes line 1.
    def stop(name): return {name: lambda _: require(False, "passes")}  # The run must end before this value is used, or pass up to it.
    if head[6]:
        return [("clock", 0, {"early": lambda x: x - 1}), ("clock", 0, {"early": lambda _: num(head[15:23]) + 1}),
                ("passes", 0, {"early": lambda _: num(head[15:23])} | stop("message 1")), ("dates", 0, {"description": put(15, head[7:15])}),
                ("dates", 0, {"description": put(15, le(num(head[7:15]) + 2**32 + 1, 8))}),
                ("passes", 0, {"description": put(15, le(num(head[7:15]) + 2**32, 8))} | stop("message 1"))]
    public = [("empty deal", 0, {"entry 1": flip(-1)}), ("signature", 0, {"message 2": flip(-1)}), ("signature", 0, {"reply 1": flip(0)}),
              ("encapsulation key", 2, {"entry 2": put(0, b"\xff\xff")}), ("coin", 2, {"entry 2": flip(-1)}), ("coin", 1, {"all entry 2": flip(-1)}),
              ("opening", 0, {"entry 4": flip(0)}), ("opening", 0, {"entry 3": flip(-4417)}), ("opening", 0, {"entry 3": flip(-4480)}),
              ("image", 0, {"image": put(0, le(q, 3))}), ("image", 0, {"image": lambda b: b[:-3] + b"\xff" * 3})]
    own = [224, 6227, 6227 + 1600, 4800, 48]  # The places of party 2 in the four replies, with its signature in the second.
    return [*[("description", 0, {"description": f}) for f in (flip(0), flip(1), flip(2), flip(3), put(2, b"\2\2"), put(5, b"\0"), put(6, b"\2"))],
            ("too long", 0, {"description": lambda b: b + b"\0"}),
            ("no place", 0, {"description": flip(-2592 - 1)}), ("two keys are equal", 0, {"description": lambda b: b[:-2592] + b[-3 * 2592:-2 * 2592]}),
            *[(test, 0, {f"reply {k}": f}) for k in range(1, 5) for test, f in (("too long", lambda b: b + b"\0"), ("too short", lambda b: b[:-1]))],
            *[("own entry", 0, {f"reply {k}": flip(at)}) for k, at in zip((1, 2, 2, 3, 4), own)],
            ("fresh", 0, {"fresh": lambda _: bytes(32)}), ("fresh", 0, {"fresh": lambda _: seed}),
            *[(test + " at the coordinator", 0, {f"message {k}": f})
              for k in range(1, 5) for test, f in (("too long", lambda b: b + b"\0"), ("too short", lambda b: b[:-1]))],
            *[(test + " at the coordinator", party, x) for test, party, x in public],
            *[(test, party, x | {"tests of the coordinator": lambda _: False}) for test, party, x in public],
            ("no draw passes the key check", 0, {"row": narrow}), ("tag", 0, {"reply 3": flip(-1)}), ("tag", 0, {"reply 3": flip(0)}),
            ("empty deal", 0, {"reply 1": flip(96)}), ("signature", 0, {"reply 2": flip(1600)}), ("tag", 0, {"all entry 3": flip(64)}),
            ("tag", 0, {"entry 3": flip(0)}), ("another description", 0, {"trusted description": flip(-1)}),
            *[(test, 0, x | stop("message 5")) for test, x in (("keys", {"entry 3": flip(64)}), ("keys", {"entry 3": flip(128)}), ("keys", {"reply 3": flip(192)}),
                                                               ("piece", {"image": flip(0)}), ("the box does not open", {"box": flip(0)}))],
            *[("certification", 0, {"message 5": f} | stop("all trusted description")) for f in (flip(0), flip(-1), lambda b: b + b"\0", lambda b: b[:-1])],
            ("certification", 0, {"data": flip(-1)}), ("too long", 0, {"data": lambda b: b + b"\0"})]


def border(P):
    """Whether Near holds at its bound, on both sides of a point and across q, and not one step further."""
    bound, one = P.hA * P.dA + 1 + 49 * 2**(P.nb2 - 10), np.eye(1, 256, dtype=np.int64)[0]
    def near(k, x): return Near(Record(P=P, rho=bytes(32), images={1: -(gA(P, k) + x * (np.arange(N2) == 700)) % q}), 1, k, one, np.zeros(N1, np.int64))
    return all(near(k, s * bound) and not near(k, s * (bound + 1)) for k in (np.zeros(N2, np.int64), np.full(N2, 16 * P.L - 1)) for s in (1, -1))


def ends(given, keys):
    """The number of cheats, in sessions or on keys, and those that do not end at their test."""
    P = row(int(dict(given)["row"]))
    if keys:
        made, listed, missed = {}, key_cheats(P, *(bytes.fromhex(dict(given)[x]) for x in ("description head", "seed 2"))), []
    else:
        made, listed, missed = {"data": compute(given, [], [])}, cheats(P), [] if border(P) else ["the bound of Near"]
    for test, party, changes in listed:
        def change(name, i, x): return changes["all " + name](x) if "all " + name in changes else changes[name](x) if i == 2 and name in changes else x
        end = None
        try:
            compute(given, [], [], change, made)
        except Exception as error:
            end = (str(error), error.party) if isinstance(error, Abort) else repr(error)
        missed += [(test, list(changes), end)] * (end != (test, party))
    return len(listed), missed


INPUTS, CHEATS = ("row", "seed", "run", "now", "fresh", "session", "choice"), ("cheats", "cheats on keys")


def differences(job):
    """The number of computed lines of a file, and the names of those that differ."""
    path, flip = job
    given = [tuple(x.rstrip().split(" =")) for x in Path(path).read_text().splitlines() if not x.startswith("#")]
    given = [(k, v.strip()) for k, v in given]
    if flip in CHEATS:
        return ends(given, flip == CHEATS[1])
    if path.endswith("parts.txt"):
        out = list(parts(given, flip))
        return len(given), [a[0] for a, b in zip(given, out) if a != b] + ["count of lines"] * (len(given) != len(out))
    want = [x for x in given if x[0].split()[0] not in INPUTS]
    given = [(k, format(int(v[0], 16) ^ 1, "x") + v[1:]) if k == flip else (k, v) for k, v in given]
    out, log, first = [], [], [x[0] for x in want].index("Keygen 0 to 1")
    try:
        compute(given, out, log)
    except (Abort, KeyError, IndexError):
        pass  # The stored choices no longer fit, and lines are missing.
    pairs = list(zip(want[:first], out)) + list(zip(want[first:], log))
    return len(want), [a[0] for a, b in pairs if a != b] + ["count of lines"] * (len(want) != len(out + log))


if __name__ == "__main__":
    files = sys.argv[1:] or sorted(map(str, (Path(__file__).resolve().parent / "vectors").glob("*.txt")))
    jobs = [(f, flip) for f in files for flip in ((None, "cA", "chi") if f.endswith("parts.txt") else (None, "run 1", "fresh 0 2", "session 0"))]
    jobs += [(f, CHEATS[0]) for f in files if f.endswith("small.txt")] + [(f, CHEATS[1]) for f in files if f.endswith(("small.txt", "clock.txt"))]
    with Pool() as pool:
        results = pool.map(differences, jobs, 1)
    good = bool(files)
    for (path, flip), (count, wrong) in zip(jobs, results):
        passed = len(wrong) > 1 if flip and flip not in CHEATS else not wrong
        good &= passed
        name = f"{count} {flip} end at their tests:" if flip in CHEATS else f"control on {flip}:" if flip else f"{count} lines:"
        print(Path(path).name, name, "pass" if passed else "FAIL", wrong[:3])
    sys.exit(not good)
