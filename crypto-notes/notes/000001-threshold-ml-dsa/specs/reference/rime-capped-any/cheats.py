"""Changes to values that party 2 (under the word all each party) sends or gets in a run of a vector file, each with the test that must
end the run. A test that names a party shows its number."""
from signer import *


def put(at, x): return lambda b: b[:at] + x + b[at + len(x):]
def flip(at): return lambda b: put(at % len(b), bytes([b[at] ^ 1]))(b)
def count(at, x): return lambda b: (body := put(66 + 8 * at, le(x, 8))(b[:-64])) + H(b"counts", [body])  # att, res, mark, top, U


def narrow(**values):
    """The key under a row with other values."""
    def change(key):
        key.g = changed(key.g, P=changed(key.g.P, **values))
        return key
    return change


def cheats(name, P, raw):
    """The list for one file, as (test, {value: change}). raw gives the inputs of the file."""
    head = raw("description head")
    start, end = [num(x) for x in split(head[69:], 8)] or (0, 1)

    def first(fresh, disk):  # Party 2's entry of round 1.
        return next(Run(describe(P, [enrolment(raw(f"seed {i}")) for i in range(1, P.N + 1)]), raw("seed 2"), fresh, 0, disk))

    def replay(b): return put(len(b) // P.N, first(bytes([1] * 32), {"marks": []}))(b)  # It comes from another run, and its signature verifies.
    def again(disk): return first(raw("run 2"), disk) and disk  # An earlier run had the same fresh bytes.
    def passed(r): return lambda disk: mark(disk, first(raw("run 2"), {"marks": []})[:64], r) or disk  # A copy has passed round r.
    def given(S): return lambda _: code(S)
    def others(_): return [lambda x: x[-2], lambda x: x[-1][1:], lambda x: flip(0)(x[-1]), lambda x: flip(-1)(x[-1])]  # A late, a cut and two changed messages.
    def off(_): return False

    def revive(b):  # The last attempt is called live.
        at = 74 + enc_size(P.L2, 6 * P.m) * b[73].bit_count()
        return b[:73] + bytes([b[73] | 1 << P.K - 1]) + b[74:at] + bytes(enc_size(P.L2, 6 * P.m)) + b[at:]

    def fewer(e): return {j: x for j, x in e.items() if j < P.K - 1}  # The last attempt gets no offset.
    def bit(j, more=b""): return lambda b: put(16, bytes([b[16] | 1 << j]))(b) + more
    def drop(b): return put(16, bytes([b[16] ^ 1 << P.K - 1]))(b)[:-enc_size(P.L2, 6 * P.m)]  # Party 2 does not keep the last attempt.
    steps, kept = ["reply to " + x for x in STEPS], {}
    def keep(b): return kept.setdefault("reply", b)
    def late(b): return kept["reply"]  # The reply to an earlier request comes again.

    return {
        "stock.txt": [
            *[("V1", {"description": f}) for f in (
                flip(0), flip(1), flip(2), put(3, b"\0"), put(4, b"\2"), flip(5), flip(69 + 4160), put(69 + 2592, b"\xff\xff"),
                lambda b: put(69, b[-4160:-1568])(b), lambda b: put(69 + 2592, b[-1568:])(b))],
            *[("V2", {f"reply {r}": flip(-1), f"entry {r + 1}": lambda b: require(False, "went on")}) for r in range(1, 8)], ("V2", {"reply 1": replay, "entry 2": lambda b: require(False, "went on")}), ("too long", {"reply 6": lambda b: b + b"\0"}),
            *[("loads", {f"ahead of reply {r}": others, "store": lambda b: require(False, "loads")}) for r in range(2, 8)],
            ("taken", {"ahead of reply 3": lambda _: [lambda x: x[-1]]}),
            ("S8", {"disk": again}), *[("S8", {"disk": passed(r)}) for r in (2, 7, 8)], ("V3", {"entry 2": flip(0)}), ("V3", {"entry 3": flip(0)}),
            *[(test + at + named, x | more) for at, more in ((" at the coordinator", {}), ("", {"tests of the coordinator": off})) for test, named, x in (
                ("V4", ": 2", {"entry 4": flip(0)}), ("V5", ": 2", {"entry 7": flip(-1)}), ("V5", ": 2", {"opening": put(0, le(q, 3))}),
                ("V4", ": 1", {"all entry 4": flip(0)}), ("V5", ": 1", {"all entry 7": flip(-1)}))],
            *[("not taken", {f"entry {r} on its way": f}) for r in (1, 4, 7, 8) for f in (flip(0), flip(-1), lambda b: b[:-1], lambda b: b"")],
            *[("not taken", {f"entry {r}": lambda b: b + b"\0"}) for r in range(1, 8)],
            *[("not taken", {f"entry {r}": lambda b: b[:-1]}) for r in (1, 2, 3, 4, 5, 7)], *[("not taken", {f"entry {r} comes": off}) for r in (1, 8)],
            ("loads", {**{f"ahead of entry {r}": others for r in range(2, 9)}, "store": lambda b: require(False, "loads")}),
            ("loads", {"ahead of entry 8": lambda _: [lambda x: x[5]], "store": lambda b: require(False, "loads")}),  # Round 6 has an empty body too.
            *[("taken", {f"ahead of entry {r}": lambda _: [lambda x: x[-1]]}) for r in (3, 8)],
            ("taken", {"ahead of entry 1": lambda _: [lambda x: first(bytes([1] * 32), {"marks": []})]}),  # Round 1 does not tell runs apart.
            ("record", {"entry 8 on its way": lambda b: b[:-1], "tests of the coordinator": off}),
            ("V8", {"store": lambda b: b[:-1]}), ("record", {"store": flip(0)}), ("record", {"signatures": lambda b: b[:-1]}),
            ("certificate", {"store": flip(69)}), ("certificate", {"store": flip(record_size(P))}), ("certificate", {"signatures": flip(0)}),
            ("V9", {"store": flip(-65)}), ("V9", {"store": flip(-129)}), ("V10", {"store": flip(-1)}),
            *[("counts", {"head": f}) for f in (flip(0), flip(66), count(0, P.Qa + 1), count(1, P.Q + 1), count(2, 1), count(3, 1), count(4, 1))],
            *[("C1", {"Open": put(73, code(S)), "set": given(S)}) for S in ([1, 3], [1, 2, 3])], ("C1", {"set": given([2, 3])}),
            ("C1", {"Open": lambda b: put(73, code([2, P.N + 1]) + b[209:337])(b), "set": given([2, P.N + 1])}),
            ("C1", {"Open": lambda b: flip(b.index(b[1:65], 81) + 64)(b)}),
            ("C2", {"head": count(0, P.Qa - P.K + 1)}), ("C3", {"Refine": flip(73)}), ("C5", {"Refine": flip(-1), "Reveal": revive}),
            ("C6", {"Reveal": flip(-9)}), ("C7", {"Sign": flip(73)}),
            ("C9", {"Sign": flip(-1)}), ("C9", {"Reveal": flip(-1)}), ("C9", {"Refine": flip(-1)}),
            *[("step 0", {"Commit": f}) for f in (put(0, b"\2"), flip(1), flip(64), lambda b: b[:-1], lambda b: b + b"\0")],
            *[("C0", {x: f}) for x in STEPS[1:] for f in (flip(0), put(0, b"\1"), lambda b: b[:72])], ("C0", {"Reveal": put(0, b"\3")}),
            *[("silence", {x: flip(64)}) for x in STEPS[1:]], ("a seed of zeros", {"session": lambda b: bytes(32)}),
            *[("echo", {x: f}) for x in steps for f in (flip(0), flip(15), lambda b: b[:15])],
            *[("echo", {x: keep, y: late}) for x, y in zip(steps, steps[1:])],
            ("C0", {"Respond": lambda b: b + b[-2:]}), ("C0", {"Respond": lambda b: b + b"\1"}),
            ("C8", {"Respond": lambda b: b[:73]}), ("C8", {"Respond": put(73, le(P.K, 2))}), ("C8", {"head": count(1, P.Q)}),
            *[("too long: 2", {x: lambda b: b + b"\0"}) for x in steps], *[("silence", {x: lambda b: b""}) for x in steps],
            *[("too short: 2", {x: f}) for x in steps for f in (lambda b: b[:-1], lambda b: b[:16])], ("too short: 2", {steps[3]: lambda b: b[:64]}),
            ("C3: 2", {steps[1]: flip(16)}), ("C7: 2", {steps[3]: flip(16)}), ("a group is too large: 2", {steps[2]: put(17, b"\xff" * 8)}),
            ("a bit out of play: 2", {"offsets": fewer, steps[2]: bit(P.K - 1, bytes(enc_size(P.L2, 6 * P.m)))}),
            ("a bit out of play: 2", {steps[2]: drop, steps[4]: bit(P.K - 1)}), ("silence", {steps[0]: flip(16)}),
            *[("padding bits are set: 2", {x: bit(P.K)}) for x in (steps[2], steps[4])]],
        "small.txt": [("bounds", {"head": count(4, P.B1 + 1)}), ("C2", {"head": count(4, P.B1)}), ("C2", {"head": count(3, P.B2)})],
        "clock.txt": [
            *[("V1", {"description": f}) for f in (put(4, b"\2"), put(77, le(start, 8)), put(77, le(start + 2**32 + 1, 8)), put(69, le(end - 1, 8)), put(77, le(start + 1, 8)))],
            *[("V7", {"key": narrow(**x)}) for x in ({"nb1": P.nb1 - 3}, {"nb2": P.nb2 - 3}, {"nr": P.nr // 2}, {"lv": P.lv // 2})],
            ("too long: 2", {steps[1]: lambda b: b + b"\0"}), ("C3: 2", {steps[1]: flip(16)}),  # Party 2 stands at the first place.
            *[("C2", {"now": lambda _, now=now: now}) for now in ((0, end), (end, start), (end, start - 1), (end, end + 1))],
            ("C2", {"made": lambda _: end, "now": lambda _: (end, end)}), *[("made", {"made": lambda _, x=x: x}) for x in (start - 1, end + 1)],
            ("fresh", {"fresh": lambda _: bytes(32)})],
    }.get(name, [])
