#!/usr/bin/env python3
"""Sessions and whole runs with levers, on the keys, stores and seeds of the tests.

Run: python3 runs.py FILE   for session.txt or signing.txt of ../vectors. It forms each line but those marked given, and exits 0 if all agree.
"""
from multiprocessing import Pool as Workers

from chain import *
from lab import ONLINE, Meter, seeds
import keyed

SEEDS, MEMBERS = seeds("glaze-levers/vectors"), (0, 4, 5, 6, 7, 8, 9)


def session(given):
    members = [Named(party=j, keys=[stream(b"\1" * 32, "pair key", min(i, j), max(i, j)).read(32) for i in range(5)]) for j in range(5)]
    stores, row = dealt(2, 1, 2, 1, 3, members, b"\2" * 32), lambda parts: digest(b"".join(parts))
    for number in range(1, 7):
        head = f"class {number}, "
        yield from ((x, None) for x in given if x.startswith(head + "given"))
        members, get = json.loads(given[head + "given set"]), lambda x: bytes.fromhex(given[head + "given " + x])
        plan, dg, ts = Plan(number, 3, [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)], 2, 2, len(members)), lambda r: get(f"digest after round {r}"), get("bytes of toss 1")
        assert get("bytes of party 0") == fixed("session/draws", 0, 64)
        by = {j: Session(stores[j], members, plan, get("sid"), fixed("session/draws", j, 64)) for j in members}
        sent, listed, framed = zip(*[p.upload(dg(0)) for p in by.values()])
        yield head + "listed samples", row(listed)
        yield head + "samples", row(sent)
        yield head + "handed samples and counters", row(rising(x) for x in framed)
        sums, quotients = plan.sums(sent)
        for p in by.values():
            p.uploaded(dg(0), sums, quotients[p.place], dict(zip(by, listed)), toward(dict(zip(by, framed)), p.i))
        sent = [p.project(dg(1) if plan.hashed else ts) for p in by.values()]
        yield head + "z", row(sent)
        for p in by.values():
            p.projected(sent)
        sent = {j: p.early(ts, dg(3 - plan.hashed)) for j, p in by.items()}
        yield head + "early test", row(rising(x) for x in sent.values())
        for p in by.values():
            p.tested(dg(3 - plan.hashed), toward(sent, p.i))
        sent = [p.multiply(dg(3 - plan.hashed)) for p in by.values()]
        yield head + "top bits", row(sent)
        less, carries = plan.carries(sent)
        for p in by.values():
            p.multiplied(carries[p.place])
        a = sum(p.slots for p in by.values()).reshape(-1, N)
        assert not any(((sum(p.ps for p in by.values()) - np.array([a[j] * a[k] for j, k in plan.products])) % P).flat)
        yield head + "shares of slots", row(pack(p.slots, 44) for p in by.values())
        yield head + "slots of Q cy", digest(pack(less, 44))
        yield head + "shares of products", row(pack(p.ps, 44) for p in by.values())
        sent = checked(by, 1, 6, dg(5))
        yield head + "cx", by[0].cx.hex()
        yield head + "check", row(sent)
    plan = Plan(2, 3, [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)], 2, 1, 17)
    sums, quotients = plan.sums([pack(obj(2**72 - 1 - 2**48 * (i + 1) * (j + 1) ** 3 for i in range(3 * N)), 72) for j in range(17)])
    less, carries = plan.carries([pack(obj((i * j + i // 32) % 32 for i in range(6 * N)), 5) for j in range(17)])
    yield from zip((f"17 signers, {x}" for x in ("sums of samples", "quotients by rank", "slots of Q cy", "carries by rank")),
                   (digest(sums), row(quotients), digest(pack(less, 44)), row(carries)))


def run(n):
    key = (lambda: keyed.five(5), lambda: keyed.on_groups(MEMBERS, SEEDS("deal", 0, 0, 64)), lambda: keyed.listed(SEEDS("deal", 0, 0, 1)), lambda: keyed.five(5, 1), lambda: keyed.five(3))[n]
    (group, keys), (seed, blocks, groups, number, more) = key(), ((0, 3, 2, 1, 2), (1, 3, 3, 4, 2), (1, 2, 2, 1, 0), (0, 2, 1, 1, 0), (0, 3, 2, 1, 0))[n]
    stores, d = stored(group, keys, bytes([seed]) * 32), Desk(Meter(group.row.N), SEEDS, 1)
    d.meter.begin(ONLINE)
    signature = d.first(lambda count, fresh: Pool(group, keys, stores, blocks, groups, (number, n != 3, n != 3), count, fresh), b"m")
    signature = d.further(b"m", more) or signature
    return d.pool.task.hex(), d.text(), d.meter.transcript(), digest(signature)


def signing():
    with Workers(5) as workers:
        five, on_groups, listed, chained, three = workers.map(run, range(5))
    yield from zip(("task", "run", "transcript", "signature"), five)
    yield "set on row 148", str(list(MEMBERS))
    yield "transcript on row 148", on_groups[2]
    yield from zip(("transcript on row 211", "signature on row 211"), listed[2:])
    yield from zip(("run with no tree", "transcript with no tree", "signature with no tree"), chained[1:])
    yield from zip(("transcript at the threshold 3", "signature at the threshold 3"), three[2:])


lines = lambda given: signing() if "task" in given else session(given)

if __name__ == "__main__":
    judge(dict(session="__main__", signing="__main__"), lambda name: ", given " in name)
