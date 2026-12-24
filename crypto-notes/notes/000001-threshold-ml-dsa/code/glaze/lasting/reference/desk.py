"""The driver of ../tests/common/run.rs: pools one after the other, and stages of blocks side by side.

A pool has set, task, blocks, groups and seeded (the round whose reply gives the toss seed). rounds() yields the messages and
the replies of each round, by place, and whether the round is the last. block(b) has commit(fresh), reveal(message) and
score(fresh), which give requests and replies by place, then passing(), steered (a score for each attempt) and
call(k, group, fresh), which yields such pairs up to Answer and sets signature."""


class Desk:
    def __init__(d, meter, seeds, stage):
        d.meter, d.seeds, d.stage, d.counts = meter, seeds, stage, dict(pools=0, blocks=0, passes=0, calls=0, signed=0)

    def step(d, *asked):
        """One round: the waiting replies of the session, one step of some blocks, or both."""
        parts = list(asked)
        if d.waiting:
            sent, replies, last = ([b""] * len(d.pool.set), None, True) if d.ready else next(d.rounds)
            parts, d.waiting, d.ready = [(d.waiting, sent)] + parts, replies, last
        join = lambda side: [b"".join(x[side][p] for x in parts) for p in range(len(d.pool.set))]
        replies = join(1)
        d.meter.round(d.pool.set, join(0), lambda p, _: replies[p])

    def open(d, pool, number):
        d.pool, d.rounds, d.waiting, d.ready, d.number = pool, pool.rounds(), [pool.task] * len(pool.set), False, number
        d.at = d.group = 0
        for _ in range(pool.seeded + 1):
            d.step()

    def sign(d, message):
        pool, fresh = d.pool, lambda ask, b: lambda i: d.seeds(ask, i, d.number << 24 | b, 32)
        while d.at < pool.blocks and d.group < pool.groups:
            stage = {b: pool.block(b) for b in range(d.at, min(pool.blocks, d.at + d.stage))}
            d.at += len(stage)
            d.step(*[x.commit(fresh("Commit", b)) for b, x in stage.items()])
            d.step(*[x.reveal(message) for x in stage.values()])
            d.step(*[x.score(fresh("Score", b)) for b, x in stage.items()])
            while not d.ready:
                d.step()
            d.counts["blocks"] += len(stage)
            d.counts["passes"] += sum(len(x.passing()) for x in stage.values())
            best = [(b, min(x.passing(), key=lambda k: x.steered[k])) for b, x in stage.items() if x.passing()]
            called, signature = 0, None
            for b, k in sorted(best, key=lambda x: stage[x[0]].steered[x[1]])[:pool.groups - d.group]:
                called, d.counts["calls"] = called + 1, d.counts["calls"] + 1
                for pair in stage[b].call(k, d.group, fresh("Prove", b)):
                    d.step(pair)
                d.group, signature = d.group + 1, stage[b].signature
                if signature:
                    break
            if called < len(stage):
                d.meter.local()
            if signature:
                return signature

    def first(d, pool, message, start=0):
        """pool(number, fresh) starts a pool on the count number, which the hosts raise at each start."""
        for number in range(start, start + 32):
            d.counts["pools"] += 1
            d.open(pool(number, lambda i: d.seeds("pool", i, number, 64)), number)
            signature = d.sign(message)
            if signature:
                d.counts["signed"] += 1
                return signature

    def further(d, message, count):
        """Up to count more signatures on the pool of the first one. It gives the last of them."""
        last = None
        for _ in range(count):
            signature = d.sign(message)
            if not signature:
                break
            d.counts["signed"], last = d.counts["signed"] + 1, signature
        return last

    def text(d):
        counts = ", ".join(f"{x}: {v}" for x, v in d.counts.items())
        return f"Counts {{ {counts} }} rounds {d.meter.rounds} sent {d.meter.sent}"
