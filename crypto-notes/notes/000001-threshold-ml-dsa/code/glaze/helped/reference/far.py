"""The runs of tests/forms/far_vectors.rs: pools in all forms that reach the second byte of the number of a block, an attempt or a series."""
from multiprocessing import Pool as Processes

from base import ONLINE, Meter, Seeds, short
import ahead
import dealt
import keys
import online
from ahead_steps import Kept

SEEDS, CTX, MSG, FROM, LONG, WIDE = Seeds("far"), b"vectors", b"a message", 258, 280, 270


def so_far(meter): return bytes.fromhex(meter.transcript())
def key_of(*row): return keys.deal(keys.row(*row), SEEDS.get("deal", 0, 0, 64))


def sign(b, block): return next((b, x) for b in range(b, LONG) if (x := block(b)))


def long(meter, block):
    """The lines of a long pool, for the call that runs one block."""
    yield "long pool, transcript", so_far(meter)
    b = FROM - 1
    for _ in range(2):
        b, signature = sign(b + 1, block)
        yield f"long pool, signature in block {b}", signature
        yield f"long pool, transcript with block {b}", so_far(meter)
    used, b = b, FROM - 257
    while b < used - 256:
        b, _ = sign(b + 1, block)
    yield f"long pool, transcript with block {b}", so_far(meter)


def helped(meter):
    key = key_of(4, 1, "ramp", 5, 3, 3)
    S, named = keys.sets(key.row, 1)
    approvals, fresh = {i: (key.did, key.kid, S, i) for i in (0, 2, 4)}, lambda count: lambda what, i: SEEDS.get(what, i, count, 32)
    p = online.Pool(meter, key, S, named, LONG, 2, SEEDS, 0)
    yield from long(meter, lambda b: p.block(meter, b, approvals, CTX, MSG, {}, fresh(b)))
    p = online.Pool(meter, key, S, named, 1, WIDE, SEEDS, 1)
    yield "wide pool, transcript", so_far(meter)
    assert p.block(Meter(), 0, approvals, CTX, MSG, {}, fresh(1 << 16), start=FROM)
    yield f"wide pool, replies to Prove on attempt {p.k}", b"".join(p.proofs)
    yield "wide pool, replies to Answer", b"".join(p.answers)


def early(meter, coin):
    key = key_of(5, 3, "ramp", 5, 3)
    pool = lambda n, m, K, number: ahead.Pool(meter, key, *keys.sets(key.row, 1), 1 + coin, n, m, K, SEEDS, number)
    p = pool(LONG, 1, 2 - coin, 2 * coin)
    yield from long(meter, lambda b: ahead.Block(p, b).run(CTX, MSG))
    if not coin:
        p = pool(1, WIDE, 1, 4)
        yield "deep pool, signature", sign(FROM, lambda b: ahead.Block(p, b).run(CTX, MSG))[1]
        yield "deep pool, transcript", so_far(meter)
    p = pool(1, 1, WIDE, 2 * coin + 1)
    yield "wide pool, transcript", so_far(meter)
    p.meter, p.number = Kept(), 1  # the steps on this block read their bytes as in pool 1
    assert (x := ahead.Block(p, 0)).run(CTX, MSG, FROM)
    replies = lambda *steps: b"".join(m for n in steps for m in p.meter.kept[ONLINE, n][1])
    yield f"wide pool, replies to Prove on attempt {x.k}", replies(2)
    if coin:
        yield "wide pool, parts of the coin and second parts", replies(3, 4)
    yield "wide pool, replies to Open and Answer", replies(3 + 2 * coin, 4 + 2 * coin)


def masked(meter):
    key, V = key_of(4, 2, "ramp", 7, 7, 4, 2, 10), (0, 2, 4, 6)
    p = dealt.Pool(meter, key, LONG, 2, SEEDS, 0)
    yield from long(meter, lambda b: p.block(meter, b, V, CTX, MSG))
    p = dealt.Pool(meter, key, 1, WIDE, SEEDS, 1)
    yield "wide pool, transcript", so_far(meter)
    assert p.block(Meter(), 0, V, CTX, MSG, FROM + 1)
    yield "wide pool, attempts past 255 that pass", str([k for k in p.passing if k > 255]).encode()
    yield f"wide pool, replies to Prove on attempt {min(k for k in p.passing if k > FROM)}", b"".join(p.proofs)
    yield "wide pool, replies to Answer", b"".join(p.answers)


FORMS = {"online": helped, "ahead, plain": lambda m: early(m, 0), "ahead, coin": lambda m: early(m, 1), "dealt": masked}


def form(name): return [(f"{name}, {what}", short(value)) for what, value in FORMS[name](Meter())]


def lines():
    with Processes(len(FORMS)) as processes:
        for run in processes.imap(form, FORMS):
            yield from run
