"""Section 11 of specs/glaze-helped-ahead.md: the single messages of ahead-steps.txt, inputs included, from whole runs on block 3
of a pool with dealt coins."""
from base import OFFLINE, ONLINE, Meter, short
import keys
from ahead import CTX, MSG, SEEDS, Block, Pool
from values import rho


class Kept(Meter):
    """It keeps the messages of each step, requests first."""

    def __init__(m): super().__init__(); m.kept = {}
    def note(m, from_party, party, message): m.kept.setdefault((m.phase, m.step), ([], []))[from_party].append(message)


class Dealt(Pool):
    """The engines run, and then each coin is set to the middle of the window."""

    def engines(p, to):
        to = super().engines(to)
        p.d = [((p.r.v0 + p.r.v1) // 2 + int(x.sum())) % 2**13 for b in range(p.n * p.m) for x in rho(p.V.block(b))]
        return to


def lines(key=None):
    key = key or keys.generate(keys.row(5, 3, "ramp", 5, 3), SEEDS, Meter())
    yield "head of the description", keys.head(key.row).hex()
    yield "input kid", key.kid.hex()
    yield from ((f"input seed {G}", key.sigma(keys.members(G)).hex()) for G in range(1, 32) if G.bit_count() <= 3)
    for coin, form in enumerate(("plain", "coin")):
        p = Dealt(meter := Kept(), key, [0, 1, 2, 3, 4], [1, 2, 3], coin + 1, 2, 2, 2, SEEDS, coin)
        last, x, made = meter.step - 1, Block(p, 3), lambda r: pool[OFFLINE, r]
        pool, meter.kept = meter.kept, {}
        assert x.run(CTX, MSG)
        step, open = lambda r: meter.kept[ONLINE, r], 5 if coin else 3
        out = {"request of Name": made(0)[0][:1], "input list": made(1)[0][:1], "input messages of Roots": made(last - 3)[1][:3],
               "points of the toss": made(last - 2)[1], "input tr": [p.tr], "tags toward each signer": made(last)[0],
               "input request of Reveal to its cells": [step(0)[0][0][:194]], "input request of Prove": step(2)[0][:1],
               "input call": [step(3)[0][0][2:58]], "input proofs": step(2)[1]}
        out |= {"parts of the coin": step(3)[1], "input second parts": step(4)[1]} if coin else {}
        out |= {"messages of Open": step(open)[1], "request of Answer": step(open + 1)[0][:1],
                "parts of Answer": [m[:192] for m in step(open + 1)[1]], "pid": [p.pid], "lst": [p.lst], "input ct": [x.ct]}
        yield from ((f"{what}, {form}", " ".join(m.hex() for m in v)) for what, v in out.items())
        yield f"messages of Echo of the helpers, {form}", short(b"".join(made(last - 1)[1][3:]))
    size = lambda r: 64 if r <= 30 else 32 if r == 31 else 128
    yield "messages for the powers by round and place", short(b"".join(m[-size(r):] for r in range(1, 33) for m in made(r)[1]))
