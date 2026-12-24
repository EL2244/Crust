#!/usr/bin/env python3
"""One wrong challenge at one honest signer of Rime, on the reference program.
Run: python3 randomness-rime-wrong-challenge.py      (it imports code/rime/reference)

The fault puts another challenge, which passes the filter, in place of the pick of attempt 0, in the accept test and
in the response alike. Each session has one fault, and each nonce serves once. All other steps are the reference's,
in suite 1 with the option of fewer attempts."""
import copy
import importlib
import sys
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "rime" / "reference"))
fips, core, keygen, sign, suites, honest = map(importlib.import_module, "fips core keygen sign suites honest".split())
q = core.q


class Faulty(sign.Signer):
    """other(pick) gives the challenge that is read at attempt 0. early: the label of the masks reads it too."""
    other, early, always = None, False, False

    def set_flags(self, s, nonces):
        if self.other and s.picks[0]:
            s.picks[0] = copy.copy(s.picks[0])
            ctilde, s.picks[0].c = self.other(s.picks[0])
            if self.early:
                s.picks[0].ctilde = ctilde
        bits = super().set_flags(s, nonces)
        if self.always:  # a corrupt signer skips its test
            s.flags[0] = 1
            bits = core.pack(s.flags, 1)
        return bits


def group(T, N, name):
    for k in range(20):
        world = honest.World(f"{name}/{k}".encode())
        try:
            seeds, data = world.make_key(suites.params(suites.suite_of(1 + suites.FEWER), T, N, T + 1))
            return world, {i: keygen.recover(seed, world.description, data) for i, seed in seeds.items()}
        except core.Abort:
            continue


def session(world, signers, n, before_sign):
    """A session on the one approved message. It gives the coordinator's state, or None if attempt 0 is not released."""
    g = next(iter(signers.values())).g
    co = sign.Session(g, {i: p.offer(world.fresh(f"offer/{n}/{i}", 48)) for i, p in signers.items()})
    ask = co.commit_requests({i: world.fresh(f"salt/{n}/{i}") for i in signers})
    co.take_commitments({i: p.commit(ask[i], world.fresh(f"next/{n}/{i}", 48)) for i, p in signers.items()})
    ask = co.reveal_requests(b"", b"approved")
    ask = co.sign_requests({i: p.reveal(ask[i], lambda gid, S, ctx, m: m == b"approved") for i, p in signers.items()})
    if not co.picks[0] or not before_sign(co):
        return None
    co.read({i: p.sign(ask[i]) for i, p in signers.items()}, co.take_responses)
    return co if all(0 in m.z for m in co.m.values()) else None


def verifies(pk, message, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message, b"")
        return True
    except InvalidSignature:
        return False


def chosen(T, N, fault, sessions):
    """T - 1 corrupt signers. The fault names the pick that another message has on the same opened sum."""
    world, shares = group(T, N, "chosen")
    signers, won = {i: Faulty(shares[i]) for i in range(1, T + 1)}, 0
    for n in range(sessions):
        box = {}

        def aim(co):
            w = core.opened(co.P, co.total, [m.pad for m in co.m.values()])[0]
            box["pick"] = core.steer(co.g, fips.message_hash(co.g.pk, b"", b"never approved"), w)
            for i, p in signers.items():
                p.other = (lambda _: (box["pick"].ctilde, box["pick"].c)) if fault or i > 1 else None
                p.always = i > 1
            return box["pick"]
        co = session(world, signers, n, aim)
        if co:
            sig = core.combine(co.g, box["pick"], (box["pick"].offset + sum(m.z[0] for m in co.m.values())) % q)
            won += bool(sig) and verifies(co.g.pk, b"never approved", sig)
    return won


def order(d):
    """The largest k for which (X + 1)^k divides d modulo 2 and X^256 + 1."""
    d, k = [int(x) % 2 for x in d], 0
    while any(d) and sum(d) % 2 == 0:
        d, k = list(np.cumsum(d[::-1])[::-1] % 2)[1:] + [0], k + 1
    return k if any(d) else 256


def halves(kind, sessions):
    """2 of 3, signers 1 and 2, nobody corrupt. They hold the piece that party 3 lacks in halves."""
    world, shares = group(2, 3, "halves")
    signers, P, out = {i: Faulty(shares[i]) for i in (1, 2)}, shares[1].g.P, []
    piece = core.share(P, shares[1].pieces, 1, (1, 2))[:1280] % 2  # for the comparison alone
    for n in range(sessions):
        seen = {}

        def other(pick):
            for k in range(64):
                ctilde = world.fresh(f"fault/{n}/{k}", 48)
                c = fips.sample_in_ball(65, ctilde)
                if kind == "sign":
                    c = pick.c.copy()
                    c[np.flatnonzero(c)[k % 49]] *= -1
                if core.passes_filter(P, c):
                    seen["d"] = c - pick.c
                    return ctilde, c
        signers[1].other, signers[1].early = other, kind == "early"
        co = session(world, signers, n, lambda co: True)
        if co:
            twice = core.centred(2 * sum(m.z[0] for m in co.m.values()) % q)
            fits = bool(((twice - core.times(seen["d"], piece)) % 2 == 0).all())
            out.append((fits, 256 - order(seen["d"]) if fits else 0))
    return out


print("A chosen challenge beside T - 1 corrupt signers: forgeries on a message that was never approved")
for T, N in ((2, 2), (2, 3), (3, 3)):
    print(f"{T} of {N}: with the fault {chosen(T, N, True, 12)} of 12 sessions; control with no fault {chosen(T, N, False, 4)} of 4")
print("A random challenge at one of two holders of a piece, 2 of 3, seen by the coordinator alone")
for kind, text in (("random", "fault"), ("sign", "control, one flipped sign"), ("early", "control, the label of the masks reads the fault")):
    r = halves(kind, 16)
    print(f"{text}: released {len(r)} of 16; twice the sum fits (c' - c) times the piece modulo 2 in {sum(f for f, _ in r)};",
          "parity bits shown of 256 in each polynomial", [b for _, b in r])
