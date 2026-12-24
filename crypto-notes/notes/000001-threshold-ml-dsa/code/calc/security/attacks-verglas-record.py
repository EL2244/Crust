"""Verglas: a signer that loads an altered public record answers linear questions on the FHE key.

Run: python3 attacks-verglas-record.py   (about five minutes on four cores)
Models: the step of _verglas_gate.py, for 2 of 3. The rule that is dropped, "own record": a signer takes only the
record that its share was made with. Without it the signer compares the ML-DSA key and the digest of the run, which
the change keeps.
Move 1, by the coordinator alone, on two signers. It adds K Y^(-i) to the half a of the record's ciphertext of Gamma,
with K = 32 Q / (769^4 2^8). The sum of the shares of v then moves by -32 <e, (sk[64 k + i])_k>, and its guard bits show
this inner product modulo 8. Elimination modulo 8 gives 128 coefficients of sk, and 128 values of i give all of them.
The same move works on one honest signer beside a corrupt one. Attempts on an altered record do not sign.
Move 2, by the coordinator and one corrupt signer, on one honest signer and one record. The corrupt signer chose the
MAC key Y^0, so lanes 1 to 20 of its tag hold no plaintext and show whole integers. The change is K times a sum of
3^j Y^(-i_j) over eight shifts, so each lane reads eight columns of sk as digits in base 3.
With sk the adversary decrypts x and u of eleven public attempts, solves for s1 and signs a fresh message.
Controls: the record unchanged; the rule in force; move 2 under a MAC key that the dealer drew.
"""
import multiprocessing

import numpy as np

import _mldsa65 as ml
from _verglas_gate import *

UNIT = 32 * BIG // WIRE
SIGNERS = [1, 2]


def altered(record, change):
    b, a = record["gamma"]
    return record | dict(gamma=(b, (a + change) % COL))


def solve_mod_8(rows, symbols):
    """The ternary solutions of rows x = symbols modulo 8, or None while more than one column has no odd pivot."""
    m, at, pivots = np.concatenate([rows, np.array(symbols)[:, None]], 1) % 8, 0, {}
    for col in range(128):
        odd = np.flatnonzero(m[at:, col] % 2)
        if len(odd):
            m[[at, at + odd[0]]] = m[[at + odd[0], at]]
            m[at] = m[at] * m[at, col] % 8  # an odd number is its own inverse modulo 8
            factor = m[:, col].copy()
            factor[at] = 0
            m = (m - factor[:, None] * m[at]) % 8
            pivots[col], at = at, at + 1
    free = [col for col in range(128) if col not in pivots]
    if len(free) > 1:
        return None
    found = []
    for guess in (-1, 0, 1) if free else (0,):
        x = np.full(128, guess)
        rest = (m[:, -1] - guess * m[:, free].sum(1)) % 8
        x[list(pivots)] = ml.centre(rest[list(pivots.values())], 8)
        if np.abs(x).max() <= 1 and not rest[at:].any():
            found.append(x)
    return found


def guard_bits(shift, change=True, dropped=("own record",), corrupt=()):
    """Move 1. Asks in blocks of seven attempts until one solution is left. Gives it, the count of answers and of attempts whose tags fit."""
    WORLD.rng = np.random.default_rng([1, shift])
    parties = [Signer(WORLD.deal(i), WORLD.evaluation, np.random.default_rng([2, shift, i]), ("own record",) if i in corrupt else dropped) for i in SIGNERS]
    try:
        for party in parties:
            party.load(altered(WORLD.record, monomial(UNIT * change, -shift)))
    except Refused:
        return None, 0, 0
    rows, symbols, fits = [], [], 0
    while len(rows) < 200:
        attempt = WORLD.attempt()
        answers = [party.answer(SIGNERS, attempt["number"]) for party in parties]
        rows.append(-autocorrelation(ml.sample_in_ball(attempt["tag"])))
        symbols.append((sum(answer[-1] for answer in answers) % 256 + 16) // 32)
        fits += tags_fit(parties, answers)[0]  # for the judge alone
        if len(rows) % 7 == 0 and len(rows) > 127:
            found = solve_mod_8(np.array(rows), symbols)
            if found is not None and len(found) == 1:
                return found[0], len(rows), fits
    return None, len(rows), fits


def one_honest_signer(world, change=True, dropped=("own record",)):
    shifts = [half + 20 * j - 1 for half in (0, RING // 2) for j in range(4)]
    record = altered(world.record, sum(monomial(UNIT * 3**j * change, -i) for j, i in enumerate(shifts)))
    honest = Signer(world.deal(1), world.evaluation, np.random.default_rng(3), dropped)
    corrupt = Signer(world.deal(2), world.evaluation, np.random.default_rng(4), ("own record",))
    try:
        honest.load(record)
    except Refused:
        return None, 0
    corrupt.load(record)
    rows, lanes = [], []
    while len(rows) < 200:
        attempt = world.attempt()
        sums = np.array(honest.answer(SIGNERS, attempt["number"])) + corrupt.answer(SIGNERS, attempt["number"])
        seen = ml.centre(sums[LANES + 1:2 * LANES] - 256 * np.array(corrupt.offset[1:]), WIRE)
        rows.append(-autocorrelation(ml.sample_in_ball(attempt["tag"])))
        lanes.append((seen + 16) // 32)
        if len(rows) >= 128 and ml.solve(np.array(rows), np.array(lanes)[:, 0])[0] is not None:
            break
    sk = np.zeros(RING, dtype=np.int64)
    for lane in range(1, LANES):
        x = ml.centre(ml.solve(np.array(rows), np.array(lanes)[:, lane - 1])[0])
        for i in shifts:
            digit = ml.centre(x, 3)
            x = (x - digit) // 3
            if (i + lane) % (RING // 2) < STRIDE:
                sk[i + lane:i + lane + RING // 2:STRIDE] = digit
    return sk, len(rows)


def judge(world, sk):
    """The count of right coefficients, and whether sk leads to a signature that the verifier accepts."""
    if sk is None:
        return 0, False
    s1 = signing_key(sk, [world.attempt(with_nonce=True) for _ in range(11)])
    return int((sk == world.sk).sum()), ml.forges(world.key.pk, s1, np.random.default_rng(5))


if __name__ == "__main__":
    assert honest_run_opens(7, 2, 3)
    WORLD = World(1, 2, 3)
    for kind, text, shift, how in (("event", "two honest signers", 0, {}), ("control", "two honest signers, record unchanged", 0, dict(change=False)),
                                   ("control", "two honest signers, rule in force", 0, dict(dropped=())), ("event", "one honest signer", 5, dict(corrupt=(2,))),
                                   ("control", "one honest signer, rule in force", 5, dict(corrupt=(2,), dropped=()))):
        x, count, fits = guard_bits(shift, **how)
        got = x is not None and (x == WORLD.sk[shift:shift + RING // 2:STRIDE]).all()
        ml.report(kind, f"move 1, {text}: {count} answers each, tags fit in {fits} attempts; 128 coefficients of sk", got)
    shifts = [half + i for half in (0, RING // 2) for i in range(STRIDE)]
    with multiprocessing.get_context("fork").Pool(4) as pool:
        parts = pool.map(guard_bits, shifts)
    sk = np.zeros(RING, dtype=np.int64)
    for i, (x, _, _) in zip(shifts, parts):
        sk[i:i + RING // 2:STRIDE] = x
    WORLD.rng = np.random.default_rng(8)
    right, forged = judge(WORLD, sk)
    counts = [count for _, count, _ in parts]
    print(f"move 1, 128 records: {sum(counts)} answers of each signer ({min(counts)} to {max(counts)} a record), {right} of {RING} coefficients right")
    ml.report("event", "move 1, 128 records: sk, then s1 and a forgery", right == RING and forged)
    one = {2: np.eye(LANES, dtype=np.int64)[0]}
    for kind, text, delta, how in (("event", "one record", one, {}), ("control", "record unchanged", one, dict(change=False)),
                                   ("control", "rule in force", one, dict(dropped=())), ("control", "a MAC key from the dealer", None, {})):
        world = World(6, 2, 3, chosen_delta=delta)
        sk, count = one_honest_signer(world, **how)
        right, forged = judge(world, sk)
        ml.report(kind, f"move 2, {text}: {count} answers of the honest signer, {right} of {RING} coefficients right; sk, s1 and a forgery", right == RING and forged)
