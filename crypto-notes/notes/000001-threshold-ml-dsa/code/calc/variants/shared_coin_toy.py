"""The engine for the coins of Pingo, as a toy at true sizes (proofs/pingo-coin.md).

Run: python3 shared_coin_toy.py   (about one minute)

Part 1 checks fields and tables. Part 2 runs the circuit on values and on shares. Part 3 tests the order of masks in Lemma C3.
Part 4 plays false replies against all rules and with one rule dropped. Part 5 tries to read hidden bits in the same two ways.
"""
from fractions import Fraction
from itertools import product
from math import log2

from _shared_coin import *

rng, key, C, SHAPE = np.random.default_rng(1), Key(5, 2, b"five"), (1, 2), (((1, 3, 4), (3, 4, 5)), 12, 21)
Z = np.eye(1, 32, 1, dtype=np.uint8)[0]
half = power(Z, 256**16)
assert (power(half, 256**16) == Z).all() and (power(half ^ Z, 2**256 - 1) == ONE).all()
for thr, to, _, masses in TABLES:  # a cell is kept with chance sum_t 2^-t a_t
    keep = [sum(Fraction(x >> 43 - t & 1, 2**t) for t in range(1, 44)) if to[j] != j else 1 for j, x in enumerate(thr)]
    assert all(keep[J] + sum(1 - keep[j] for j in range(16) if to[j] == J) == Fraction(masses[J], 2**43) for J in range(16))
print(f"1. the modulus is irreducible; the first-zero rule gives the tables' masses, within 2^{log2(sum(t[2] for t in TABLES)):.2f} of geometric ones")


def direct(key, pid, K, active, chain, far, fair=None, spoil=0):
    """d from the same fair bits and masks, by the definition of the coin."""
    w, out = inputs(key, 0, (pid, False), K, active, chain, fair=fair), []
    for k in range(K):
        ones, digits = next((s for s in range(chain) if not w["c", s][k]), far), []
        for t, (thr, to, *_) in enumerate(TABLES):
            cell = sum(int(w["m", t, 1 << b][k]) << b for b in range(4))
            zero = next((n for n, (B, s) in enumerate((B, s) for B in range(5) for s in range(BLOCKS[B])) if not w["r", t, B, s][k]), None)
            digits.append(cell if zero is not None and (thr[cell] ^ spoil) >> 42 - zero & 1 else to[cell])
        out.append((256 * ones + 16 * digits[1] + digits[0] + sum(int(w["b", i, l][k]) << l for i in range(len(active[0])) for l in range(13))) % 2**13)
    return np.array(out), int(np.prod([w["c", s] for s in range(chain)], axis=0).sum())


true, _ = clear(key, "wide", 40000, *SHAPE)
want, far = direct(key, "wide", 40000, *SHAPE)
assert (sum(true["s", l].astype(int) << l for l in range(13)) == want).all() and far
print(f"2. on values: 40000 coins agree with the definition, {far} of them in the last case of the chain")
for chain in (1, 12, 21):  # forced fair bits: each cell with each place of the first zero, and each length of the chain
    fair, n = rng.integers(0, 2, (94 + chain, 704), dtype=np.uint8), np.arange(704)
    for at, count, ones in ((4, 43, n // 16), (51, 43, 43 - n // 16), (94, chain, n % (chain + 1))):
        place = np.arange(count)[:, None]
        fair[at:at + count] = np.where(place < ones, 1, np.where(place == ones, 0, fair[at:at + count]))
    fair[0:4] = fair[47:51] = n >> np.arange(4)[:, None] & 1
    true, want = clear(key, "forced", 704, SHAPE[0], chain, 24, fair=fair)[0], direct(key, "forced", 704, SHAPE[0], chain, 24, fair)[0]
    assert (sum(true["s", l].astype(int) << l for l in range(13)) == want).all()
    assert (want != direct(key, "forced", 704, SHAPE[0], chain, 24, fair, spoil=1)[0]).any()
print("   so do 704 forced coins for each of three chains, and they tell thresholds with the last bit flipped")
for T, f, shape in ((5, 2, (16, *SHAPE)), (7, 3, (8, ((7, 1, 2, 3), (1, 2, 3, 4)), 14, 22)), (6, 2, (8, ((1, 2, 3, 4, 5, 6),), 21, 24))):
    k = Key(T, f, b"row")
    out, logs, seen = run(k, "a", *shape)
    assert all(o[0] and (o[1] == direct(k, "a", *shape)[0]).all() and o[2] == out[1][2] for o in out.values())
    print(f"   on shares, T = {T}, f = {f}, {len(shape[1][0])} active, chain {shape[2]}: all pass with true d; {len(logs[1]['weight'])} bits and "
          f"{len(logs[1]['left'])} products per coin, {len(seen)} rounds for {shape[0]} coins")

base, log = clear(key, "order", 8, *SHAPE)
noise = [rng.integers(0, 2, (len(log[r]), 8), dtype=np.uint8) for r in range(1, ROUNDS + 1)]
base, time = clear(key, "order", 8, *SHAPE, replies=noise)[0], list(base)
order = [p for p in time if p[0] not in ("s", "carry")] + [p for l in range(13) for p in [("s", l)] + [x for x in time if x[:2] == ("carry", l + 1)]]
bad = {"lemma": 0, "time": 0}
for p in order:
    moved = clear(key, "order", 8, *SHAPE, replies=noise, flip=lambda n: int(n == (("b", 1, p[1]) if p[0] == "s" else p)))[0]
    for name, seq in (("lemma", order), ("time", time)):
        bad[name] += not (moved[p] ^ base[p]).all() or any((moved[x] != base[x]).any() for x in seq[:seq.index(p)])
print(f"3. on false replies, matched bits that move an earlier place: {bad['lemma']} of {len(order)} in the lemma's order, {bad['time']} in the order of rounds")
assert bad["lemma"] == 0 < bad["time"]

print("4. false replies: honest signers that pass under all rules; with the rule dropped")
at = lambda logs, name: next((r, logs[1][r].index(name)) for r in range(1, ROUNDS + 1) if name in logs[1].get(r, ()))
row = lambda logs, name: [p for r in range(1, ROUNDS + 1) for p in logs[1][r]].index(name)
number = lambda a: int.from_bytes(np.ascontiguousarray(a).tobytes(), "little")


def solve(columns, goal):
    """Bits x with the sum of x_n columns[n] equal to goal over GF(2), or None."""
    pivots = {}
    for n, c in enumerate(columns):
        tag = 1 << n
        while c and c.bit_length() in pivots:
            c, tag = c ^ pivots[c.bit_length()][0], tag ^ pivots[c.bit_length()][1]
        if c:
            pivots[c.bit_length()] = c, tag
    tag = 0
    while goal and goal.bit_length() in pivots:
        goal, tag = goal ^ pivots[goal.bit_length()][0], tag ^ pivots[goal.bit_length()][1]
    return None if goal else [tag >> n & 1 for n in range(len(columns))]


def top(r, reply, logs, who=key.S):  # the top bit of the first d flips, which moves the window by 11 nats
    for j in who if r == ROUNDS else ():
        reply[j] = reply[j].copy()
        reply[j][0, 0] ^= 1


def error(logs):  # the false claim's error after all levels: a public value
    D = logs[1]["weight"][row(logs, ("s", 12)), 0]
    for L, zeta in logs[1]["coins"]:
        D = times(D, basis(2 * L - 1, zeta)[0])
    return D


def play(what, drop, move, honest=(3, 4, 5), **more):
    result = []
    for rules in ((), drop) if drop else ((),):
        out = run(key, what, 4, *SHAPE, drop=rules, move=move, **more)[0]
        false = not np.all(out[3][1] == direct(key, what, 4, *SHAPE)[0])
        result.append(sum(out[j][0] for j in honest))
    print(f"   {what}: " + "; ".join(map(str, result)) + (f", with a false d: {false} (without {' and '.join(drop)})" if drop else ""))
    assert result[0] == 0 and (not drop or result[1] == 3 and false)


def shift(at_round):
    def move(r, reply, sent, logs):
        for j in reply if r == at_round(logs) else ():
            reply[j] = reply[j] ^ np.uint8(1)
    return move


play("a false product", (), shift(lambda logs: 5))
play("a false value of a level", (), shift(lambda logs: 27))
play("a false last value", (), shift(lambda logs: 30))
play("a false bit to one signer", (), lambda r, reply, sent, logs: top(r, reply, logs, [4]))
play("one honest signer on another name", (), lambda *a: None, other=(5,))
play("a false bit of d", ("openings in the batch",), lambda r, reply, sent, logs: top(r, reply, logs))
ahead = run(key, "errors aimed at the weights", 4, *SHAPE, drop=("replies in the weights",))[1]
pick = solve([number(x) for x in ahead[1]["weight"][:100].reshape(-1, 32)], number(ahead[1]["weight"][row(ahead, ("s", 12)), 0]))


def aimed(r, reply, sent, logs):
    top(r, reply, logs)
    for j, (n, name) in product(reply, enumerate(logs[1].get(r, ()))):
        if row(ahead, name) < 100:
            reply[j][n] ^= np.array(pick[4 * row(ahead, name):][:4], np.uint8)


play("errors aimed at the weights", ("replies in the weights",), aimed)


def mend(r, reply, sent, logs):  # one false value at a spare node cancels the error at a coin that is known ahead
    top(r, reply, logs)
    if r == ROUNDS + 1:
        L = logs[1]["L"]
        w = basis(2 * L - 1, link(1, r, logs[1]["g"], 0)[1][0])
        for j in reply:
            reply[j][L - 1] ^= times(times(logs[1]["weight"][row(logs, ("s", 12)), 0], w[0]), power(w[L], 2**256 - 2))


play("a level aimed at its coin", ("replies in the coins",), mend)


def last(change):
    def move(r, reply, sent, logs):
        top(r, reply, logs)
        if r == "verdict":
            reply.update({v: change(v, dict(reply), sent, logs) for v in (3, 4, 5)})
    return move


play("the error added to the verdict", ("blind",), last(lambda v, reply, sent, logs: reply[v] ^ error(logs)))
play("a cheater's blind used for others", ("target in blinds",), last(lambda v, reply, sent, logs: reply[v] ^ reply[1] ^ logs[1]["own"]))


def one_pad(v, reply, sent, logs):  # messages of one signer toward v and toward cheater 1 differ by a multiple of the two blinds
    through = lambda points, at: xor([MUL[weight_at(at, n, points), x] for n, x in points.items()])
    delta = {0: error(logs), 1: logs[1]["delta"], 2: logs[2]["delta"]}
    both = {j: times(sent[j][v] ^ sent[j].get(1, logs[1]["own"]), power(MUL[key.L[j], through(delta, j)], 2**256 - 2)) for j in (1, 2, (v - 2) % 3 + 3)}
    return sent[v][1] ^ times(MUL[key.L[v], through(delta, v)], through(both, v))


play("one pad for all targets", ("target in pads",), last(one_pad))
play("a reflected message", ("target in blinds", "target in pads"), last(lambda v, reply, sent, logs: sent[v][1]))
reshaped = lambda at, change: lambda r, reply, sent, logs: reply.update({j: change(x) for j, x in reply.items()} if r == at else {})
play("an empty reply in round 25", ("length",), reshaped(ROUNDS, lambda e: e[:0]))
play("an empty reply to Verdict", ("length",), last(lambda v, reply, sent, logs: reply[v][None][:0]))
odd = ((5, lambda e: e ^ np.uint8(2)), (27, lambda e: e[:1]), (30, lambda e: np.stack([e, e])))
ends = [[len(run(key, "odd", 4, *SHAPE, drop=drop, move=reshaped(*x))[2]) for x in odd] for drop in ((), ("length",))]
print(f"   a fill bit in round 5, a short reply in 27 and a long one in 30: the runs end in rounds {ends[0]}; {ends[1]} (without length)")
assert ends == [[5, 27, 30], [31] * 3]

print("5. hidden bits that two cheaters guess right: under all rules; with the rule dropped")
K, known, name = 400, [U for U in key.sets if U != C], ("p", 0, 0, 2)
part = {j: inputs(key, j, ("read", False), K, *SHAPE[:2], sets=known) for j in (0, 3, 4, 5)}
secret = {n: x ^ part[0][n] for n, x in inputs(key, 0, ("read", False), K, *SHAPE[:2]).items()}  # the pieces of the hidden set


def first(j, pid, drop, replies, log):  # the messages of one honest signer, less its pads with cheaters
    party, out = signer(key, j, (pid, False), K, *SHAPE, drop=drop, log=log), []
    for r, e in enumerate([None] + replies, 1):
        sent = party.send(e)
        label = (pid, False) if "view in pads" in drop else log["g"]
        out.append(sent ^ (0 if "pads" in drop else key.pad(j, lambda *a: bits(sent.shape, *a), "pad", label, r, peers=C)))
    return out


rate = []
for drop in ((), ("pads",)):
    log = {}
    sent = {j: first(j, "read", drop, [], log)[0] for j in (3, 4, 5)}
    n, votes = log[1].index(name), np.zeros(K)
    mu = {j: key.point(j, lambda *a: bits(sent[3].shape, *a), ("read", False), "mask", 1, sets=known)[n] for j in sent}
    for x, y, m in product((0, 1), repeat=3):
        point = lambda j, wire, guess: wire ^ MUL[guess, key.phi[C, j]]
        fits = [sent[j][n] == MUL[key.L[j], MUL[point(j, part[j]["r", 0, 0, 0], x), point(j, part[j]["r", 0, 0, 1], y)] ^ point(j, mu[j], m)] & 1 for j in sent]
        votes += np.all(fits, axis=0) * (2 * x - 1)
    rate.append(np.mean((votes > 0) == secret["r", 0, 0, 0]))
print(f"   a factor of a product, from single messages: {rate[0]:.2f}; {rate[1]:.2f} (without pads)")
assert abs(rate[0] - 0.5) < 0.08 and rate[1] > 0.65

rate, j, log = [], next(j for j in (3, 4, 5) if MUL[key.L[j], key.phi[C, j]] & 1), {}
true = clear(key, "read", K, *SHAPE)
one = np.array([true[0][p] for p in true[1][1]])
two = one.copy()
two[true[1][1].index(name)] ^= 1
for drop, who in (((), [j]), (("view in pads",), [j]), ((), [3, 4, 5])):
    gap = xor([first(i, "read", drop, [e], log)[1][log[2].index(("p", 0, 0, 3))] for i in who for e in (one, two)])
    rate.append(np.mean(gap ^ xor([MUL[key.L[i], part[i]["r", 0, 0, 2]] & 1 for i in who]) == secret["r", 0, 0, 2]))
print(f"   a name that repeats at one honest signer, with a changed reply: {rate[0]:.2f}; {rate[1]:.2f} (without the view in pads); at all honest signers: {rate[2]:.2f}")
assert abs(rate[0] - 0.5) < 0.08 and rate[1] == rate[2] == 1

rate, SHAPE = [], (SHAPE[0][:1], *SHAPE[1:])
for drop in ((), ("last mask",)):
    out, logs, seen = run(key, "small", 1, *SHAPE, drop=drop)
    factor = ONE[None]
    for L, zeta in logs[1]["coins"]:
        factor = times(factor[:, None], basis(L, zeta)[None]).reshape(-1, 32)
    found = solve([number(times(factor[n], logs[1]["weight"][x, 0])) for n, x in enumerate(logs[1]["row"])], number(seen[-2][1][1]))
    left = [int(x[0]) for x in clear(key, "small", 1, *SHAPE)[1]["left"]]
    rate.append(sum(a == b for a, b in zip(found, left)) if found else 0)
print(f"   the {len(left)} left factors of a pool of one coin, from the last value: {rate[0]}; {rate[1]} (without its mask)")
assert rate[0] < 160 and rate[1] == len(left)
