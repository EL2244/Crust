"""Tests binder.py, and measures its sizes and hash calls."""

import random
from itertools import count
from math import log2
from statistics import mean

import binder as B
from binder import CLOSE, SETS, STEP, hard, hd, open_, soft, ver, vr

R = random.Random(1)
word = lambda: R.randbytes(32)
flip = lambda x: bytes([x[0] ^ 1]) + x[1:]


def cost(run, tags):
    """The result of run, and the calls that it makes under the given tags."""
    B.calls.clear()
    return run(), sum(B.calls[t] for t in tags)


def honest(s, rounds):
    """Runs every algorithm, checks that all accept, and returns the set of call counts."""
    counts = set()
    for _ in range(rounds):
        P, ls, sd, m = word(), word(), word(), word()
        lk, n_soft = cost(lambda: soft(s, P, ls), "sb")
        op, n_open = cost(lambda: open_(s, P, ls, m), "sb")
        witness, n_ver = cost(lambda: ver(s, P, lk, m, op), "b")
        ok, n_vr = cost(lambda: vr(s, P, lk, m, witness), "febsx")
        assert ok
        m2 = word()
        assert ver(s, P, lk, m2, open_(s, P, ls, m2))  # a soft key opens at any message
        (hk, hop, hw), n_hard = cost(lambda: hard(s, P, sd, m), "xb")
        ok, n_hd = cost(lambda: hd(s, P, hk, m, hw), "febsx")
        assert ok and ver(s, P, hk, m, hop)
        assert vr(s, P, hk, m, (*hw[:2], hop))  # a witness of Hd gives one of Vr
        assert len(b"".join(hop)) == len(b"".join(op))
        counts.add((len(b"".join(op)), n_vr, n_hd, n_soft, n_open, n_hard, n_ver))
    return counts


def altered(s):
    """Each entry alters one part of an honest run, and says whether the result is accepted."""
    P, ls, sd, m = word(), word(), word(), word()
    lk, op = soft(s, P, ls), open_(s, P, ls, m)
    c, bits, _ = ver(s, P, lk, m, op)
    hk, hop, _ = hard(s, P, sd, m)
    later = next(d for d in count(c + 1) if B.digits_of(s, B.digest(s, P, m, d)))
    late_digits = B.digits_of(s, B.digest(s, P, m, later))
    late = [B.chain(s, P, ls, j, s.w - 1 - a) for j, a in enumerate(late_digits, 1)]
    assert vr(s, P, lk, m, (later, B.bits_of(late_digits), late))  # Vr leaves the counter free
    renamed = s._replace(w=s.w + 1)  # another set with the same loop
    i = next(j for j in range(s.N - 1) if bits[j : j + 2] == [STEP, CLOSE])
    moved = bits[:i] + [CLOSE, STEP] + bits[i + 2 :]
    return {
        "Ver, other message": ver(s, P, lk, flip(m), op),
        "Ver, other message, hard key": ver(s, P, hk, flip(m), hop),
        "Ver, other label": ver(s, flip(P), lk, m, op),
        "Ver, other key": ver(s, P, flip(lk), m, op),
        "Ver, one value changed": ver(s, P, lk, m, op[:-1] + [flip(op[-1])]),
        "Ver, two values swapped": ver(s, P, lk, m, [op[1], op[0]] + op[2:]),
        "Ver, one value missing": ver(s, P, lk, m, op[:-1]),
        "Ver, one value more": ver(s, P, lk, m, op + [word()]),
        "Ver, one value short": ver(s, P, lk, m, op[:-1] + [op[-1][:31]]),
        "Ver, a later counter": ver(s, P, lk, m, late),
        "Vr, other counter": vr(s, P, lk, m, (c + 1, bits, op)),
        "Vr, a step moved to the next chain": vr(s, P, lk, m, (c, moved, op)),
        "Vr, same key under another set": B.loop_vr(renamed, P, bits, hop)[0] == hk,
        "Hd, other message": hd(s, P, hk, flip(m), (c, bits, sd)),
        "Hd, other seed": hd(s, P, hk, m, (c, bits, flip(sd))),
        "Hd, soft key with its seed": hd(s, P, lk, m, (c, bits, ls)),
    }


def shaped(s, P, m, chains, calls):
    """A counter and bits for the given numbers of chains and calls, ending in a close,
    whose emitted bits leave the digest in the register. A first 0 leaves no trace there."""
    for c in count():
        y = B.digest(s, P, m, c)
        if s.k:
            digits = B.digits_of(s._replace(v=chains, w=calls, N=calls), y)
            if digits:
                return c, B.bits_of(digits)
            continue
        emitted = [int(bit) for bit in B.digest_bits(y)]
        bits = emitted if calls < s.N else [STEP] * (calls - s.N) + emitted + [CLOSE]
        if sum(bits) == chains and bits[-1] == CLOSE:
            return c, bits


def closes(s, P, bits, values):
    """The value of acc after the steps and closes of bits."""
    values, acc = iter(values), bytes(32)
    x = next(values)
    for bit in bits:
        if bit == STEP:
            x = B.H(s, "b", x, P)
        else:
            acc, x = B.H(s, "b", x, acc), next(values, None)
    return acc


def misshapen(s):
    """Witnesses whose key and digest are right, and which break one rule on the loop's shape."""
    P, sd, m = word(), word(), word()
    values = [word() for _ in range(s.v + 1)]
    c, bits = shaped(s, P, m, s.v, s.N - 1)
    out = {"Vr, N - 1 calls": vr(s, P, closes(s, P, bits, values), m, (c, bits, values[: s.v]))}
    c, bits = shaped(s, P, m, s.v - 1, s.N + 1)
    key, y, _, closed, _ = B.loop_hd(s, P, sd, bits)
    assert closed and y == B.digest(s, P, m, c)
    out["Hd, N + 1 steps and closes"] = hd(s, P, key, m, (c, bits, sd))
    # The last call is a step that emits nothing.
    for m in iter(word, None):
        c, bits = shaped(s, P, m, *((s.v - 1, s.N - 1) if s.k else (s.v, s.N)))
        bits = bits + [STEP] if s.k else bits[:-1] + [STEP]
        if bits[-2] == CLOSE:
            break
    key, y, W, _, _ = B.loop_hd(s, P, sd, bits)
    assert y == B.digest(s, P, m, c) and W == B.x_power(s.N)
    out["Hd, last call a step"] = hd(s, P, key, m, (c, bits, sd))
    out["Vr, last call a step"] = vr(s, P, closes(s, P, bits, values), m, (c, bits, values[: s.v - 1]))
    return out


def not_bits():
    """Opens a hard key of set 0 at a second message, with numbers above 1 in place of the bits
    of closes. Such a number also fills the places of the steps before it in its word of Z."""
    s, P = SETS[0], word()
    hk, hop, (_, bits, _) = hard(s, P, word(), word())
    m = word()
    for c in count():
        want, forged = [int(bit) for bit in B.digest_bits(B.digest(s, P, m, c))], list(bits)
        for lane in range(4):
            have, places = 0, range(lane, 256, 4)  # from the top bit of the word down
            goal = int("".join(str(want[j]) for j in places), 2)
            closing = [t for t, j in enumerate(places) if bits[j] == CLOSE]
            # Going up from the lowest close, set each place. A close must not get 0, so where its places
            # need nothing, it also sets the place of the next close, which makes up for it.
            for n in reversed(range(len(closing))):
                low, high = 63 - closing[n], 63 - closing[n - 1] if n else 64
                number = (goal ^ have) >> low & (1 << high - low) - 1 or (1 << high - low if n else 0)
                forged[lane + 4 * closing[n]] = number
                have ^= number << low
            if have != goal or not forged[lane + 4 * closing[0]]:
                break
        else:
            values = hop + [bytes(32)] * (sum(forged) - s.v)
            register = B.Register(s)
            for bit in forged[:-1]:
                register.shift(bit)
            assert register.value() == B.digest(s, P, m, c) and closes(s, P, forged, values) == hk
            return vr(s, P, hk, m, (c, forged, values))


def dominated(top, total):
    """The number of digit vectors with the given sum that nowhere exceed top."""
    ways = [1] + [0] * total
    for a in top:
        ways = [sum(ways[max(0, t - a) : t + 1]) for t in range(total + 1)]
    return ways[total]


def reuse(s, n):
    """Forges on a soft key from n openings. Returns the calls used, and 1 / p_n."""
    P, ls = word(), word()
    lk, best = soft(s, P, ls), [(-1, None)] * s.v
    for m in [word() for _ in range(n)]:
        seen = zip(B.search(s, P, m)[2], open_(s, P, ls, m))
        best = [max(old, new) for old, new in zip(best, seen)]
    B.calls.clear()
    while True:
        m = word()
        digits = B.search(s, P, m)[2]
        if all(a <= top for a, (top, _) in zip(digits, best)):
            break
    used, forged = sum(B.calls.values()), []
    for a, (top, x) in zip(digits, best):
        for _ in range(top - a):
            x = B.H(s, "b", x, P)
        forged.append(x)
    assert ver(s, P, lk, m, forged)
    return used, 2**256 / (dominated([top for top, _ in best], s.N - s.v) - n)


assert all(B.x_power(n) != 1 for n in range(1, 641))
for s in SETS:
    print(f"set {s.k}: v = {s.v}, w = {s.w}, N = {s.N}")
    (counts,) = honest(s, 20)
    print(
        "  opening %d bytes; calls: Vr %d, Hd %d, Soft %d;"
        " without f and the search, Open %d, Hard %d, Ver %d" % counts
    )
    tries = [B.search(s, word(), word())[0] + 1 for _ in range(1000)]
    print(f"  search: mean {mean(tries):.0f} calls over {len(tries)} messages, most {max(tries)}")
    runs = altered(s) | misshapen(s)
    assert not any(runs.values())
    print(f"  altered runs refused: {len(runs)} of {len(runs)}")
    P, seed, m = bytes(range(32)), bytes(range(32, 64)), bytes(range(64, 96))
    print("  soft key", soft(s, P, seed).hex())
    print("  hard key", hard(s, P, seed, m)[0].hex(), "counter", B.search(s, P, m)[0])

assert not not_bits()
print("set 0, second opening of a hard key with numbers in place of bits: refused")
runs = [reuse(SETS[0], 32) for _ in range(60)]
print(
    "set 0, forgery after 32 openings, 60 keys: mean 2^%.1f calls, mean of 1/p_n 2^%.1f"
    % tuple(log2(mean(column)) for column in zip(*runs))
)
