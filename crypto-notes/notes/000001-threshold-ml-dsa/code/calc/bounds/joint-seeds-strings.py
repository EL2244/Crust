"""Choice bits of a pair when string OTs run both ways (proofs/lower-bounds/joint-seeds.md, section 4, first remark).

Run: python3 joint-seeds-strings.py

Parties i and j draw vectors a and c of n numbers of b bits, and the nonce is y = a + c modulo 2^b. Shares modulo q of the carries
out of a + c give additive shares of y. Read the bits from the top. Where a and c agree the carry is that bit of a, and where they
differ it is the carry of the next level. The parties hold XOR shares of a xor c, and shares modulo q of the bits of a.
  Down. Level k has s_k slots, with s_0 = n. Each party chooses by its shares of the s_k top bits in a table of the other. Its entry
    holds the other's shares of the undecided items, moved into s_(k+1) slots and masked afresh, or a flag if they do not fit.
  Up. A second entry at the same choice holds the other's share of each carry, from this level or the next, masked afresh.
  After a flag both parties output 0.
One choice among 2^s entries takes s string OTs: string v of OT t holds a pad for each entry whose place has bit t equal to v, and
the tables go in the clear under the sum of s pads for each entry. So one set of OTs serves both tables, each string holds 2^(s-1)
pads, and the count is the sum of the s_k for each party. OTs are ideal and parties follow the protocol. Each entry but the flag
lies under a fresh mask of its sender, so with a chance delta of a flag H(y | view) = (1 - delta)(n b + log2(1 - delta)).
The script computes an entry from the sender's values and the receiver's choice alone.
"""
import math
import sys

import numpy as np
from scipy.stats import binom

from _joint_seeds import N, Q, pair

B = 20


def deficit(n, b, delta):
    return n * b - (1 - delta) * (n * b + math.log2(1 - delta))


def slots(n, b, target):
    """Slots for a deficit under target, by the sum of the binomial tails: each step adds the slot that lowers it most."""
    s, level = [n] + [n >> k for k in range(1, b)], np.arange(1, b)
    tails = lambda extra: binom.sf(np.array(s[1:]) + extra, n, 0.5 ** level)
    while tails(0).sum() >= 1 or deficit(n, b, tails(0).sum()) > target:
        s[1 + int(np.argmax(tails(0) - tails(1)))] += 1
    return s


def flag_chance(s):
    """The exact chance of a flag: each undecided item stays so with chance one half."""
    mass, lost = np.zeros(s[0] + 1), 0.0
    mass[-1] = 1
    for cap in s[1:]:
        mass = mass @ binom.pmf(np.arange(len(mass))[None, :], np.arange(len(mass))[:, None], 0.5)
        lost, mass = lost + mass[cap + 1:].sum(), mass[:cap + 1]
    return lost


def down(bits, shares, choice, cap, mask_bits, mask_shares, q):
    open_ = bits[:, :, 0] ^ choice
    order = np.argsort(1 - open_, axis=1, kind="stable")[:, :cap, None]
    live = np.take_along_axis(open_[:, :, None], order, 1)
    move = lambda v: np.take_along_axis(v[:, :, 1:], order, 1) * live
    return move(bits) ^ mask_bits, (move(shares) - mask_shares) % q, open_.sum(1) > cap


def up(bits, shares, choice, lower, mask, q):
    open_ = bits[:, :, 0] ^ choice
    lower = np.pad(lower, ((0, 0), (0, 1)))  # below the last level the carry is 0
    place = np.clip(np.cumsum(open_, 1) - 1, 0, lower.shape[1] - 1)
    return (np.where(open_, np.take_along_axis(lower, place, 1), shares[:, :, 0]) - mask) % q


def route(inputs, b, s, q, coins, fault=None):
    """Runs side by side. Gives the shares of the carries, the entries that each party got, the flags and the choice bits of each."""
    split = lambda x: np.stack([x >> (b - 1 - k) & 1 for k in range(b)], 2)
    bits, runs = [split(x) for x in inputs], len(inputs[0])
    shares = [bits[0].copy(), np.zeros_like(bits[1])]
    kept, got, flag, chosen = [], ([], []), np.zeros(runs, bool), [0, 0]
    for k in range(b):
        kept.append((bits, shares))
        chosen = [chosen[p] + bits[p].shape[1] for p in (0, 1)]
        if k + 1 < b:
            masks = [(coins[p](2, (s[k + 1], b - k - 1)), coins[p](q, (s[k + 1], b - k - 1))) for p in (0, 1)]
            entry = [down(bits[1 - p], shares[1 - p], bits[p][:, :, 0], s[k + 1], *masks[1 - p], q) for p in (0, 1)]
            assert (entry[0][2] == entry[1][2]).all()
            flag |= entry[0][2]
            bits = [masks[p][0] ^ entry[p][0] for p in (0, 1)]
            shares = [(masks[p][1] + entry[p][1]) % q for p in (0, 1)]
            for p in (0, 1):
                got[p].extend([(entry[p][0], 2), (entry[p][1], q)])
    carry = [np.zeros((runs, 0), int)] * 2
    for k in reversed(range(b)):
        bits, shares = kept[k]
        masks = [coins[p](q, (s[k],)) for p in (0, 1)]
        if fault == "mask" and k == 0:
            masks[0][:, 0] = masks[1][:, 0] = 0
        entry = [up(bits[1 - p], shares[1 - p], bits[p][:, :, 0] ^ (fault == "choice" and k == 0), carry[1 - p], masks[1 - p], q) for p in (0, 1)]
        carry = [(masks[p] + entry[p]) % q for p in (0, 1)]
        for p in (0, 1):
            got[p].append((entry[p], q))
    return carry, got, flag, chosen


def full_size(s, runs, seed, fault=None):
    """Right runs, wrong runs, flags and choice bits at n = 1280, b = 20."""
    rng, counts = np.random.default_rng(seed), np.zeros(3, int)
    for _ in range(runs // 50):
        draw = lambda m, shape: rng.integers(0, m, (50, *shape))
        a, c = draw(2 ** B, (N,)), draw(2 ** B, (N,))
        carry, _, flag, chosen = route((a, c), B, s, Q, (draw, draw), fault)
        right = (((a - 2 ** B * carry[0]) + (c - 2 ** B * carry[1])) % Q == (a + c) % 2 ** B).all(1)
        counts += [(right & ~flag).sum(), (~right & ~flag).sum(), flag.sum()]
    return *counts, chosen


def digits(index):
    """Masks read as the digits of index, so that a range of indices runs through all masks."""
    state = [index.copy()]

    def draw(m, shape):
        out = np.empty((len(index), math.prod(shape)), int)
        for t in range(out.shape[1]):
            state[0], out[:, t] = np.divmod(state[0], m)
        return out.reshape(len(index), *shape)
    return draw


def hidden(q, side, own_masks, fault=None):
    """The least and the largest H(y | view) at n = 2, b = 2, slots 2 and 1, over all own inputs, each with the listed own masks.
    The other party's input and masks take all values."""
    masks, found = 2 * q ** 4, []
    for own in range(16):
        mine, other, theirs = (x.ravel() for x in np.meshgrid(own_masks, np.arange(16), np.arange(masks), indexing="ij"))
        x, z = np.tile([own % 4, own // 4], (len(mine), 1)), np.stack([other % 4, other // 4], 1)
        turn = lambda u, v: (u, v) if side == 0 else (v, u)
        carry, got, flag, _ = route(turn(x, z), 2, [2, 1], q, turn(digits(mine), digits(theirs)), fault)
        assert ((carry[0] + carry[1]) % q == (x + z) // 4)[~flag].all()
        view = np.zeros(len(mine), np.int64)
        for entry, m in got[side]:
            for column in entry.reshape(len(mine), -1).T:
                view = view * m + column
        view = mine * (masks + 1) + np.where(flag, masks, view)
        y = np.where(flag, 0, (x + z) % 4 @ [1, 4])
        pairs, count = np.unique(view * 16 + y, return_counts=True)
        _, back = np.unique(pairs // 16, return_inverse=True)
        term = count * np.log2(np.bincount(back, count)[back] / count) / (16 * masks)
        found.extend(np.bincount(np.searchsorted(own_masks, pairs // 16 // (masks + 1)), term))
    return min(found), max(found)


checks = []
print("bits per coordinate at n = 1280, b = 20; bounds rounded down, the routing rounded up")
for target in (10, 1, 0.1):
    s = slots(N, B, target)
    reached, both = deficit(N, B, flag_chance(s)), 2 * (N - target - N * math.log2(1 + 2.0 ** -B))
    print(f"deficit {target}: one way {math.floor(10 * pair(target) / N) / 10}, both ways {math.floor(1000 * both / N) / 1000}; the routing takes {sum(s)} choice bits each way,",
          f"{math.ceil(200 * sum(s) / N) / 100} in all, at deficit {reached:.3f}")
    checks.append(reached <= target and both <= 2 * sum(s) < pair(target))
print("slots at deficit 0.1:", *s)

right, wrong, flags, chosen = full_size(s, 200, 1)
print(f"200 runs on these slots: {right} right, {wrong} wrong, {flags} flags; choice bits {chosen[0]} and {chosen[1]}")
control = full_size(s, 200, 1, "choice")
print(f"  control, the top level reads the other choice: {control[0]} right, {control[1]} wrong")
tight = slots(N, B, 0.5 * N * B)
sample, chance = full_size(tight, 1000, 2), flag_chance(tight)
error = math.sqrt(chance * (1 - chance) / 1000)
print(f"1000 runs on {sum(tight)} slots: {sample[2]} flags, {sample[1]} wrong; the exact chance of a flag is {chance:.3f}, standard error {error:.3f}")
fewer = flag_chance([N, tight[1] - 8] + tight[2:])
print(f"  control, eight slots less at the first level: chance {fewer:.3f}")
checks += [right == 200 and chosen == [sum(s)] * 2, control[0] == 0, sample[1] == 0 and abs(sample[2] / 1000 - chance) < 3 * error < abs(sample[2] / 1000 - fewer)]

ideal = 4 - deficit(2, 2, flag_chance([2, 1]))
print(f"H(y | view) at n = 2, b = 2, least and largest over own inputs and masks, against {ideal:.4f} by the formula")
for q, own, name in ((3, np.arange(162), "q = 3, all masks of both"), (7, np.sort(np.random.default_rng(3).choice(4802, 12, replace=False)), "q = 7, 12 draws of own masks")):
    for fault in (None, "mask"):
        found = [hidden(q, side, own, fault) for side in (0, 1)]
        print(f"  {'control, one mask left out, ' if fault else ''}{name}:", "; ".join(f"party {'ij'[p]} {a:.4f}, {b:.4f}" for p, (a, b) in enumerate(found)))
        checks.append(all(b < ideal - 0.1 if fault else abs(a - ideal) + abs(b - ideal) < 1e-9 for a, b in found))
print("checks:", "all hold" if all(checks) else f"FAILED {checks}")
sys.exit(0 if all(checks) else 1)
