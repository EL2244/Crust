"""What batches that never pass show of carried parts in Yedoma for large groups (proofs/exact-on-large.md, section 2 and Table B), by lies and with no spoil.

Run: python3 exact_large_failed.py        (about two minutes on two cores)
The form in fewer rounds (proofs/exact-large-rounds.md) rounds, sorts and opens digits in the same way. The engine is ideal and runs on values, with the code of lines for 33 corrupt among 100.
Lines and places run on integers, which the first checks compare with the circuits of _exact_large.py. Of the holders only the record of parts runs: Join locks the named parts, and fail drops them.
Each batch names one K and one F for the first of two attempts at a position, whose stock has 123 lines for digits. The coordinator sees only what a batch opens. The move in one batch:
1. x is moved by a chosen shift at each place, through the private replies to D'. The flags then mark the places at which x plus the shift is near.
2. After two folds, as from 50 holders on, a digit with the top 0 is never 3, 4 or 5. About seven lines of a stock have this top, and false replies to the tops make about five of them serve chosen slots of the first attempt.
   After one fold, as among 25 or 34, no value is ruled out in this way, and the move does not serve.
3. Each opened sum of place and digit rules out three values of its part of the place (for h, if digit 5 is 0). Batches on one shift go on until one list of places is left.
A sweep over shifts and a search inside each window give x at 1,290 places, and so the nonce. One release on it then gives s1 and a forgery.
The move reads true values only to pick a nonce and a message on which the standard's pass signs. This stands for luck: about one pass in five signs, and a run that fails erases F.
Place 0 looks like an empty slot, so it keeps one shift, and the move fails if x is near there, for one nonce in 511.
"""
import sys
from multiprocessing import Pool

from _exact_large import *
from _large_rings import echelon

W, LOW, SLOTS, STOCK = 16385, -8193, 14, 123      # the near values of x are LOW to LOW + W - 1
g = Maker((100, 33), 1)
(CAPS, LATE), FAN = sorting("w")["caps"], RAW["w"][3]
window = lambda k: (LOW - k * W) % Q      # the shift under which x is near if it lies in window k
def folds(V): T = (g.E.astype(float) @ V).astype(np.int64); T = (T & 1023) + 3 * (T >> 10); return (T & 1023) + 3 * (T >> 10) + 3 & 1023
def places(x, shift):
    """The place of each slot. No question of the move passes a cap of the tree."""
    near, size = (x + shift - LOW) % Q < W, 8
    for cap, fan in zip(CAPS, FAN): assert near.reshape(-1, size).sum(1).max() <= cap; size *= fan
    assert all(near[:1536 // FAN[-1] * (i + 1)].sum() <= cap for i, cap in enumerate(LATE))
    return np.r_[np.nonzero(near)[0], np.zeros(26, np.int64)][:26]


class Refused(Exception):
    """A holder refuses the batch, or the move finds no list of places."""


class Group:
    """The record of the honest holders and the engine. frees names the kinds of parts that fail sets free in place of the drop."""
    def __init__(s, seed, frees):
        s.rng, s.frees, s.count, s.stock, s.asked = np.random.default_rng(seed), frees, 0, [], None
        while True:
            s.y = s.rng.integers(-G1 + 1, G1 + 1, (5, 256)); s.msg = next((m for m in (b"%d" % i for i in range(20)) if g.stock(s.y, m).sig), None)
            if s.msg: break
        s.state = dict(K="free", F="free")
    def join(s):
        if "F" not in s.state and "K" in s.state: s.y[3:], s.state["F"], s.asked = s.rng.integers(-G1 + 1, G1 + 1, (2, 256)), "free", None      # a new F, from a batch that passed
        if [s.state.get(x) for x in "KF"] != ["free"] * 2: raise Refused("not held")
        s.state = dict(K="locked", F="locked")
    def batch(s, shift, tops):
        """tops gives, for the true tops, the lines that get a reply other than 0. Out come, for each slot with both digits, the opened sums and digit 5 for h. Then the check fails."""
        s.join(); s.count += 1
        if s.asked is None or s.asked[0] is not shift: s.asked = shift, places(((Q - 1) // 2 - 16 * g.mv(s.y)).ravel(), shift)
        if not s.stock: s.stock = list(folds(s.rng.integers(0, p, (g.E.shape[1], 2000)))[:96].T.reshape(1000, 192)[:, :STOCK])
        fold = s.stock.pop(); V = fold[tops(fold >> 6)][:52]; place = s.asked[1]; two = V[1::2]; one = V[0::2][:len(two)]
        s.state = dict.fromkeys(s.frees, "free")
        return (place[:len(one)] & 63) ^ (one & 63), (place[:len(two)] >> 6) ^ (two & 31), two >> 5 & 1
    def release(s): s.join(); o = g.stock(s.y, s.msg); return o.z, sample_in_ball(o.sig[:48])


def fits(left, right, tested):
    """The rising lists of tested places, then empty slots, that are not ruled out: their number up to 2, and for each slot the places that it may hold and whether it may be empty."""
    ok = left[:, tested & 63] & right[:, tested >> 6]; rest = np.r_[np.cumprod((left[:, 0] & right[:, 0])[::-1])[::-1], 1]; up = [ok[0] * 1]
    for j in range(1, SLOTS): up.append(ok[j] * np.minimum(np.cumsum(up[-1]) - up[-1], 2))
    ends, may, later = [int(rest[0])] + [int(x.sum() * rest[j + 1]) for j, x in enumerate(up)], [], np.zeros(len(tested), bool)
    for j in range(SLOTS - 1, -1, -1): here = ok[j] & (later | bool(rest[j + 1])); may.append(tested[here & (up[j] > 0)]); later = np.cumsum(here[::-1])[::-1] - here > 0
    return min(sum(ends), 2), may[::-1], np.cumsum(ends)[:SLOTS] > 0


def ask(s, shift, tested, lies=True):
    """The places among those tested at which x plus the shift is near, or None if no list fits."""
    left, right = np.ones((SLOTS, 64), bool), np.ones((SLOTS, 32), bool)
    while True:
        ways, may, empty = fits(left, right, tested)
        if ways < 2: return np.concatenate(may) if ways else None
        want = [2 * j + u for j in range(SLOTS) for u, v in enumerate((may[j] & 63, may[j] >> 6)) if len(set(v.tolist()) | ({0} if empty[j] else set())) > 1]
        for _ in range(4):
            served = []
            def tops(true):
                told, kept, last = np.zeros(STOCK, bool), 0, -1
                for t in np.nonzero((true == 0) == lies)[0]:
                    if len(served) == min(len(want), STOCK if lies else 7): break
                    gap = want[len(served)] - kept
                    if gap < t - last: told[(last + 1 + np.nonzero(true[last + 1:t] > -lies)[0])[:gap]] = told[t] = True; kept = told.sum(); last = t; served.append(kept - 1)
                told[last + 1:] = True if lies else true[last + 1:] > 0
                return told
            one, two, five = s.batch(shift, tops)
            for d in (d for d in served if d < 2 * min(SLOTS, len(two))):
                if d % 2 == 0: left[d // 2, one[d // 2] ^ np.array([3, 4, 5])] = False
                elif not five[d // 2]: right[d // 2, two[d // 2] ^ np.array([3, 4, 5])] = False


def nonce(s, lies=True):
    box, zero, k, misses = {}, 300, 0, 0
    while len(box) < 1300:      # the sweep
        shift = np.full(1536, window(k)); shift[0] = window(zero); on = ask(s, shift, np.arange(1, 1536), lies)
        if on is None:
            misses += 1
            if misses == 3: raise Refused("no list fits")
            continue
        box |= {int(i): (k * W, k * W + W) for i in on}; k += 1
    swept, far = s.count, np.full(1536, window(0)); far[0] = window(zero)
    for i, (lo, hi) in box.items(): far[i] = window(lo // W + 2)
    while sum(hi - lo == 1 for lo, hi in box.values()) < 1290:      # about three places of a question are near, and after the first six each new one differs from the others in both digits
        tested, hs, ls = [], {0}, {0}
        for i in sorted((i for i, (lo, hi) in box.items() if hi - lo > 1), key=lambda i: box[i][0] - box[i][1]):
            if not tested or i >> 6 not in hs and i & 63 not in ls or len(tested) < 6: tested.append(i); hs.add(i >> 6); ls.add(i & 63)
        tested = np.array(sorted(tested)); cut = {i: lo + max(1, int((hi - lo) * min(0.5, 3 / len(tested)))) for i in tested.tolist() for lo, hi in [box[i]]}
        shift = far.copy(); shift[tested] = [(LOW + W - m) % Q for m in cut.values()]; on = set(ask(s, shift, tested).tolist())
        for i, m in cut.items(): box[i] = (box[i][0], m) if i in on else (m, box[i][1])
    x = {i: lo for i, (lo, hi) in box.items() if hi - lo == 1}; a = intt(g.A); ext = np.concatenate([-a, a], -1)
    rows = np.array([ext[i >> 8][:, 256 + i % 256 - np.arange(256)].ravel() for i in x])
    return centre(echelon(np.c_[rows, ((Q - 1) // 2 - np.array(list(x.values()))) * pow(16, -1, Q) % Q], Q, range(1280))[0][:1280, 1280]).reshape(5, 256), swept


def play(seed, frees, lies=True):
    """Gives whether s1 is the true one and signs for the stock verifier, the number of batches, and those of the sweep or the reason of a stop."""
    s = Group(seed, frees)
    try: y, swept = nonce(s, lies); z, c = s.release()
    except Refused as e: return False, s.count, e.args[0]
    s1 = centre(intt(ntt(z - y) * np.array([pow(int(v), -1, Q) for v in ntt(c)]) % Q)); thief = Box(**vars(g) | dict(s1=s1, s2=centre((g.t1 << 13) + g.t0 - g.mv(s1))))
    if (s1 != g.s1).any(): return False, s.count, swept
    sig = next(o.sig for o in (Maker.stock(thief, s.rng.integers(-G1 + 1, G1 + 1, (5, 256)), b"not approved") for _ in range(99)) if o.sig)
    return g.verify(sig, b"not approved"), s.count, swept


if __name__ == "__main__":
    done = []
    def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
    rng = np.random.default_rng(2); V = rng.integers(0, p, (g.E.shape[1], 400)); c = X.Circuit(400)
    on_bits = np.array([number(c, g.folded(c, T, hi)[0], 400) for T, hi, _ in X.lines(c, g.code, [wires(v, 10) for v in V], 1023)]); low = on_bits[on_bits < 64]
    check(f"the folds on integers are those of the circuit on {on_bits.size:,} lines; {len(low):,} have the top 0, and these take all values under 64 but 3, 4 and 5", (on_bits == folds(V)).all() and set(low.tolist()) == set(range(64)) - {3, 4, 5})
    x = rng.integers(0, Q, (6, 1536)); x[3:, ::97] = (LOW + rng.integers(-2, W + 2, (3, 16))) % Q; x[5, [7, 8, 9, 10]] = np.array([LOW - 1, LOW, LOW + W - 1, LOW + W]) % Q
    near, pay = (t.reshape(6, 1536) for t in g.lines(x.ravel(), Q, lambda c, T, hi: (lambda w1, near, pay: ([near], pay))(*X.rounding(c, T))))
    check("the places on integers are those of rounding and sorting on bits, on six vectors with %s near values" % ", ".join(str(n) for n in near.sum(1)), all((S.place == places(v, 0)).all() for S, v in zip(g.slots("w", near, pay), x)))
    with Pool(2) as pool: runs = pool.starmap(play, [(1, "KF"), (2, "KF")])
    check("[fail drops the parts] %s failed batches (%s in the sweep) give the nonce, and one release on it gives s1 and a forgery" % tuple(" and ".join(f"{r[i]:,}" for r in runs) for i in (1, 2)), all(r[0] for r in runs))
    check("  under the rule the second batch is refused", play(1, "") == (False, 1, "not held"))
    r = play(1, "KF", False); check(f"  if only digits whose true top is not 0 serve, the move stops after {r[1]:,} batches, since no list of places fits", r[::2] == (False, "no list fits"))
    r = play(1, "K"); check(f"  if fail frees K and drops F, each batch has a new F, and the move stops after {r[1]:,} batches for the same reason", r[::2] == (False, "no list fits"))
    print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
