"""What batches that never pass show of a carried K (proofs/yedoma.md, Tables B and C), by lies and with no spoil, at full size among three holders.

Run: python3 exact_seeds_failed.py              (about four minutes on three cores)
     python3 exact_seeds_failed.py --whole      plays the form on a close to its end (up to an hour)
The holders are those of _exact_seeds_party.py, and take the request, the reply to D' and the Verdict. Holder 1 and the coordinator cheat. The engine is ideal and runs on values, and lines run on integers
(_exact_seeds_values.py). lied() applies the other replies and hands out only what a batch opens. Each batch names K for the first of 16 attempts. The move in one batch:
1. All tops of nonces get the reply 0. New parts stay short and hold zeros (specs/yedoma.md, section 5, step 3), so x of the first attempt reads K alone.
2. x is moved by a chosen shift at each place, through the reply to D' or, if leaders open no D', through the input of holder 1 as the leader of K. The flags then mark the places at which x plus the shift is near.
3. A digit is the sum of two numbers, of which holder 1 knows one. If this one is 3 or more, the fold is never 3, 4 or 5. Digits with the top 0 get a false top and serve the slots of the first attempt.
4. Each opened sum of place and digit rules out three values of its part of the place (for h, if digit 5 is 0). About a hundred batches on one shift give the flagged places.
A sweep over shifts and a search inside each window give x at 768 places, and so K. A release on K then gives three polynomials of s1. The move reads true values only to pick K and the attempt and message of this release.
With the drop at fail left out, batches fail in a row. With the lock left out, they stay open side by side. With the rule on a close left out, each needs a batch that passes and a run before it, and the first command plays this form up to 30 places of x.
"""
import sys
from multiprocessing import Pool

from _exact_seeds_plays import *

W, LOW, AT = 16385, -8193, np.arange(1536)      # the near values of x are LOW to LOW + W - 1


@lru_cache(None)
def on_bits(flags):
    """The places that the circuit gives. At an overflow the model on integers has zeros, and the circuit has other values."""
    lay = layout(1536, 26); _, slots = X.sort(X.Circuit(1), [(x, 0) for x in flags], [[X.ZERO]] * 1536, 26, 8, list(lay["fan"]), list(lay["caps"]), list(lay["late"]))
    return np.array([sum((x[0] == 1) << i for i, x in enumerate(bits)) for _, bits, _ in slots])
def lied(b, shift, tops):
    """The engine. tops(true, own, before) is the reply to the tops of digits, where own is the number that holder 1 knows. Gives, for the slots of w in the first attempt, both opened sums and digit 5 of the second digit."""
    w, pr = b.w, b.pr; lay, atts, F, key = pr["parts"], pr["attempts"], form(pr["codes"]["x"]), w.vault[pr["key"]]; K = w.vault[pr["wires"][atts[0][0]]]; leads = pr["dealers"][0] in w.bad
    if not hasattr(K, "x"): K.x = ((Q - 1) // 2 - 16 * key.mv(w.nonce([K]))).ravel() % Q; K.led = None if pr["opens"] else (-16 * key.mv(w.nonce([Box(y=K.xi[1], at=K.at)]))).ravel() % Q
    told = np.zeros(1536 * len(atts) * pr["opens"], np.int64)
    if pr["opens"]: r = w.lines(pr, "x", 1536, "rounding"); told[:1536] = (K.x - r.at + shift) % Q
    got = w.same([h.reply(name=pr["rid"], values=told) for h in b.hs]); assert pr["opens"] or leads
    V = numbers(F, 23, r.xi, got["D"][:1536]) if pr["opens"] else np.array([(K.led + shift) % Q, (K.x - K.led) % Q]); V[-1] += got["plus"]
    pay = rounding(total(F, 23, V), top(pr["codes"]["x"], 23), got["steps"])[1]; place = sort(pay, lay["w"]).place
    if pay.flag[1:].any() and not place.any(): place = on_bits(tuple(pay.flag.tolist()))
    before = 2 * sum(lay[k]["J"] for k in pr["new"]); n = before + 52 * len(atts); d = w.lines(pr, "p", -(-p * (n + math.isqrt(n) + 2) // 960), "digit")
    V = numbers(d.F, 10, d.xi, 0 * d.at); fold = fold_p(total(d.F, 10, V), 10); two = fold[np.nonzero(tops(fold >> 6, V[0 if leads else 1], before))[0][before:before + 52]]; j = len(two) // 2
    return (place[:j] & 63) ^ (two[:2 * j:2] & 63), (place[:j] >> 6) ^ (two[1:2 * j:2] & 31), two[1:2 * j:2] >> 5 & 1


def fits(left, right, tested):
    """The rising lists of tested places, then empty slots, that the sums have not ruled out: their number up to 2, the least length (0 if there is none), and all places in them."""
    ok = left[:, tested & 63] & right[:, tested >> 6]; rest = np.r_[np.cumprod((left[:, 0] & right[:, 0])[::-1])[::-1], 1]; up, ways = [ok[0] * 1], int(rest[0])
    for j in range(1, 26): up.append(ok[j] * np.minimum(np.cumsum(up[-1]) - up[-1], 2))
    ends = [int(x.sum() * rest[j + 1]) for j, x in enumerate(up)]; on, later = np.zeros(len(tested), bool), np.zeros(len(tested), bool)
    for j in range(25, -1, -1): here = ok[j] & (later | bool(rest[j + 1])); on |= here & (up[j] > 0); later = np.cumsum(here[::-1])[::-1] - here > 0
    return min(ways + sum(ends), 2), 0 if ways else 1 + next((j for j, x in enumerate(ends) if x), -1), tested[on]


class Reader:
    """The coordinator. before() runs ahead of each batch, and what it gives is closed between the openings and the Verdict. With stay no Verdict is sent."""
    def __init__(r, w, K, before=lambda: None, stay=False): r.w, r.K, r.before, r.stay, r.count = w, K, before, stay, 0
    def ask(r, shift, tested, rounds=None):
        left, right = np.ones((26, 64), bool), np.ones((26, 32), bool)
        for i in range(rounds or 2000):
            run = r.before(); b = Batch(r.w, r.w.order(16, K=[r.K], gates=0, turn=i % 3 * r.w.P["opens"]))
            if not b.pr: raise Refused("the batch is refused")
            one, two, five = lied(b, shift, lambda true, own, before: np.r_[np.ones(before, int), ((true == 0) & (own >= 3))[before:]]); j = np.arange(len(one))
            for m in (3, 4, 5): left[j, one ^ m] = False; right[j[five == 0], (two ^ m)[five == 0]] = False
            run and run.end(); r.stay or [h.reply(name=b.pr["rid"], values=None) for h in b.hs]; r.count += 1
            if not rounds and i % 4 == 3 and i > 30 and fits(left, right, tested)[0] <= 1: break
        return fits(left, right, tested)
    def sweep(r, want, rounds=90):
        """Windows in turn, at all places. Gives for each place the windows in which it may lie, and a shift at which it is not near."""
        may, far, found, k = {}, np.full(1536, -1), 0, 0
        while found < want:
            shift = (LOW - k * W) % Q; _, least, on = r.ask(shift, AT, rounds); found += least
            for i in on[on > 0]: may.setdefault(int(i), []).append((k * W, (k + 1) * W))
            free = far < 0; free[on] = False; far[free] = shift; k += 1
        return may, far
    def narrow(r, may, far, want):
        """Tests windows whole until a place is sure, and then the first quarter of what is left. Places of one question differ in high bits, and about 16 are near."""
        sure, most = {}, 16
        while sum(hi - lo == 1 for lo, hi in sure.values()) < want:
            todo = [(i, x[0][1], 0.4) for i, x in may.items()] + sorted(((i, lo + max(1, (hi - lo) // 4), max(1, (hi - lo) // 4) / (hi - lo)) for i, (lo, hi) in sure.items() if hi - lo > 1), key=lambda t: sure[t[0]][0] - sure[t[0]][1])
            if not todo: raise Refused("too few places")
            cut, seen, load = {}, set(), 0
            for i, m, chance in todo:
                if (i >> 7, i >> 3 & 7) not in seen and load < most: seen.add((i >> 7, i >> 3 & 7)); cut[i] = m; load += chance
            tested = np.array(sorted(cut)); shift = far.copy(); shift[tested] = [(LOW + W - cut[i]) % Q for i in tested]; ways, _, on = r.ask(shift, tested); on = set(on.tolist())
            if ways != 1: most = 8; continue      # no list fits at an overflow
            most = 16
            for i, m in cut.items():
                if i in sure: sure[i] = (sure[i][0], m) if i in on else (m, sure[i][1])
                elif i in on: sure[i] = may.pop(i)[0]
                elif len(may[i]) > 1: may[i].pop(0)
                else: del may[i]
        return {i: lo % Q for i, (lo, hi) in sure.items() if hi - lo == 1}
    def nonce(r):
        may, far = r.sweep(790); swept = r.count; x = r.narrow(may, far, 770); a = intt(r.w.keys[r.w.kid].A)[:, :3]; ext = np.concatenate([-a, a], -1)
        rows = np.array([ext[i >> 8][:, 256 + i % 256 - np.arange(256)].ravel() for i in x]); y = solved(rows, ((Q - 1) // 2 - np.array(list(x.values()))) * pow(16, -1, Q) % Q, Q)
        return centre(y), swept


def whole(drop, seed, stay):
    """With stay the leaders open no D', and holder 1 leads K."""
    w = World(Net(seed, drop), opens=not stay); return released(Reader(w, free_K(w, turn=0), stay=stay))
def released(r):
    """Batches on one K, then a release on it."""
    w, K = r.w, r.K
    try: y, swept = r.nonce()
    except Refused: return False, r.count, 0
    for _ in range(60):
        e = w.batch(1, K=[K], turn=0)
        if w.find(e.attempts[0], ("sign",)): return on_shown_K(w, {K: Box(y=y)}, K, e), r.count, swept
    return False, r.count, swept


def held_open(drop, seed, end=False):
    """Before each failed batch, a batch that passes takes K into a run on two attempts. A false mark closes the attempt on K, and the run stays open. Its close comes while the failing batch holds K."""
    w = World(Net(seed, drop)); K = free_K(w); true = ((Q - 1) // 2 - 16 * w.keys[w.kid].mv(w.nonce([w.vault[w.h[2].items[K]["wires"]]]))).ravel() % Q
    def lie(told, r): hush(told, r); told.update({k: v + (np.arange(len(v)) == 0) for k, v in told.items() if k[:2] == ("mark", r.atts[0])})
    def before():
        live = {x["wires"] for h in w.h.values() for x in h.items.values()} | {w.keys[w.kid].share}; w.vault, w.true, w.board = {k: w.vault[k] for k in live}, {}, {}      # the engine forgets what no holder holds
        e = w.batch(2, K=[K], gates=1)
        while e and len(e.attempts) < 2: e = w.batch(2, K=[K], gates=1)
        if not e: raise Refused("the batch is refused")
        return Run(w, e.attempts, e.gates, lie=lie).go(4)
    r = Reader(w, K, before)
    if end: return released(r)
    try: x = r.narrow(*r.sweep(33), 30)
    except Refused: return False, r.count, 0
    return all(true[i] == v for i, v in x.items()), r.count, len(x)


if __name__ == "__main__":
    done = []
    def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
    fail, lock, close = "fail drops", "lock at Join", "close acts on its own locks"
    if "--whole" in sys.argv:
        good, count, swept = held_open([close], 3, True); check(f"[{close}] {count} failed batches ({swept} in the sweep), each after a run of its own, give K, and a release on it gives three polynomials of s1", good); sys.exit(not good)
    with Pool(3) as pool:
        one, two, three = pool.apply_async(whole, ([fail], 1, False)), pool.apply_async(whole, ([lock], 2, True)), pool.apply_async(held_open, ([close], 3))
        stops = lambda *x: all(y[:2] == (False, 1) for y in x); gain = "give K, and a release on it gives three polynomials of s1"
        good, count, swept = one.get(); check(f"[{fail}] {count} failed batches ({swept} in the sweep) {gain}; under all rules the second batch is refused", good and stops(whole([], 1, False)))
        good, count, swept = two.get(); check(f"[{lock}] {count} open batches ({swept} in the sweep) {gain}; under all rules, and with the drop at fail left out, the second batch is refused", good and stops(whole([], 2, True), whole([fail], 2, True)))
        good, count, places = three.get(); check(f"[{close}] {count} failed batches, each after a run of its own, give x at {places} places; under all rules the second round is refused", good and places >= 30 and stops(held_open([], 3)))
    print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
