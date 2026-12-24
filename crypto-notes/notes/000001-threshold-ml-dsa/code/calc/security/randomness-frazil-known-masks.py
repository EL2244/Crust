"""Frazil in three rounds with known masks of kits and no known nonce (security/randomness-seeds.md, the row on e_o).

Run:  python3 randomness-frazil-known-masks.py   (about a minute on four cores)

The play is granted what copies in a batch of kits show: each mask modulo P/4, within half a step of u. Then each masked value shows <c, u> modulo 2^15, beside a term in Gamma.
The coordinator lists 16 attempts, has all of them masked at once, opens them up to the first pass and shows it. This frees the attempts behind the pass, which move up in the next list.
A released response gives a noisy estimate of its nonce, so each value that was masked on this nonce is a noisy linear equation on the key. Least squares gives s2, and t gives s1.
Values at full size for 5 of 5 beside two cheaters, by _frazil_values.py, with the marks of lists. Batches, messages and hashes are ideal. In the control the masks are hidden.
"""
from _frazil_values import *

bad, KEY, C = [], Key(np.random.default_rng(85)), Consts(3, 2, 3, 5, 10)
WIDTH, CHUNK = 2816 + 128 + 1, 512


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


@njit
def lists(s, count, known, key, tab, coin, test, sizes, dev, rows, right):
    """Runs this many lists from a new stock, and writes one equation for each value on a released nonce. Gives the releases and the equations."""
    level, G, primes, inv, last, low, k0 = test
    x, name, seen = np.zeros((16, 2816), np.int16), np.arange(16), np.zeros(16, np.int64)
    at, sign, auto, value = np.zeros((16, 16, 49), np.int64), np.zeros((16, 16, 49), np.int32), np.zeros((16, 16, 128), np.int64), np.zeros((16, 16))
    nu, e, guess, wide, slot = np.zeros(2816, np.int16), np.zeros(2816), np.zeros(2816), np.zeros((11, 768)), np.arange(16)
    made, passes, n = 16, 0, 0
    for i in range(16):
        nonce(s, tab[0], tab[1], x[i])
    for _ in range(count):
        hit = 16
        for i in range(16):
            a = slot[i]
            k = seen[a]
            admitted(s, at[a, k], sign[a, k], auto[a, k])
            turn(at[a, k], sign[a, k], key, nu, False)
            o, lo, hi = kit(s, coin[0], coin[1], coin[2], coin[3], G)
            share = number(x[a], nu) / sizes[0] + weight(nu) / sizes[1]
            shown = share * sizes[0] + unit(s) - .5 + (0 if known else unit(s) * 2.0 ** 15)
            value[a, k], seen[a] = (shown + 2.0 ** 14) % 2.0 ** 15 - 2.0 ** 14, k + 1
            if hit == 16 and bit(o, hi, index(share + (o - lo) / 2.0 ** 22, level, G, primes, inv, last), low, G, k0):
                hit = i
                released(s, x[a], nu, dev[name[a] % len(dev)], sizes[2:], e, guess)
        if hit < 16:
            a, passes = slot[hit], passes + 1
            unroll(guess, wide)
            c = np.zeros(256)
            c[at[a, seen[a] - 1]] = sign[a, seen[a] - 1]
            for k in range(seen[a]):
                if abs(value[a, k]) < 13000:      # values near the end of the range may have wrapped
                    turn(at[a, k], sign[a, k], wide, rows[n, :2816], True)
                    rows[n, 2816:2944] = auto[a, k]
                    rows[n, 2944], right[n] = (c[at[a, k]] * sign[a, k]).sum(), value[a, k]
                    n += 1
        gone = slot[:hit + 1].copy()
        slot[:16 - len(gone)] = slot[len(gone):].copy()
        slot[16 - len(gone):] = gone
        for a in gone:
            nonce(s, tab[0], tab[1], x[a])
            name[a], seen[a], made = made, 0, made + 1
    return passes, n


def job(a):
    known, i, count = a
    rows, right = np.zeros((16 * count, WIDTH)), np.zeros(16 * count)
    passes, n = lists(state("masks", known, i), count, known, unrolled(KEY.s, np.int16), tables(C), coins(C), test(C),
                      np.array([2.0 ** C.n, 2.0 * C.k1 * Q, C.d1, C.d2, *C.vars]), deviations(C, 5, 2), rows, right)
    return np.array([passes, n]), rows[:n].T @ rows[:n], rows[:n].T @ right[:n]


def play(known, stops): return least_squares(KEY, job, [(known, i, CHUNK) for i in range(stops[-1] // CHUNK)], [n // CHUNK for n in stops])


job((True, 0, 1))
STOPS = [2048, 4096, 6144, 7168, 8192, 9216, 12288]
print("Approved lists; masked values, each on a kit of its own; releases; values on released nonces; wrong ones among the best 1,280 coefficients of s2; whether the key signs")
got = play(True, STOPS)
for n, ((passes, rows), wrong, forged) in zip(STOPS, got):
    print(f"     {n}; {16 * n}; {passes}; {rows}; {wrong}; {forged}")
first = next((n for n, x in zip(STOPS, got) if x[2]), 1)
check(f"known masks: on this key, with plain rounding, the key signs from {first} lists on, at 2^{log2(16 * first):.1f} masked values, which take {16 * first // 512} batches of 512 kits with two resumptions each",
      all(x[2] for n, x in zip(STOPS, got) if n >= first > 1) and got[0][1] > 50)
_, wrong, forged = play(False, STOPS[-1:])[0]
check(f"control, hidden masks, after {STOPS[-1]} lists: over 1,000 wrong: {wrong > 1000}; the key signs: {forged}", wrong > 1000 and not forged)
print(f"Only a shown pass frees attempts, so each list has its release. 0.58 of the nonces are released (Table 1), so a list gives at most 9.3 values on these in the mean, and it gave {got[-1][0][1] / STOPS[-1]:.1f}.")
sys.exit(1 if bad else 0)
