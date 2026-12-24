#!/usr/bin/env python3
# Pass rates, rounds and bytes after the message for Nunatak on oblivious transfer, at the precisions of its proof.
# Run: python3 ot_rounds.py   (standard library, a few seconds)
import math, random

q, beta, omega, tau = 8380417, 196, 55, 49
gamma2 = (q - 1) // 32
cell = lambda B: -(-q // 2**B)
window = lambda T, B: ((T - 1) * (cell(B) + 4) + 2) // 2 + 1          # epsilon of Lemma 1
tail = lambda x: 0.5 * math.erfc(x / math.sqrt(2))

def hints(eps2, slack):
    """chance that at most 55 hints can arise; c t0 is taken as normal, and the low part as uniform on its window"""
    s, half, n = math.sqrt(tau * 2**26 / 12), (q / 2 - eps2 - 16 * beta) / 16, 4000
    xs = [half * (2 * (i + 0.5) / n - 1) for i in range(n)]
    p = sum(tail((gamma2 - slack - x) / s) + tail((gamma2 - slack + x) / s) for x in xs) / n
    return sum(math.comb(1536, k) * p**k * (1 - p)**(1536 - k) for k in range(omega + 1))

def rates(T, B, B2, width):
    """chances to pass step 2 and step 3; width is that of one signer's mask m' in the stock form, and None in the programmed form"""
    eps, eps2, slack = window(T, B), window(T, B2), 0
    if width: eps2, slack = max(eps2, 16 * T * (width // 2) + 8 * T + 16), T * (width // 2) + T / 2
    return (1 - 2 * (eps2 + 16 * beta) / q)**1536 * hints(eps2, slack), (1 - 2 * (eps + 8 * beta) / q)**1280

def release(T, B, stock):
    """bits for one coefficient of the release: 3 for u, and the mask on mu values (specs/nunatak-ot.md, section 2 and message 17)"""
    F = (T - 1) * (cell(B) + 4) + 2
    mu = 9 * ((512 + F // 16 - 4 * T) // T * 2 // 9) if stock else 9 * math.isqrt(104857600 // (54756 * T))
    return mu, 3 + (mu - 1).bit_length()

assert [release(T, B, True)[0] for T, B in ((2, 17), (3, 17), (5, 18), (7, 19))] == [504, 333, 198, 135]
assert [release(T, 20, False)[0] for T in (2, 3, 5, 7, 17)] == [270, 225, 171, 144, 90]

def rounds(p2, p3, k):
    """k attempts side by side: steps 1 and 2, step 3 if one passed step 2, and steps 4 and 5 once; gives rounds and the factor on attempts"""
    s = 1 - (1 - p2 * p3)**k
    return (3 - (1 - p2)**k) / s + 2, k * p2 * p3 / s

def played(p2, p3, k, n, rnd):
    total = 0
    for _ in range(n):
        while True:
            through = sum(rnd.random() < p2 for _ in range(k)); total += 2 + (through > 0)
            if any(rnd.random() < p3 for _ in range(through)): break
        total += 2
    return total / n

FORMS = {'H left alone': ((2, 17, 14, 18), (3, 17, 14, 18), (5, 18, 15, 18), (7, 19, 16, 9), (17, 20, 16, 9)),
         'H programmed': ((2, 15, 14, None), (3, 16, 15, None), (5, 18, 16, None), (7, 20, 17, None), (17, 20, 19, None))}
rnd = random.Random(1)
for form, rows in FORMS.items():
    print(form)
    for T, B, B2, width in rows:
        p2, p3 = rates(T, B, B2, width); p = p2 * p3
        k = min(range(1, 20), key=lambda k: abs(rounds(p2, p3, k)[1] - 1.5)); r, f = rounds(p2, p3, k)
        sent = (1536 * 27 / p + 1280 * 23 / p3 + 1280 * release(T, B, bool(width))[1]) / 8e3
        print('   T = %d: step 2 passes with %.3f, step 3 with %.3f, an attempt with %.3f; %.1f attempts, %.1f rounds, %.0f kB before tags; %d at once: %.1f rounds, %.2f times the attempts'
              % (T, p2, p3, p, 1 / p, rounds(p2, p3, 1)[0], sent, k, r, f))
print('tags for one partner: %.2f kB' % (9 * 45 * 23 / 8e3))
p2, p3 = rates(17, 20, 16, 9)
for k in (1, 8):
    got, want = played(p2, p3, k, 40000, rnd), rounds(p2, p3, k)[0]
    print('check, T = 17, H left alone, %d at once: played %.1f, formula %.1f: %s' % (k, got, want, 'pass' if abs(got - want) < 0.3 else 'FAIL'))
wrong = rounds(*rates(17, 20, 19, None), 1)[0]
print('control, the rates of the programmed form against the same play: %.1f: %s' % (wrong, 'differs' if abs(played(p2, p3, 1, 40000, rnd) - wrong) > 3 else 'FAIL'))
