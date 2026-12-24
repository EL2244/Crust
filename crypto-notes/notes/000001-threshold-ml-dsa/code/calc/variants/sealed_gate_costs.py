"""Sealed attempts with a hint gate (ideas/test-hidden/sealed-gate.md): pass rates, bytes, rounds and store per signature.

Run: python3 sealed_gate_costs.py
The share of norm passes that the gate lets through is an exact tail for each of 4,000 sampled pairs (t0, c). Controls: with
no mask the share that fails must be the standard's 0.38%, and the first row of sealed attempts must return 3.6 kB, 16.4
rounds and 1.2 MB. A failing control takes a mask of 2^14 values.
"""
from fractions import Fraction
from math import ceil, comb, exp, log2
import numpy as np

Q, G1, G2, BETA, OMEGA = 8380417, 2**19, 261888, 196, 55
B = G2 - BETA - 1
PN = ((2 * (G1 - BETA) - 1) / (2 * G1))**1280 * (16 * (2 * B + 1) / Q)**1536
rng = np.random.default_rng(7)

def shifts(samples):                                       # |c t0| for uniform t0 and c
    out = np.empty((samples, 1536))
    for i in range(samples):
        t0, e = rng.integers(-4095, 4097, (6, 256)), np.zeros((6, 256), dtype=np.int64)
        for j, s in zip(rng.choice(256, 49, replace=False), rng.choice([-1, 1], 49)):
            e += s * np.concatenate([-t0[:, 256 - j:], t0[:, :256 - j]], axis=1)
        out[i] = np.abs(e).ravel()
    return out
E = shifts(4000)

def refused(width):
    """The chance that over 55 coefficients may take a hint. For e > 196, r0 + m' reaches the cut on e - 197 + m' values of r0."""
    p = np.where(E > BETA + 1, (E - BETA - 1 + (width - 1) / 2) / (2 * B + 1), 0.0)
    law = np.zeros((len(E), OMEGA + 1)); law[:, 0] = 1
    for k in range(1536):
        law[:, 1:] = law[:, 1:] * (1 - p[:, k:k + 1]) + law[:, :-1] * p[:, k:k + 1]
        law[:, 0] *= 1 - p[:, k]
    return 1 - law.sum(1).mean(), p.sum(1).mean()

def plan(m, sign, att, reject, more, resp, last, got_att, got_pass, store, wave=65):
    """m attempts a request; norm passes are taken one at a time until one signs. 'more' rounds follow the verdict."""
    some = 1 - (1 - PN * sign)**m; req = 1 / some; rel = 1 / sign
    return (req * m * att + rel * resp + last) / 1e3, req * reject + rel * more[0] + more[1], (req * (wave + m * got_att) + rel * got_pass) / 1e3, req * m * store / 1e6, req * m

bits = lambda count, mod: ceil(count * log2(mod) / 8)
print(f"the norm tests pass with {PN:.4f}")
rates = {w: refused(w) for w in (1, 2**10, 2**11, 2**12, 2**14)}
for w, (r, mean) in rates.items(): print(f"   mask of {w} values: mean count {mean:.1f}, refused {100 * r:.2f}%")
print("control, no mask gives 0.38%:", "holds" if abs(rates[1][0] - 0.0038) < 0.0006 else "FAILS", "; failing control, 2^14 values:", "seen" if rates[2**14][0] > 0.5 else "not seen")
row = plan(1, 259 / 260, 81, 3, (1, 0), 3200, 0, 856, 50, 225714)
print("control, sealed attempts, one at a time: sent %.2f kB, rounds %.1f, received %.1f kB, store %.2f MB" % row[:4])
if abs(rates[1][0] - 0.0038) >= 0.0006 or rates[2**14][0] <= 0.5 or tuple(round(row[i], 1) for i in (0, 1, 3)) != (3.6, 16.4, 1.2):
    raise SystemExit("a control failed")

sign, key, resp, lock = 1 - rates[2**11][0], bits(23, 397), 427 * 61 // 8 + 1, bits(9, Q)
fixed = resp + bits(1536, 2**23) + 768 + 64 + 32                       # padded nonce, b, w1, two digests
low = bits(1536, 2 * B + 2**11)
print(f"response {resp} B, lock {lock} B, the low part shown {low} B; an attempt signs with {PN * sign:.4f}")
print(f"once per set: key part {resp} B, U {bits(9 * 256, Q)} B, zero matrix {bits(23 * 64, 397)} B, t0 {1536 * 13 // 8} B to each party")
for name, J in (("one digit", 21), ("one digit", 28), ("one digit", 32), ("two digits", 28), ("two digits", 32)):
    if name == "one digit":
        att, reject, got = 32 + bits(J, 397) + key, 3, 8 + 64 + 32 + 768 + bits(J, 397)
        store = J * (bits(397 * 23, 397) + bits(256, 397)) + bits(256 * 23, 397) + fixed; expand = J * (bits(256, 397) + 2 * key) + bits(256 * 23, 397)
        free = 32 + bits(J, 397) + bits(23 * J, 397) + key + lock
    else:
        att, reject, got = 32 + bits(J, 529) + bits(J, 23) + bits(44, 529), 4, 8 + 64 + 32 + 768 + bits(J, 529) + bits(J, 23)
        store = J * (bits(256, 529) + bits(23, 23) + 2 * bits(23 * 44, 23)) + bits(256 * 44, 529) + fixed; expand = J * (bits(256, 529) + 150) + bits(256 * 44, 529)
        free = 32 + bits(J, 529) + bits(44 * J, 529) + bits(44 * J, 23) + bits(44, 529) + lock
    print(f"{name}, J = {J}: an attempt sends {att} B, receives {got} B, takes {store / 1e3:.0f} kB of store and about {expand / 1e3:.0f} kB from a seed")
    for m in (1, 8, 12):
        # the lock is asked only where the count passes, so a refused pass costs one round and a signature two
        s, r, g, st, n_ = plan(m, sign, att, reject, (1, 1), resp, lock, got, 0, store)
        # shares stand behind corrections and free values, and not behind b, w1 and the digests, which the store holds whole
        if m == 1: print("   the dealer expands " + ", ".join(f"{T * n_ * (store - (fixed - resp) + free) / 1e6:.1f}" for T in (2, 3, 17, 67)) + " MB per signature at T = 2, 3, 17 and 67")
        print(f"   m = {m}: sent {s:.2f} kB, rounds {r:.1f}, received {g + low / 1e3:.1f} kB, store {st:.2f} MB, attempts {n_:.2f}")

def more_than(j):                                          # over j near coefficients, for a uniform w
    law = lambda n, p: [comb(n, i) * p**i * (1 - p)**(n - i) for i in range(j + 1)]
    a, b = law(1280, Fraction(785, 2**20)), law(1536, Fraction(16 * 785 + 1, Q))
    return float(1 - sum(a[i] * b[k] for i in range(j + 1) for k in range(j + 1 - i)))
for J, eta, counts in ((28, -58, (54, 57)), (32, -71, (64 + log2(5.2), 64 + log2(13)))):
    x = more_than(J)
    print(f"J = {J}: overflow 2^{log2(x):.2f}; passing 2^{eta} needs epsilon above 2^{log2(2 * (2.0**eta - x)):.1f}; factor "
          + ", ".join(f"{exp(2.0**(c + eta)):.2f} at 2^{c:.1f} attempts" for c in counts))
print(f"stock passes that sign and stop at the gate: one in {(1 - rates[1][0]) / (rates[2**11][0] - rates[1][0]):.0f}")
print(f"a guess of a signature that was not released: 2^{1280 * log2(5 * 2**18) + 1536 * log2(16 * (2 * B + 2**11)) - 25600 - 1280 * 18 - 1536 * 11:.0f}")
print(f"keys: 397^23 = 2^{23 * log2(397):.1f}, q^9 = 2^{9 * log2(Q):.1f}, 23^44 = 2^{44 * log2(23):.1f}; bits in the masks {1280 * log2((2**20 - 785) * 2**18 / (2**20 - 785 + 2**18 - 1)) + 1536 * 11:.0f}")
print(f"with no pad on the response, least squares to a deviation of 1/8 takes 2^{log2((2**40 + 2**36) / 12 * 64 / 49):.1f} attempts")
print(f"with no oracle set, shares of w1, b and m bring a signer to {(3790 + 5.2 * (768 - 32) + bits(1536, Q) + 1280 * 18 // 8) / 1e3:.0f} kB before MACs")
wide = 28 * (bits(397 * 30, 397) + bits(256, 397)) + bits(256 * 30, 397) + fixed; base = 28 * (bits(397 * 23, 397) + bits(256, 397)) + bits(256 * 23, 397) + fixed
print(f"keys of 30 and 11 values: a guess at 2^128 queries has 2^{128 + log2(2.0**-256 + 397.0**-30 + float(Q)**-11):.1f}, for {100 * (wide / base - 1):.0f}% more store")
print(f"once per set: {(resp + bits(9 * 256, Q) + bits(23 * 64, 397)) / 1e3:.1f} kB, or {(resp + bits(9 * 256, Q) + bits(44 * 64, 529)) / 1e3:.1f} on two digits; the coordinator at T = 17 takes in {17 * 3.79:.0f} kB and sends {17 * 8.7:.0f}")
plain = 3200 + 768 + 24 + 17 * 48 + 25                                 # sealed attempts at T = 17: nonce, w1, digest, tags, u0
for name, att, rej, store in (("one digit", 88, 3, 28 * (bits(397 * 23, 397) + bits(256, 397)) + bits(256 * 23, 397) + plain),
                              ("two digits", 130, 4, 28 * (bits(256, 529) + bits(23, 23) + 2 * bits(23 * 44, 23)) + bits(256 * 44, 529) + plain + 25)):
    print(f"sealed attempts at 28 slots, {name}: sent %.1f kB, rounds %.1f, store %.2f MB" % tuple(plan(1, 259 / 260, att, rej, (1, 0), 3200, 0, 0, 0, store)[i] for i in (0, 1, 3)))
dcf = 2 * ceil((9 * (256 + 199 + 2) + 256 + 199) / 8)                  # two keys of a comparison function: n = 9, 199 bits out, seeds of 256
print(f"two signers on comparison keys (estimate): {5.2 * (28 * (dcf + bits(256, 397)) + bits(256 * 23, 397) + fixed) / 1e6:.2f} MB")
fit = []                                                               # the chance that a stock signature fits, on sampled low bits
for e in E[:1500]:
    r = rng.integers(-B, B + 1, 1536)
    if (r + e > G2).sum() > OMEGA: continue
    p = np.where(e > BETA + 1, np.clip((r + e + 2**11 - 1 - G2) / 2**11, 0, 1), 0); p[r + e > G2] = 1
    law = np.zeros(OMEGA + 1); law[0] = 1
    for x in p[p > 0]: law[1:], law[0] = law[1:] * (1 - x) + law[:-1] * x, law[0] * (1 - x)
    fit.append(law.sum())
fit = np.array(fit); print(f"distance of signatures from the stock signer's: {np.abs(fit / fit.mean() - 1).mean() / 2:.3f}")
