"""Graupel: how many responses that the test should have held back give the key.

Run: python3 attacks-graupel-rejected.py   (about six minutes on four cores)
     python3 attacks-graupel-rejected.py long CORES   plays part 2 to its end at three signers, on 2^26.5 attempts (about
     four core-hours). _graupel-rejected-long.txt holds that output.
A response z, the opened w and t give r = w - (A z - c t) = y' + c s2. Accepted responses have mean 0. Others lean toward
c s2 with a slope g, so least squares on n attempts, of which a share p is read, errs by sigma / (7 g sqrt(p n)) on each
value of s2. A s1 = t - s2 needs 1,280 true values. At an error of 0.19 the surest 1,290 are all right about five times in
six, and at 1/8 all 1,536 are, nine times in ten. A reader with the public key alone has t less t0. If it reads all responses, it finds s2 - t0, which serves as well.
  1. On messages (_graupel.py, one unlock string for a session): r has the form and the noise of _graupel_clear.py.
  2. In the clear, at 17 signers: the reader takes p and g from a key of its own, and the error on the true key is
     measured at three sizes, for each set of responses that a dropped rule opens. The counts are scaled by the rule.
  3. The rule is played to its end where the noise is small: one nonce under a dither that each copy draws anew. The
     script picks an attempt that keeps passing, which a reader finds by trial.
"""
from multiprocessing import Pool

from _graupel import *
from _graupel_clear import *

deal, own = Deal(3, 3, "rejected", 6), Deal(3, 3, "the reader's own key", 6)
s, s2, gamma = deal.secret["s"], deal.secret["s"][5:], np.array(deal.secret["Gamma"])
high = mldsa.pk_decode(deal.pk)[1] * 2**13
window = lambda d: [k for k in range(32) if 5 <= (k + d) % 32 <= 25]
REJECTED, ALL, PART = [k for k in range(32) if k not in window(0)], list(range(32)), 2**16 // 7


def gather(pool, d, first, log, signers):
    jobs = [(generator(first + n), PART, d.secret["s"], np.array(d.secret["Gamma"]), noise_of(signers)) for n in range(2**(log - 16))]
    return pool.starmap(fresh_nonces, jobs)


def share_and_slope(parts, K):
    count, lean = (sum(p[i][K].sum(axis=0) for p in parts) for i in (0, 3))
    return count / (7 * PART * len(parts)), 1 if K == ALL else lean[0] / lean[1]


def estimate(parts, K, slope):
    """The reader's estimate, the value that it estimates and the public vector that goes with it."""
    total, gram = (spectrum(sum(p[i][K].sum(axis=0) for p in parts)) for i in (1, 2))
    if K == ALL:  # the sums that a reader forms from the public key alone
        return coefficients((total - gram * spectrum(deal.t - high)) / gram), s2 - deal.t + high, high
    return coefficients(total / gram) / slope, s2, deal.t


def part(n):
    return fresh_nonces(generator(10**6 + n), 8 * PART, s, gamma, noise_of(3))


if sys.argv[1:2] == ["long"]:
    with Pool(int(sys.argv[2])) as pool:
        trial, total = gather(pool, own, 0, 22, 3), None
        for n, p in enumerate(pool.imap(part, range(181)), 1):
            total = p if total is None else [a + b for a, b in zip(total, p)]
            for name, K in (("rejected", REJECTED), ("all, from the public key alone", ALL), ("moved by 24", window(24)), ("accepted", window(0))):
                if n in (32, 45, 64, 90, 128, 181):
                    guess, true, t = estimate([total], K, 1 if name == "accepted" else share_and_slope(trial, K)[1])
                    print(f"2^{np.log2(56 * PART * n):.1f} attempts, {name}: error {np.std(guess - true):.2f}, wrong values {(np.rint(guess) != true).sum()}, "
                          f"forgery {forges(deal.pk, s1_from_surest(deal.pk, t, guess))}", flush=True)
    sys.exit()

rng = np.random.default_rng(1)
phi = rng.integers(-384, 385, (8, 3, 20, 256))
fast, slow = attempts(phi.astype(np.int32)), attempts_of(phi)
assert all((fast[0][k] == a["x"]).all() and fast[1][k] == a["Er"] and fast[2][k] == a["cell"] for k, a in enumerate(slow))
for _ in range(300):
    c = mldsa.sample_in_ball(rng.bytes(48))
    assert passes_filters(np.flatnonzero(c), c[c != 0], np.empty(256, np.int64)) == samplers.Filters(c)


class Watched(Party):
    """Keeps y' for the judge."""

    def nonce(self, j, bid, X):
        y, self.kept[j] = super().nonce(j, bid, X)
        return y, self.kept[j]


parties, co, left, lean = {i: deal.party(i, drop=["unlock index"], kind=Watched) for i in (1, 2, 3)}, Coordinator(deal.group), [], np.zeros(4)
for p in parties.values():
    p.kept = {}
prepare(co, parties, 8)
blocks = parties[1].b["block"]
v, sent = session(co, parties, range(56), b"m")
signed = [j for j in v if co.finish(j, sent)]
for j in v:
    k, _, _, c = co.picked[j]
    z = co.unmask(j, co.sums(j, sent)[1], decode(co.sums(signed[0], sent)[0], 3)) - samplers.offset(k)
    r = centred(co.w[j].reshape(6, 256) * q / W_MOD - (times_a(co.a_hat, z) - intt_q(ntt_q(c)[None] * ntt_q(deal.t) % q)) % q, q)
    shift = np.array([block.negmul(c, p) for p in s2])
    left.append(r - KAPPA2 * blocks[j // 7]["attempts"][j % 7]["x"][5:] - shift)
    y2, other = sum(p.kept[j] for p in parties.values()).reshape(6, 256), np.array([block.negmul(c, p) for p in s2 - deal.t + high])
    plain = co.w[j].reshape(6, 256) * q / W_MOD - (times_a(co.a_hat, z) - intt_q(ntt_q(c)[None] * ntt_q(high) % q)) % q
    lean += (centred(r - y2, q) * shift).sum(), (shift * shift).sum(), (centred(plain - y2, q) * other).sum(), (other * other).sum()
print(f"1. three signers, {len(v)} attempts on messages, of which {len(v) - len(signed)} do not sign: r less y' has slope {lean[0] / lean[1]:.1f} on c s2, "
      f"or with the public key alone {lean[2] / lean[3]:.3f} on c (s2 - t0); r less its nonce and c s2 has deviation {np.std(left):.0f}, the model {noise_of(3):.0f}")
assert abs(np.std(left) / noise_of(3) - 1) < 0.02 and abs(lean[0] / lean[1] - 1) < 0.15 and abs(lean[2] / lean[3] - 1) < 0.002

with Pool(4) as pool:
    trial, runs = gather(pool, own, 0, 20, 17), gather(pool, deal, 1000, 22, 17)
    best = max(range(1, 32), key=lambda d: share_and_slope(trial, window(d))[0] * share_and_slope(trial, window(d))[1]**2)
    sigma = lambda signers: np.hypot(params.TUNED["dev_kx"][1], noise_of(signers))
    needed = lambda signers, p, g, error: np.log2((sigma(signers) / (7 * g * error))**2 / p)
    print(f"2. sigma is {sigma(3):.0f} at 3 signers and {sigma(17):.0f} at 17. Errors at 2^18, 2^20 and 2^22 attempts, measured and by the rule.\n"
          "   The attempts that give the key at 3 and at 17 signers, from the surest values and by rounding all.")
    for text, K in (("rejected responses at the true v' (one string for a session, or g4 known), with t", REJECTED),
                    ("all responses (the same), from the public key alone", ALL),
                    (f"those that pass at a v' moved up by {best} of the 32 ranges, the best move (no term of the top digit, or g0 known), with t", window(best)),
                    ("those that pass at a v' moved by 16 ranges (the same), with t", window(16))):
        p, g = share_and_slope(trial, K)
        found = [np.std(guess - true) for guess, true, _ in (estimate(runs[:2**(n - 16)], K, g) for n in (18, 20, 22))]
        rule = [sigma(17) / (7 * abs(g) * np.sqrt(p * 7 * PART * 2**(n - 16))) for n in (18, 20, 22)]
        print(f"   {text}: share {p:.2f}, slope {g:.1f}; measured " + ", ".join(f"{e:.2f}" for e in found) + "; rule " + ", ".join(f"{e:.2f}" for e in rule)
              + "; attempts " + ", and ".join(f"2^{needed(3, p, g, e):.1f} and 2^{needed(17, p, g, e):.1f}" for e in (0.19, 0.125)))
        assert all(abs(a / b - 1) < 0.1 for a, b in zip(found, rule))
    fit = lambda K: abs(np.corrcoef(estimate(runs, K, 1)[0].ravel(), s2.ravel())[0, 1])
    report("play", f"the estimate from rejected responses follows s2 (correlation {fit(REJECTED):.2f})", fit(REJECTED) > 0.5)
    report("control", f"the estimate from accepted responses follows s2 (correlation {fit(window(0)):.2f})", fit(window(0)) > 0.1)

    x, head, cell = fast
    k = next(k for k in range(7) if 10 <= (block.range_of((int(head[k]) - int(gamma[0])) % P4) - cell[k]) % 32 <= 20)
    u, step, won = block.u_of(x[k], s), 2**16, False
    parts = pool.starmap(one_nonce, [(generator(5000 + n), step, x[k], head[k], cell[k], u, s, gamma, noise_of(1)) for n in range(32)])
    rule = lambda honest, error: np.log2((noise_of(honest) / 7 / error)**2)
    print(f"3. one nonce, one honest signer. The rule gives 2^{rule(1, 0.19):.1f} passes for the surest values and 2^{rule(1, 0.125):.1f} for all, "
          f"and 2^{rule(17, 0.19):.1f} and 2^{rule(17, 0.125):.1f} with 17 honest signers.")
    for n in (4, 8, 12, 16, 24, 32):
        _, total, gram, plain, sum_c = (sum(p[i] for p in parts[:n]) for i in range(5))
        mean = spectrum(sum_c) / (n * step)
        guess = coefficients((spectrum(total) - mean.conj() * spectrum(plain)) / (spectrum(gram) - n * step * abs(mean)**2))
        won = forges(deal.pk, s1_from_surest(deal.pk, deal.t, guess))
        print(f"   2^{np.log2(n * step):.1f} passes: error {np.std(guess - s2):.2f}, rule {noise_of(1) / (7 * np.sqrt(n * step)):.2f}, "
              f"wrong values of s2 {(np.rint(guess) != s2).sum()}, forgery {won}")
    report("play", "s2, then s1 and a forgery for the stock verifier", won)
    shown = (spectrum(total) - mean.conj() * spectrum(plain)) - (spectrum(gram) - n * step * abs(mean)**2) * spectrum(deal.t - high)
    guess = coefficients(shown / (spectrum(gram) - n * step * abs(mean)**2))
    report("play", "the same from the sums that the public key alone gives: s2 - t0, then s1 and a forgery", forges(deal.pk, s1_from_surest(deal.pk, high, guess)))
