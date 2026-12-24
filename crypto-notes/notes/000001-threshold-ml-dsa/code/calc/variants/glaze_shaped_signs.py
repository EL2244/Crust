"""Released responses of Glaze with a widened latent (proofs/glaze-shaped.md) at 8 of 8 on ML-DSA-65, at t = 0.02.

Run: python3 glaze_shaped_signs.py   (about four minutes on four cores)
Real: a dealt key for each run, integer nonces at the deviations of the row, cells of 10 bits, steering, combining, and the stock verifier of the package cryptography.
Ideal: the exponential is a real number, the window has no top, latents are uncut, the key check runs in real numbers, and there are no pools, masks or proofs.
The figures read each signer's own y + c x on all eleven polynomials, which shows more than a release does.
"""
from concurrent.futures import ProcessPoolExecutor

from _glaze_shaped import *

T, t, LEVEL = 8, 0.02, 2.35
mean = lambda v: (np.mean(v), np.std(v) / sqrt(len(v)))


def run(job):
    """score, centre and covariance are the values of t in these three places. A score of None drops the test."""
    _, score, centre, covariance, seed, goal = job
    net = World(seed, full=True)
    a, rng = net.alg, net.rng
    r = dict(T=T, dev=(115000, 20500), B=0.089 * sqrt(1 + t))
    while True:
        x = [a.piece(rng.bytes(32)) for _ in range(T)]
        kappa = [a.check(y, r, t, 0.016) for y in x]
        if None not in kappa:
            break
    rho, dev = rng.bytes(32), np.sqrt(a.var(r) + a.fine ** 2)
    key = dict(rho=rho, pub=a.public(rho, sum(a.image(rho, y) for y in x) % Q))
    line = [a.fft(y / dev) for y in x]
    spread, lean, shifts, tried, signed, good = [], [], [], 0, 0, 0
    while signed < goal:
        msg, g = rng.bytes(8), rng.standard_normal((T, 257))
        y = [a.nonces(rng.bytes(32), g[i:i + 1], x[i], np.frombuffer(kappa[i]), r, centre, covariance)[0] for i in range(T)]
        cells = [a.cells(key, v) for v in y]
        pick = all(ok for _, ok in cells) and a.steer(key, msg, sum(w for w, _ in cells) % 1024, T)
        if not pick:
            continue
        tried += 1
        c = pick[3]
        theta = lambda k, v: -a.inner(k, c, v, r["B"]) - score / 2 * v @ v + 128.5 * log(1 + score) - r["B"] ** 2 / 2 / (1 + score)
        if score is not None and sum(map(theta, kappa, g)) + rng.exponential() < LEVEL:
            continue
        for v, s, u in zip(y, x, line):
            z, shift = (v + a.times(c, s)) / dev, a.times(c, s) / dev
            spread.append((abs((u.conj() * a.fft(z)).sum(0)) ** 2 / (abs(u) ** 2).sum(0)).mean() / 256 - 1)
            shifts.append(np.linalg.norm(shift))
            lean.append((z * shift).sum() / shifts[-1])
        sig = a.v.combine(key["pub"], pick, [a.respond(v, c, s).ravel() % Q for v, s in zip(y, x)])
        signed += bool(sig)
        good += bool(sig) and a.v.ml.stock_verify(a.v.ps, key["pub"]["pk"], b"", msg, sig) and not a.v.ml.stock_verify(a.v.ps, key["pub"]["pk"], b"", msg + b"x", sig)
    more = ((1 + centre) ** 2 / (1 + (score or 0)) - (1 + covariance)) * (1 - a.omega(r)) / (1 + t)
    return tried, good == signed, spread, lean, more, np.mean(shifts) * (1 if score is None else 1 - (1 + centre) / (1 + score))


if __name__ == "__main__":
    check = lambda text, ok: print("ok  " if ok else "FAIL", text, flush=True)
    jobs = [("the widened form", t, t, t, seed, 300) for seed in range(4)] + [("control, Glaze's linear score on the widened nonce", 0, t, t, seed, 300) for seed in (4, 5)]
    jobs += [("control, no t in the centre", t, 0, t, 6, 200), ("control, no t in the covariance", t, t, 0, 7, 200), ("control, no test", None, t, t, 8, 1200)]
    with ProcessPoolExecutor(4) as pool:
        out = list(pool.map(run, jobs))
    for (name, score, *_, goal), (tried, good, spread, lean, more, shift) in zip(jobs, out):
        passed, spread, lean = len(lean) // T, mean(spread), mean(lean)
        check("%s: %d signatures that the stock verifier accepts, %d of %d attempts pass; variance on the multiples of the rest 1 %+.4f +- %.4f (model %+.4f), lean along the shift %+.3f +- %.3f (model %+.3f)"
              % (name, goal, passed, tried, *spread, more, *lean, shift),
              good and abs(spread[0] - more) < 4 * spread[1] and abs(lean[0] - shift) < 4 * lean[1] and (score is None or abs(passed - tried * np.exp(-LEVEL)) < 4 * sqrt(passed)) and (abs(more) < 1e-9 or abs(spread[0]) > 4 * spread[1]))
    spread, lean, none = mean(sum((x[2] for x in out[:4]), [])), mean(sum((x[3] for x in out[:4]), [])), mean(out[-1][3])
    check("the four runs of the widened form together: variance 1 %+.4f +- %.4f, lean %+.3f +- %.3f, against %+.3f +- %.3f with no test" % (*spread, *lean, *none),
          abs(spread[0]) < 3 * spread[1] and abs(lean[0]) < 3 * lean[1] and none[0] - lean[0] > 3 * sqrt(lean[1] ** 2 + none[1] ** 2))
