"""Glaze at 8 of 8: a radius by rejection shows the top shells by its time (specs/glaze.md, section 6; proofs/glaze.md, Table 1).

Run: python3 attacks-glaze-top-shell.py   (about five minutes on four cores)
The model is that of _glaze_signer.py. The dropped rule: the radius takes the same steps in each shell. Drawn by rejection, it
takes about 32 tries in a lower shell and 1,024 in a top one, and the time of each draw shows. The coordinator calls only passing
attempts with over 300 tries.
Part 1. Their latents are long, so the responses are wider along the rest x. At each root the first eigenvector of their
covariance is the line of x.
Part 2. The test pulls such responses back too far, by (rho^2 / 257 - 1) x c in the mean, which gives the factor on the line at
each root. The second part holds small integers, which settle the factors, and t gives the first part. The mean takes 2^24
releases. So this part draws radius, latent, score and test of each attempt as before, but forms of a response only its value on
the line at each root, from x and kappa, with the sum of all other terms as one normal value. Two lines compare it with whole
responses, and a further line has too few releases.
Control: a radius by inversion, whose time shows nothing, so the coordinator calls any passing attempt.
"""
from _glaze_signer import *

KEY = Key(4)
THEY, NUM = Coalition(KEY), KEY.num
WIDE, KAPPA, TYPICAL = np.sqrt(NUM.shown), roots(KEY.kappa).real / NUM.S, np.sqrt(N * (RHO**2 / NUM.shown).sum())
radii = lambda low, high: np.sqrt(2 * special.gammainccinv(128.5, low + (high - low) * (np.arange(2**16) + 0.5) / 2**16))
TOP, LOWER = radii(0, 1 / 32), radii(1 / 32, 1)
SLOW = np.array([(1 - 1 / 1024)**300 / 32, (1 - 1 / 32)**301])  # the chance of over 300 tries, in a top and in a lower shell
OVER = (SLOW[0] * (TOP**2).mean() + SLOW[1] * (LOWER**2).mean()) / SLOW.sum() / 257 - 1


def whole(part):
    seed, drop = part
    rng = np.random.default_rng(seed)
    me = Signer(KEY, rng, 4000 if drop else 144, 12, drop)
    me.toss(seed)
    tries = me.commit()
    pick = np.nonzero(tries > 300 if drop else tries)
    challenges = Challenges(rng, me.shape)
    sent = me.score(challenges, pick)
    others = THEY.scores(rng, me, pick)[0]
    true = first_of_each(pick[0], NUM.passes(sent + others))
    me.prove(true, others[true])
    called, c, cells, z = me.answer(others)
    seen, at = THEY.shown(c, cells, z) / WIDE, challenges.at_roots(tuple(p[called] for p in pick))
    rows = np.ascontiguousarray(seen.transpose(2, 1, 0))
    return rows @ rows.conj().transpose(0, 2, 1), (seen * at.conj()[:, None]).sum(0), (abs(at)**2).sum(0), len(called), tries.size


@numba.njit
def _on_line(seed, count, top, B, level, window, chain):
    """Over so many releases, the sums of (g_0 / kappa + c) c* and of c c* at each root."""
    np.random.seed(seed)
    first, size, z, k = np.zeros(128, np.complex128), np.zeros(128), np.zeros(257), np.zeros(257)
    while count:
        rho, along = (TOP if np.random.random() < top else LOWER)[np.random.randint(2**16)], np.random.standard_normal()
        along /= np.sqrt(along * along + np.random.chisquare(256))  # the cosine of latent and padded vector
        ones = np.random.geometric(0.5) - 1
        total = -rho * along * B - 4 * B * B + 7**0.5 * B * np.random.standard_normal() + (ones * LN2 + COMB[np.random.randint(128)]) * UNIT
        if ones < chain and level <= total < level + window:
            count -= 1
            c = LIST_AT[np.random.randint(len(LIST_AT))]
            k[:128], k[128:256] = KAPPA * c.real / 128**0.5 / B, KAPPA * c.imag / 128**0.5 / B
            k[256] = np.sqrt(1 - (k[:256]**2).sum())
            for i in range(257):
                z[i] = np.random.standard_normal()
            z -= (z * k).sum() * k
            z = rho * (along * k + np.sqrt((1 - along * along) / (z * z).sum()) * z)
            first += ((z[:128] + 1j * z[128:256]) * 128**0.5 / KAPPA + c) * np.conj(c)
            size += c.real**2 + c.imag**2
    return first, size


def on_line(part):
    return _on_line(*part, NUM.B, NUM.level * UNIT, NUM.window * UNIT, NUM.chain)


def line_of(kind, text, parts, drop):
    second, first, size, count, attempts = summed(whole, [(s, drop) for s in range(parts)])
    line, true = np.linalg.eigh(second)[1][..., -1].T, roots(KEY.honest) / WIDE
    exact = (line.conj() * true).sum(0)
    cosine = abs(exact) / np.linalg.norm(true, axis=0)
    text += f", {count} releases of 2^{np.log2(attempts):.1f} attempts: cosine with the rest {np.median(cosine):.2f} in the median, {cosine.min():.2f} at least"
    report(kind, text, cosine.min() > 0.95, ("the line at each root", "no line"))
    return line, exact, -(line.conj() * first).sum(0) / size / OVER, count, attempts


def drawn(exact, n, drop):
    """The factors from n releases, by values on the line."""
    pull, size = summed(on_line, [(s, n // 64, SLOW[0] / SLOW.sum() if drop else 1 / 32) for s in range(64)])
    rng = np.random.default_rng(n)
    noise = (rng.standard_normal(128) + 1j * rng.standard_normal(128)) * np.sqrt(128 * (1 - abs(exact)**2 / KAPPA**2) * size)
    return -(exact * pull + noise) / size / OVER


rule = lambda n: np.sqrt(N * (1 + OVER) / TAU / n) / OVER / TYPICAL
line_of("event", "by rejection", 320, ["fixed time"])
for drop in (["fixed time"], []):
    line, exact, factor, count, attempts = line_of("event" if drop else "control", "by rejection" if drop else "by inversion", 2048, drop)
    for name, n, f in (("whole responses", count, factor), ("values on the line", count // 64 * 64, drawn(exact, count, drop))) if drop else ():
        slope, error = (f * exact.conj()).real.sum() / (abs(exact)**2).sum(), np.sqrt((abs(f - exact)**2).mean()) / TYPICAL
        print(f"  {name}, {n} releases: slope on the true factor {slope:.1f}, error over its size {error:.1f}, {rule(n):.1f} by the rule")
        assert abs(slope - 1) < 0.4 and abs(error / rule(n) - 1) < 0.15
    for bits in (23, 24) if drop else (24,):
        factor, weight = drawn(exact, 2**bits, drop), 0.15**2 / (0.15**2 + rule(2**bits)**2 / 2)  # sizes lie within about 15% of the typical one
        found = settle((line * WIDE)[L:], factor / abs(factor) * (weight * abs(factor) + (1 - weight) * TYPICAL), real=False)
        text = f"{'by rejection' if drop else 'by inversion'}{', too few' * (bits < 24)}, values on the line from 2^{bits} releases of 2^{np.log2(2**bits * attempts / count):.0f} attempts"
        report("event" if drop and bits == 24 else "control", f"{text}: error {(found - KEY.honest[L:]).std():.1f} on the second part", THEY.forges(found), ("forged", "not forged"))
