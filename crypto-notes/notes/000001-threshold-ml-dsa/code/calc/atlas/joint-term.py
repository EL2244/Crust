"""Numbers for proofs/atlas-estimates.md: a jointly secret term beside tested pieces, on real sharings and under a majority.

Run:  python3 joint-term.py              prints the tables and checks each printed figure
      python3 joint-term.py --controls   drops the damping by the joint term and by masks, raises the error to 2^-56, takes
                                         45 signs for the margins and halves the prices of other notes; each check must then fail

The model is that of proofs/lower-bounds/reject-gap.md, section 6. A joint Gaussian term holds the share 1 - phi_k of the
variance on block k, and T equal pieces share the rest. The shift of a signer's part has length nu_k = b_k sqrt(m T / phi_k) on
block k, in deviations of its piece, where m is the squared length of the shortest linear sharing (rime/_sharing.py) and
(b_1, b_2) comes from a point of the broken line of hard pairs (reject-gauss.md) at the widths 124,000 and 24,500. With h
honest signers under masks, the others see a piece through noise that leaves it the share rho_k = (phi_k / T) /
(h phi_k / T + 1 - phi_k). The dual of _dual.py runs along a direction (cos a, sin a) of the two blocks, on which the shift
is cos a nu_1 + sin a nu_2 and 1 / rho = cos^2 a / rho_1 + sin^2 a / rho_2. The count is the largest over a, and the least
over the shares and the key point. The error 2^-64 is read as 2^-62 in chi squared and is split evenly among the h signers.
Rime's lengths are the longest shifts that its key check allows, ln M / 7.5 (ideas/test-split/rime-shorter.md), with M from
rime/bytes.out and m from rime/variant_figures.out. That column extrapolates Rime and is no bound. Small groups are priced
by Rime's own count of bytes for a session (rime/_table.py), with the attempts scaled. The same dual and count of bytes then
run on the table for 5 of 9 of proofs/dealt-noise.md, a form with helpers, whose fit and bytes are read from
variants/dealt_noise_costs.out.

The next part lets the first block be a joint nonce that wraps under a public test (ideas/test-opened/wrapped-response.md), with s1 in
uniform shares, so that the signers test pieces of the second block alone. A nonce opens once, after all local tests pass. A
refused window leaves the masks shut and shows an MLWE sample, so the error is charged to passes alone. A coefficient of c s1 beyond the margin can cross the cut and pass. This wrong lift
enters a proof as a sum (proofs/lower-bounds/plain-nonce.md, section 9), so the margin keeps the sum at 2^-64 over the life of
the key. A nonce on dealers' adders is counted by the engine of proofs/cores.md on pair keys (variants/_cores.py), with no check of its batch, and those on
leaders and on silent squares follow _roundings.py.

The last part reads both forms where the map's lasting keys begin: Q signatures at an error of 1 / Q, with 2^44 attempts in all.
"""
import itertools
import sys
from functools import lru_cache
from importlib import import_module
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import numpy as np
from scipy.interpolate import RectBivariateSpline
from scipy.optimize import minimize
from _dual import ln_constant
from _roundings import SILENT

spec = spec_from_file_location("sharing", Path(__file__).parent.parent / "rime" / "_sharing.py")
sharing = module_from_spec(spec)
spec.loader.exec_module(sharing)
sys.path.insert(0, str(Path(__file__).parent.parent / "rime"))
rime_row = import_module("_table").row
sys.path.append(str(Path(__file__).parent.parent / "variants"))
Engine = import_module("_cores").Engine

CONTROLS = "--controls" in sys.argv
ERROR, COMMITMENT = -54.0 if CONTROLS else -62.0, 1.92  # log2 of the error in chi squared; kB for one attempt of Rime
TAU, PRICE = (45, 0.5) if CONTROLS else (49, 1.0)
HALF, RESPONSE = 523776, 1280 * 23 / 8000  # half the circle of a wrapped coefficient of z; kB for a share of z modulo q
HARD = np.log([(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63)])  # deviations on s2 and on s1
RIME = {(3, 5): (1.645, 1.50), (5, 9): (2.034, 1.96), (7, 10): (2.259, 1.94)}  # M and m
DEALT = next(x for x in (Path(__file__).parent.parent / "variants" / "dealt_noise_costs.out").read_text().splitlines() if x.startswith("5 of 9 | ")).split(" | ")
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def blocks(on_s2):
    """The shift of a hard key part on each block, in deviations of the whole nonce."""
    on_s1 = np.exp(np.interp(np.log(on_s2), HARD[:, 0], HARD[:, 1]))
    return np.array([7 * 1280**0.5 * on_s1 / 124000, 7 * 1536**0.5 * on_s2 / 24500])


B0 = np.hypot(*blocks(1.41))
_splines = {}


def rough(error):
    """ln M / nu on a grid, for the search alone."""
    if error not in _splines:
        nus, rhos = np.log([0.03, 0.06, 0.12, 0.24, 0.4]), np.linspace(np.log(0.015), 0, 12)
        table = [[ln_constant(np.exp(x), np.exp(y), error) / np.exp(x) for y in rhos] for x in nus]
        _splines[error] = RectBivariateSpline(nus, rhos, table, kx=2, ky=3)
    return lambda nu, rho: nu * _splines[error](np.log(nu), np.log(rho))[0, 0]


def along(angle, t, length, shares, on_s2, honest):
    """The shift and the damping along one direction of the two blocks."""
    shares, unit = np.array(shares), np.array([np.cos(angle), np.sin(angle)])
    rho = np.ones(2) if CONTROLS else shares / t / (honest * shares / t + 1 - shares)
    return unit @ (blocks(on_s2) * length * np.sqrt(t / shares)), 1 / (unit**2 @ (1 / rho))


def attempts(t, length, shares, on_s2=1.41, honest=1, error=ERROR):
    error -= np.log2(honest)
    if shares[0] == shares[1]:  # one damping on both blocks, so the direction of the shift is best
        angles = [np.arctan2(*blocks(on_s2)[::-1])]
    else:
        angles = sorted(np.linspace(0.1, 1.5, 57), key=lambda a: -rough(error)(*along(a, t, length, shares, on_s2, honest)))[:3]
    return np.exp(t * max(ln_constant(*along(a, t, length, shares, on_s2, honest), error) for a in angles))


def one_share(t, length, honest=1):
    return min((attempts(t, length, (phi, phi), honest=honest), phi) for phi in (1.0, 0.9, 0.8, 0.7, 0.65, 0.6, 0.55, 0.5))


def by_block(t, length, honest=1):
    """The least count over a share for each block and the key point."""
    quick = rough(ERROR - np.log2(honest))

    def value(x):
        x = np.clip(x, (0.1, 0.1, 1.0), (1.0, 1.0, 4.0))
        return max(quick(*along(a, t, length, x[:2], x[2], honest)) for a in np.linspace(0.1, 1.5, 29))

    starts = sorted(itertools.product((0.3, 0.6, 0.9, 1.0), (0.3, 0.6, 0.9, 1.0), (1.1, 1.41, 2.0)), key=value)[:3]
    x = np.clip(min((minimize(value, s, method="Nelder-Mead", options=dict(xatol=0.01, fatol=1e-5)) for s in starts), key=lambda r: r.fun).x,
                (0.1, 0.1, 1.0), (1.0, 1.0, 4.0)).round(2)
    return attempts(t, length, x[:2], x[2], honest), x


def row(name, t, length, honest=1):
    none, (one, phi), (two, x) = attempts(t, length, (1, 1), honest=honest), one_share(t, length, honest), by_block(t, length, honest)
    two = min(two, one)
    print(f"   {name}: none {none:.2g}, one share {one:.2g} at {phi}, by block {two:.2g} at shares {x[0]:.1f}, {x[1]:.1f}", flush=True)
    return none, one, two


print(f"b0 = {B0:.5f}; least attempts for one pass with no joint term, with one share of the variance, and with a share for each block")
print("All signers but one corrupt, shortest hard key part")
short = {}
for t, n in ((9, 9), (13, 13), (17, 17), (13, 25), (17, 25)):
    m = float(sharing.best(t, n)) if t < n else 1.0
    short[t, n] = row(f"{t} of {n}, m = {m:.2f}", t, m**0.5)
unit = {k: np.log(big) / 7.5 / np.sqrt(k[0] * m) / B0 for k, (big, m) in RIME.items()}
print("Rime's longest shifts over those of the shortest hard key part, at equal m: " + ", ".join(f"{u:.2f} at {t} of {n}" for (t, n), u in unit.items()))
print("All signers but one corrupt, Rime's lengths")
long = {k: row(f"{k[0]} of {k[1]}, Rime takes {RIME[k][0]**k[0]:.3g}", k[0], unit[k] * RIME[k][1]**0.5) for k in RIME}
for t, n in ((13, 25), (17, 25), (17, 17)):
    long[t, n] = row(f"{t} of {n}", t, min(unit.values()) * (float(sharing.best(t, n)) if t < n else 1.0)**0.5)
print("An honest majority on a ramp key, with B of proofs/rime-wider.md, Table 2; at 3 of 5, B = ln(2.5) / (3 x 7.5)")
SHARES = (1.0, 0.9, 0.8, 0.7, 0.6, 0.5)
ramp = {}
for t, n, f, big in ((3, 5, 1, np.log(2.5) / 22.5), (7, 10, 3, 0.0414), (13, 19, 6, 0.0419), (17, 25, 8, 0.0427)):
    ramp[t, n] = [attempts(t, big / B0 / t**0.5, (phi, phi), honest=t - f) for phi in SHARES]
    print(f"   {t} of {n}, {f} corrupt, at shares 1, 0.9, ..., 0.5: " + ", ".join(f"{a:.3g}" for a in ramp[t, n]))
length = 0.0427 / B0 / 17**0.5
blockwise, where = by_block(17, length, 9)
print(f"   17 of 25 by block: {blockwise:.3g} at shares {where[0]:.1f}, {where[1]:.1f}")
other = {e: [attempts(17, length, (phi, phi), honest=9, error=ERROR + e) for phi in SHARES[:3]] for e in (32, -13)}
for e, line in other.items():
    print(f"   17 of 25 at an error of 2^{ERROR + e:.0f}, at shares 1, 0.9, 0.8: " + ", ".join(f"{a:.3g}" for a in line))


def session(t, n, size, scale):
    """kB and rounds of Rime with estimates and accept bits first, in sessions of the given size, with the attempts scaled."""
    r = rime_row("ESTIMATES_65", t, n)
    r.K, r.M = size, r.M * scale**(1 / t)
    return r.session("flags")[2] / 1000, r.session("flags")[3]


small = {}
for t, n, size in ((3, 5, 1), (5, 9, 6), (5, 9, 24)):
    small[t, n, size] = session(t, n, size, 1), session(t, n, size, long[t, n][2] / long[t, n][0])
    (a, b), (c, d) = small[t, n, size]
    print(f"{t} of {n} in sessions of {size}: with no term {a:.1f} kB in {b:.1f} rounds, with the term {c:.1f} kB in {d:.1f} rounds")
mb = {k: [short[k][2] * 0.75 / 1000, short[k][2] * COMMITMENT / 1000, long[k][2] * COMMITMENT / 1000] for k in ((13, 25), (17, 25), (17, 17))}
for (t, n), v in mb.items():
    print(f"{t} of {n}: {v[0]:.2g} MB at 750 B per attempt, {v[1]:.2g} MB at 1.92 kB, {v[2]:.2g} MB at 1.92 kB and Rime's lengths")


print("The stored table at 5 of 9: shift 0.110, a term of three pieces, and tables that pass 0.5244 (variants/dealt_noise.out)")
written = [np.exp(5 * ln_constant(0.110, 1.0 if CONTROLS else 1 / 4, error)) for error in (ERROR, -75.7)] + [0.5244**-5]
print(f"   the dual gives {written[0]:.3g} attempts at our error and {written[1]:.3g} at the 2^-75.7 of its table, which takes {written[2]:.3g}")
table_bytes = session(5, 9, 32, written[2] / rime_row("ESTIMATES_65", 5, 9).M**5)
print(f"   at that count Rime's session of 32 sends {table_bytes[0]:.0f} kB in {table_bytes[1]:.1f} rounds")


@lru_cache(None)
def sizes(deviation):
    """The masses of a coefficient of c s at 0, 1, 2, ..., for a mix of two uniform ranges of this deviation, and its largest size."""
    size = int(((12 * deviation**2 + 1)**0.5 - 1) / 2 + 1e-9)
    part = (deviation**2 - size * (size + 1) / 3) / (2 * (size + 1) / 3)
    one = np.full(2 * size + 3, part / (2 * size + 3))
    one[1:-1] += (1 - part) / (2 * size + 1)
    total = np.array([1.0])
    for _ in range(TAU):
        total = np.convolve(total, one)
    return total[len(total) // 2:], TAU * (size + (part > 1e-9))


def margin(deviation, log2_chance, circles=((1280, HALF),)):
    """The least margin at which a pass holds a wrong lift with at most this chance. With no chance given it is the exact margin."""
    masses, largest = sizes(deviation)
    if log2_chance is None:
        return largest
    beyond = lambda b: 2 * (masses * np.maximum(np.arange(len(masses)) - b, 0)).sum()
    return next(b for b in range(40, largest + 1) if sum(n * beyond(b) / (2 * (half - b)) for n, half in circles) <= 2.0**log2_chance)


def wrapped(t, length, shares, signatures=64.0, exact=False, widths=(1.0, 1.1, 1.2)):
    """Rows of (attempts, nonces, share of the pieces, deviation of s2, margin) for a signature, for 2^signatures of them."""
    rows = []
    for on_s2, phi in itertools.product(widths, shares):
        below = min(np.log(on_s2), 0) * (HARD[1, 1] - HARD[0, 1]) / HARD[1, 0]   # the broken line, extended under a deviation of 1
        kept = margin(round(np.exp(np.interp(np.log(on_s2), HARD[:, 0], HARD[:, 1]) + below), 6), None if exact else -64 - signatures)
        nonces = (1 - kept / HALF)**-1280
        rho = 1.0 if CONTROLS else phi / t / (phi / t + 1 - phi)
        local = np.exp(t * ln_constant(blocks(on_s2)[1] * length * (t / phi)**0.5, rho, ERROR + 64 - signatures))
        rows.append((local * nonces, nonces, phi, on_s2, kept))
    return rows


def cheapest(rows, price):
    """MB, attempts and nonces of the row that sends least, at this price in kB for a nonce and its opening."""
    return min(((a * COMMITMENT + b * price) / 1000, a, b) for a, b, *_ in rows)


stock = [margin(round((20 / 3)**0.5, 9), -e, ((1280, 524288), (1536, 261888))) for e in (128, 100, 80, 64)]
print(f"A first block that wraps in public (on a stock key and both blocks the margins for 2^-128, 2^-100, 2^-80 and 2^-64 are {stock})")
wraps, every, sure = {}, {}, {}
for t, n in ((13, 25), (17, 25)):
    root = float(sharing.best(t, n))**0.5
    every[t, n] = wrapped(t, root, (0.7, 0.6))
    wraps[t, n] = min(wrapped(t, root, (1.0,))), min(every[t, n]), min(wrapped(t, root * min(unit.values()), (0.7, 0.6)))
    sure[t, n] = min(wrapped(t, root, (0.7, 0.6), exact=True))
    print(f"   {t} of {n}: " + "; ".join(f"{name} {a:.3g} attempts, {a * COMMITMENT / 1000:.2g} MB, {b:.2f} nonces, share {c}, s2 at {d}, margin {e}"
                                        for name, (a, b, c, d, e) in zip(("no term", "with a term", "at Rime's lengths", "at the exact margin"),
                                                                         wraps[t, n] + (sure[t, n],))))
narrow = {k: wrapped(k[0], float(sharing.best(*k))**0.5, (0.7, 0.6), widths=(0.8, 0.9)) for k in wraps}
print("   on the line extended to an s2 of deviation 0.8 or 0.9: " + "; ".join(
    f"{t} of {n} {min(rows)[0]:.3g} attempts, {min(rows)[0] * COMMITMENT / 1000:.2g} MB, {min(rows)[1]:.3g} nonces" for (t, n), rows in narrow.items()))
pairs = Engine(25, 12, 13, 2)                                                               # 25 prepare on pair keys, 20 places, the best matrix
load = min((pairs.nonce(20, m) for m in pairs.matrices()), key=lambda x: pairs.total([(x, 1, 1280)])[0])
nonce, checked = PRICE * pairs.total([(load, 1, 1280)])[0], pairs.batch(32 * 1280 * load["rows"], 32 * 1280 * load["leaves"])["sent"] / 32e3
led = PRICE * (12 * (20 + 2) - 1 + 12 + 3) * 1280 / 8000                                    # 12 leaders, 20 places
silent, bare = PRICE * sum(SILENT[17][:2]), PRICE * SILENT[17][0]                           # all but the rounding of the Gyre circuit; the same with no masks
helped, on_leaders, unaided = cheapest(every[13, 25], nonce + RESPONSE), cheapest(every[13, 25], led + RESPONSE), cheapest(every[17, 25], silent + RESPONSE)
print(f"   a nonce takes {nonce:.0f} kB on dealers' adders (the check of a batch of 32 would add {checked:.0f} kB to each), {led:.0f} kB on leaders and {silent:.0f} kB on silent squares, with joint masks in the last price only")
for name, (a, b, c) in (("13 of 25 on adders", helped), ("13 of 25 on leaders", on_leaders), ("17 of 25 on silent squares", unaided)):
    print(f"   {name}: {a:.2f} MB in {b:.3g} attempts on {c:.2f} nonces, before {'terms' if 'silent' in name else 'masks and terms'}")
local = cheapest(every[17, 25], bare + RESPONSE)
print(f"   with masks drawn locally a nonce on silent squares takes {bare:.0f} kB, and 17 of 25 sends {local[0]:.2f} MB")


def at_line(rows):
    """The row with the least attempts for Q signatures, and log2 Q, where Q times the attempts is 2^44."""
    signatures = 36.0
    for _ in range(4):
        found = min(rows(signatures))
        signatures = 44 - np.log2(found[0])
    return found, signatures


print("Both forms at 2^44 attempts in all")
line = {}
for (t, n), (name, factor) in itertools.product(((13, 25), (17, 25)), (("shortest", 1.0), ("Rime's", min(unit.values())))):
    root = float(sharing.best(t, n))**0.5 * factor
    first = at_line(lambda e: [(attempts(t, root, (phi, phi), error=ERROR + 64 - e), phi) for phi in (0.7, 0.6, 0.5)])
    second = at_line(lambda e: wrapped(t, root, (0.6, 0.5), e))
    line[t, name] = first[0][0], second[0][0]
    print(f"   {t} of {n}, {name} shifts: first form {first[0][0]:.3g} attempts, {first[0][0] * COMMITMENT / 1000:.2g} MB, for 2^{first[1]:.1f} signatures; "
          f"second form {second[0][0]:.3g} attempts on {second[0][1]:.2f} nonces for 2^{second[1]:.1f}", flush=True)
term = PRICE * 2 / 3 * 1.93  # MB: the signs are two thirds of an attempt of unaided Moulin (ideas/test-hidden/moulin-unaided.md, moulin/costs.out)
carried = 1 / float(DEALT[4])   # if unanswered terms carry over, each release spends one, and it signs as often as the sums of the row 5 of 9 fit
with_terms = [line[17, "shortest"][0] * COMMITMENT / 1000 + term * k for k in (1, carried)]
root = float(sharing.best(17, 25))**0.5   # corrupt signers that always accept get a release in each session of K attempts
in_sessions = min(K * COMMITMENT / 1000 / (1 - np.exp(-K / min(attempts(17, root, (phi, phi), error=ERROR + 64 - 44 + np.log2(K)) for phi in (0.6, 0.5))))
                  for K in (100, 200, 300))
moulin = PRICE * 3.44 * (1.40 * 1.47)**0.5 / 1.60  # unaided Moulin at 2^35 signatures, between two caps of capped-joint-nonce.py
shares_of_z = [PRICE * 1280 * bits / 8000 for bits in (17.3, 20)]  # the narrow set of ideas/test-hidden/sealed-scalar.md, and the standard's width
print(f"   with terms of {term:.2f} MB the first form sends {with_terms[0]:.2f} MB at 17 of 25 on one term and {with_terms[1]:.2f} MB on {carried:.2f}; "
      f"unaided Moulin then sends {moulin:.2f} MB")
print(f"   with one release in each session it sends {in_sessions:.2f} MB, or {in_sessions + term:.2f} and {in_sessions + carried * term:.2f} MB with these terms")
print(f"   if the refusals are charged to the commitments too, the two counts on {carried:.2f} terms are {carried * with_terms[0]:.2f} and {carried * (in_sessions + term):.2f} MB")
print(f"A share of z takes {shares_of_z[0]:.2f} to {shares_of_z[1]:.2f} kB")


def near(x, y, share=0.05):
    return abs(x - y) <= share * y


def rises(line):
    return all(a < b for a, b in zip(line, line[1:]))


print()
check("with N = T the least counts are about 19, 120 and 900, as in reject-gap.md", all(near(short[t, t][1], v) for t, v in ((9, 19), (13, 120), (17, 900))))
check("on the shortest linear sharing they are about 1,500 for 41,000 at 13 of 25 and 29,000 for 6.8 million at 17 of 25",
      near(short[13, 25][1], 1500) and near(short[17, 25][1], 29000) and near(short[13, 25][0], 41000) and near(short[17, 25][0], 6.8e6))
check("a share for each block saves under 5% of these five counts, which lie under half of the counts with no term",
      all(one >= two > 0.95 * one and two < none / 2 for none, one, two in short.values()))
check("with no term the model lies under Rime's own counts, by less than a tenth", all(0.9 * RIME[k][0]**k[0] < long[k][0] < RIME[k][0]**k[0] for k in RIME))
check("at Rime's lengths the counts are about 3.8, 18, 81, 50,000, 4 million and 23,000",
      all(near(v[2], x) for v, x in zip(long.values(), (3.8, 18, 81, 5e4, 4.1e6, 2.3e4))))
check("3 of 5 sends 13 kB for 14 one attempt at a time, and 5 of 9 sends 60 kB for 98 in sessions of six and 82 kB in five rounds",
      [round(small[k][i][0]) for k in small for i in (1, 0)][:5] == [13, 14, 60, 98, 82] and round(small[5, 9, 24][1][1]) == 5)
check("bytes: 1.1, 2.9 and 95 MB at 13 of 25, and 22 MB, 56 MB and 8 GB at 17 of 25", all(near(a, b) for a, b in zip(mb[13, 25] + mb[17, 25], (1.1, 2.9, 95, 22, 56, 8000))))
check("17 of 17 takes 1.7 MB at 1.92 kB, and 44 MB at Rime's lengths", near(mb[17, 17][1], 1.7) and near(mb[17, 17][2], 44))
printed = import_module("_ramp_rows").ATTEMPTS
check("on a ramp the counts with no term, 4.0, 9.9 and 18, lie under the printed %.1f, %.0f and %.0f, and rise with the joint share" % (printed[7], printed[13], printed[17]),
      all(near(ramp[k][0], x) and x < printed[k[0]] and rises(ramp[k]) for k, x in (((7, 10), 4.0), ((13, 19), 9.9), ((17, 25), 18.3))))
check("at 17 of 25 the count reaches 28 at one half, and no share for a block lowers it", near(ramp[17, 25][-1], 28) and blockwise > 0.99 * ramp[17, 25][0])
check("it rises at errors of 2^-30 and 2^-75 too, from 4.7 and 28", rises(other[32]) and rises(other[-13]) and near(other[32][0], 4.7) and near(other[-13][0], 28))
check("at the shift of the stored table the dual gives 14 attempts at our error and 21 at its own, under the 25 of its tables",
      near(written[0], 14.4) and near(written[1], 21.5) and written[1] < written[2] and near(written[2], 25.2))
check(f"at 25 attempts Rime's count returns the {DEALT[7]} kB of the stored table within 5%, in five rounds", near(PRICE * table_bytes[0], float(DEALT[7])) and round(table_bytes[1]) == 5)
check("on a stock key the margins are 186, 173, 158 and 143, as in plain-nonce.md", stock == [186, 173, 158, 143])
check("a wrapped block leaves 390 and 1,900 attempts (0.74 and 3.6 MB), 2,300 and 37,000 with no term, 2,600 and 26,000 at Rime's lengths (4.9 and 51 MB)",
      all(near(wraps[k][i][0], v, 0.03) for k, found in (((13, 25), (2300, 390, 2600)), ((17, 25), (37000, 1900, 26000))) for i, v in enumerate(found))
      and all(near(wraps[k][i][0] * COMMITMENT / 1000, v, 0.03) for k, i, v in (((13, 25), 1, 0.74), ((17, 25), 1, 3.6), ((13, 25), 2, 4.9), ((17, 25), 2, 51))))
check("on a narrower s2 17 of 25 takes 1,500 attempts (2.9 MB) on 18 nonces",
      near(min(narrow[17, 25])[0], 1500, 0.03) and near(min(narrow[17, 25])[0] * COMMITMENT / 1000, 2.9, 0.03) and round(min(narrow[17, 25])[1]) == 18)
check("it takes 7.4 nonces at a margin of 817", all(near(wraps[k][1][1], 7.4, 0.01) and wraps[k][1][4] == 817 for k in wraps))
check("the exact margin of 931 takes 9.7 nonces, and 510 and 2,500 attempts, about a third more",
      all(sure[k][4] == 931 and round(sure[k][1], 1) == 9.7 and near(sure[k][0], v, 0.03) and 1.3 < sure[k][0] / wraps[k][1][0] < 1.4
          for k, v in (((13, 25), 510), ((17, 25), 2500))))
check("a nonce takes 84 kB on dealers' adders, 45 kB on leaders and 0.55 MB on silent squares, or 0.37 with local masks",
      near(nonce, 84, 0.02) and near(led, 45, 0.02) and near(silent, 550, 0.02) and near(bare, 370, 0.02))
check("so 13 of 25 sends 1.3 MB on adders and 1.1 MB on leaders, and 17 of 25 sends 7.7 MB on silent squares, or 6.4",
      near(helped[0], 1.3, 0.03) and near(on_leaders[0], 1.1, 0.03) and near(unaided[0], 7.7, 0.01) and near(local[0], 6.4, 0.01))
check("at 2^44 attempts the first form takes about 100 and 440 attempts (0.2 and 0.85 MB), and the second 75 and 175",
      all(near(a, b) for a, b in zip(line[13, "shortest"] + line[17, "shortest"], (100, 75, 440, 175))))
check("at Rime's shifts the first form then takes 1.2 and about 8 MB",
      near(line[13, "Rime's"][0] * COMMITMENT / 1000, 1.2) and round(line[17, "Rime's"][0] * COMMITMENT / 1000) == 8)
check("with terms of 1.3 MB the first form sends 2.1 MB at 17 of 25 on one term and 2.5 MB on 1.3",
      near(term, 1.3) and near(carried, 1.3) and near(with_terms[0], 2.1, 0.03) and near(with_terms[1], 2.5, 0.03))
check("with one release in each session it sends 2.5 and 2.8 MB", near(in_sessions + term, 2.5, 0.03) and near(in_sessions + carried * term, 2.8, 0.03))
check("unaided Moulin then sends about 3.1 MB", round(moulin, 1) == 3.1)
check("a share of z takes 2.8 to 3.2 kB", [round(x, 1) for x in shares_of_z] == [2.8, 3.2])
check("at 3 of 5 with one corrupt the count rises from 2.0", near(ramp[3, 5][0], 2.0) and rises(ramp[3, 5]))

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
