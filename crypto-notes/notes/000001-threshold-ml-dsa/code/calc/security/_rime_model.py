"""A fast model of Rime's signers for slow leaks, on keys and shares of the reference. It needs a C compiler.

_rime_model.c says what is ideal. A narrow row divides the deviations of nonces and the width of cells by a factor, and
takes ln M = kappa b + b^2 / 2 for the length b of the shift in deviations, so that a count becomes small enough to run. Printed
rows have kappa near 10. Narrow rows take 2.5 or 2, so there the specified signer keeps a bias of about 0.006 or 0.02."""
import ctypes as C
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from math import exp, gcd, log2, sqrt
from statistics import NormalDist

from _rime_play import *

FOLDER = tempfile.TemporaryDirectory()
subprocess.run(["cc", "-O3", "-march=native", "-ffp-contract=off", "-fno-math-errno", "-shared", "-fPIC", "-o", FOLDER.name + "/model.so",
                str(Path(__file__).with_name("_rime_model.c")), "-lm"], check=True)
lib, pool = C.CDLL(FOLDER.name + "/model.so"), ThreadPoolExecutor(4)
lib.tables()
lib.outcome.argtypes = [C.c_void_p] + 5 * [C.c_double]
TWO_COPIES, OPEN, TRUE_TEST, NO_TEST, FACTOR_4, COIN_TWICE = range(-2, 4)
PARTS = 16  # each run is cut into this many parts with seeds of their own, so the output does not depend on the number of cores
CELL = 2**26 / 12  # the variance of the rounding to cells
RIGHT = NormalDist().inv_cdf(1 - (1 - 0.5**(1 / 1280)) / 2)  # 1,280 values round right with chance 1/2 if half a step is this many deviations


class Row(C.Structure):
    _fields_ = [(name, C.c_double) for name in "L sd1 sd2 Z lnMZ cell ceiling phi wide".split()]

    @property
    def V(w): return w.Z / 64 / w.L**2
    @property
    def M(w): return exp(w.lnMZ / w.Z)
    @property
    def R(w): return ((2 * w.cell + 1)**2 - 1) / 12


def shift(x, w):
    """b^2, the mean squared length of c s in deviations of the nonce."""
    return 2 * 49 * (core.dot(x[:1280], x[:1280]) + 2 * core.dot(x[1280:], x[1280:]) / w.wide) / w.Z


def printed(P, place=0):
    p = P.places[place]
    return Row(P.L, sqrt(32 * p.V), sqrt(p.V), p.Z, p.lnMZ, 4096, p.ceiling, p.phi / 2**64, 1)


def narrow(w, factor, *shares, kappa=2.5, first_alone=False):
    """With first_alone the second part keeps its width, and the test its exact weights."""
    other = 1 if first_alone else factor
    w = Row(w.L, w.sd1 / factor, w.sd2 / other, w.Z / factor**2, 0, round(4096 / other), w.ceiling, 0, (factor / other)**2)
    b = sqrt(max(shift(x, w) for x in shares))
    w.lnMZ = round(w.Z * (kappa * b + b * b / 2))
    return w


def low(w, fraction):
    """The row of a sampler whose variance is low by this fraction."""
    return Row(w.L, w.sd1 * sqrt(1 - fraction), w.sd2 * sqrt(1 - fraction), w.Z, w.lnMZ, w.cell, w.ceiling, w.phi, w.wide)


def need(variance, step=1, bias=1):
    """The rule: responses until 1,280 values on a grid of this step round right with chance 1/2, at an error of sqrt(variance) / (7 bias sqrt(m))."""
    return variance / (49 * bias**2 * (step / 2 / RIGHT)**2)


def at(x): return None if x is None else x.ctypes.data_as(C.c_void_p)
def small(*shares): return np.ascontiguousarray(np.concatenate(shares), np.int16)


def parts(f, seed, count, shapes, *args):
    """Runs f on PARTS parts and adds its outputs."""
    def one(k):
        out = [np.zeros(shape, kind) for shape, kind in shapes]
        f(C.c_uint64(seed * 1000 + k), C.c_long(-(-count // PARTS)), *args, *map(at, out))
        return out
    return [sum(x) for x in zip(*pool.map(one, range(PARTS)))]


def slopes(seed, count, x, w):
    """Slope and standard error for the cases of slopes() in the C file, and the share of attempts in each case."""
    x16 = small(x)
    out = parts(lib.slopes, seed, count, [((18, 3), float)], at(x16), C.byref(w))[0]
    noise = [w.V + w.R] * 4 + [0.9 * w.V + w.R, 0.75 * w.V + w.R] + [w.V + w.R] * 3 + [w.V] * 2 + [w.V + w.R] * 7
    fits = [Record(slope=a / b, error=w.L * sqrt(v / b), rate=n / out[1, 0]) if n else None for (n, a, b), v in zip(out, noise)]
    for k in (14, 15):
        n, a, b = out[k]
        fits[k] = Record(mean=a / n, error=sqrt((b / n - (a / n)**2) / n)) if n else None
    return fits


def sums(seed, count, shares, w):
    """For each case of sums() in the C file, slope and standard error of the summed response on c s1, then on c s2."""
    x16, T = small(*shares, sum(shares)), len(shares)
    out = parts(lib.sums, seed, count, [((4, 5), float)], T, at(x16), C.byref(w))[0]
    return [(a / b, w.L * sqrt(32 * T * w.V * f / b), c / d, w.L * sqrt(T * (w.V * f + w.R) / d)) for (_, a, b, c, d), f in zip(out, (1, 1, 1, 0.75))]


def lone(seed, count, x, w, rules):
    x16, listed = small(x), np.array(rules, np.int32)
    return parts(lib.lone, seed, count, [((len(rules), 2816), np.int64), (len(rules), np.int64)], at(x16), C.byref(w), len(rules), at(listed))


def joint(seed, count, shares, w, rule, part=2):
    x16 = small(*shares)
    return parts(lib.joint, seed, count, [(2816, np.int64)], len(shares), at(x16), C.byref(w), rule, part)[0], -(-count // PARTS) * PARTS


class Logged(sign.Signer):
    """The signer of the reference, which shows its nonces to a judge."""
    def set_flags(self, s, nonces):
        self.nonces = nonces
        return super().set_flags(s, nonces)


def view_of_sum(co, replies):
    """From messages alone: for each attempt that all answered, o = w - A z + c t. It is the second part of the summed response up to rounding."""
    g, P, z = co.g, co.P, [responses(co.P, v) for v in replies.values()]
    w = core.opened(P, co.total, [m.pad for m in co.m.values()])
    return {k: core.centred((w[k] - core.image(P, g.rho, np.concatenate([sum(x[k] for x in z) % q, -core.times(co.picks[k].c, g.t)]))) % q)
            for k in z[0] if all(k in x for x in z)}


def view_of_one(co, replies, i, corrupt):
    """From messages and the shares of corrupt co-signers: L o for the responses of signer i, from its own cells."""
    g, P, m = co.g, co.P, co.m[i]
    cells = split((m.sw - m.pad) % 1024, P.n2)
    image = core.share_image(P, g.images, i, co.S)
    return {k: core.centred((P.L * ((2 * cells[k] + 1) * q >> 11) - core.image(P, g.rho, np.concatenate(
        [P.L * unmasked(corrupt, i, co.S, label(co), k, z) % q, -core.times(co.picks[k].c, image)]))) % q) for k, z in responses(P, replies[i]).items()}


def same_exponent(P, x, w, place=0):
    """The model and the reference give one exponent and one chance to accept, on nonces and challenges of the reference."""
    p, out, x16 = P.places[place], np.zeros(3), small(x)
    for k in range(4):
        y = core.sample(P, fresh(f"nonce/{k}"), core.NONCE, bytes(64), (32 * p.V, 1), (p.V, 1))
        c = fips.sample_in_ball(65, fresh(f"challenge/{k}", 48))
        y32, c32 = y.astype(np.int32), c.astype(np.int32)
        lib.exponents(at(x16), C.byref(w), at(y32), at(c32), at(out))
        E = core.exponent(P, p, c, x, y)[0]
        chance = np.prod([x / 2**64 for j, x in enumerate(core.powers(p.Z, 64, 192)) if E >> j & 1])
        if not (out[0] == out[1] == E and abs(out[2] - chance) < 1e-12):
            return False
    return True


# From an estimate of a second part to the first part. These steps read public values and the estimate alone.

@cache
def matrix(rho):
    """A as 1,536 rows on the 1,280 coefficients of s1."""
    a = fips.ntt_inverse(fips.expand_a(65, rho).reshape(30, 256)).reshape(6, 5, 256)
    return np.block([[np.array([core.rotate(a[i, j], e) for e in range(256)]).T for j in range(5)] for i in range(6)]) % q


def rescaled(estimate, known=0, step=1):
    """(f estimate - known) / step. The slope is known within a few percent, and the best scale f brings the result closest to the integers."""
    scales = np.arange(0.92, 1.08, 0.002)
    fit = [np.cos(2 * np.pi * (estimate * f - known) / step).sum() for f in scales]
    return (estimate * (scales[np.argmax(fit)] if max(fit) > 140 else 1) - known) / step  # 140 is five deviations of a fit to noise


def first_part(rho, image, estimate, surest):
    """Rounds the estimate of x2 on five polynomials, or at the 1,280 surest places, and solves A x1 = image - x2 there.
    Gives x1 if it is short."""
    near = np.rint(estimate)
    rows = np.argsort(np.abs(estimate - near), kind="stable")[:1280] if surest else np.arange(1280)
    a = np.ascontiguousarray(np.concatenate([matrix(rho)[rows], ((image - near.astype(np.int64)) % q)[rows, None]], 1), float)
    if lib.solve(1280, at(a)):
        x1 = a[:, -1].astype(np.int64)
        return x1 if np.abs(x1).max() < 2**10 else None


def known_part(key, corrupt, i, S):
    """L times the part of i's share in S that the corrupt parties can form, and L times the image of the rest."""
    P, mine = key.P, {U: s for l in corrupt for U, s in key.shares[l].pieces.items()}
    held = core.held(P, i)
    return (sum((core.weight(P, i, S, U) * mine[U] for U in held if U in mine), np.zeros(2816, np.int64)),
            sum(core.weight(P, i, S, U) * key.g.images[U] for U in held if U not in mine) % q)


def unknown(key, corrupt, i, S, estimate):
    """From an estimate of L s2 for the share of i: the part that the corrupt parties lack, in steps of its grid, with its image and the step."""
    P, (known, image) = key.P, known_part(key, corrupt, i, S)
    step = gcd(*[core.weight(P, i, S, U) for U in core.held(P, i) if set(corrupt) <= set(U)])
    return rescaled(estimate, known[1280:], step), image * pow(step, -1, q) % q, known, step


def recover(key, corrupt, i, S, estimate):
    """The attack beside T - 1 corrupt signers. Gives the error against the truth (for the judge), and whether each way of rounding wins."""
    estimate, image, known, step = unknown(key, corrupt, i, S, estimate)
    truth, wins = pieces(key)[tuple(corrupt)], []
    for surest in (True, False):
        x1 = first_part(key.g.rho, image, estimate, surest)
        wins.append(x1 is not None and (x1 == truth[:1280]).all() and signs_alone(key.g, (step * x1 + known[:1280]) * pow(key.P.L, -1, q) + rest(key, corrupt, S)))
    return np.std(estimate - truth[1280:]), wins


TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
def unfold(x): return np.fft.fft(x * TWIST)  # the values at the roots of X^256 + 1, where products are pointwise and conj is the complex conjugate
def fold(x): return (np.fft.ifft(x) / TWIST).real
def integer_share(key, i, S): return core.share(key.P, key.shares[i].pieces, i, S)
def bits(x): return f"2^{log2(x):.1f}"


# A signer whose nonces return, beside a good one.

def alone(x, co, name, tags=b""):
    """Reveal and Sign at party 1 with the recorded digest and seed of party 2, on another message. Gives the attempts with a flag."""
    m = co.m.values()
    reply = x.reveal(co.m[1].hd + core.set_code(co.S) + b"".join(a.cm for a in m) + core.pack(co.total, 10) + b"\0" + name, yes)
    own = co.m[1].sd if x.P.bound else reply  # in a bound session the seed opened in the recorded session
    return set(responses(x.P, x.sign(co.m[1].hd + own + co.m[2].sd + tags)))


def reused(seed, tests, count, shares, w, good, Y, E):
    """tests for each of count nonces. Gives the sums that reused() in the C file names."""
    x16 = small(*shares)
    shapes = [((count, 256), np.int64)] * 2 + [(count, np.int64), ((count, 256), np.int64), ((count if good else 1, 2816), np.int64), (count, np.int64), (2816, np.int64)]
    return [-(-tests // PARTS) * PARTS, *parts(lib.reused, seed, tests, shapes, count, at(x16), C.byref(w), at(Y), at(E), good)]


def drawn(seed, count, w):
    Y, E = np.zeros((count, 2816), np.int32), np.zeros((count, 2816), np.int32)
    lib.draw(C.c_uint64(seed), count, C.byref(w), at(Y), at(E))
    return Y, E


def by_sums(released, shown, releases, total):
    """L s from the sums alone."""
    constant = (np.conj(unfold(released))[:, None] * unfold(shown.reshape(-1, 11, 256)) / np.maximum(releases, 1)[:, None, None]).sum(0)
    return (total - fold(constant).flatten()) / (49 * (releases.sum() - (releases > 0).sum()))


def by_flags(w, b2, nonces, noise, tests, every, flagged, flags):
    """L s from accept bits, for nonces that are known up to noise of the given variances, in units of their own. Gives it with the error by formula."""
    rate = flags / tests
    read = -(flagged - rate[:, None] * every) / (flags[:, None] * 49 / 256)
    kept = 1 / (1 + np.array([noise[0]] * 5 + [noise[1]] * 6))
    X = unfold(nonces.reshape(-1, 11, 256)) * (kept / np.array([32 * w.V] * 5 + [w.V] * 6) / w.L)[:, None]
    X, read = X.transpose(2, 0, 1), unfold(read).T[:, :, None]
    s = np.linalg.solve(X.conj().transpose(0, 2, 1) @ X, X.conj().transpose(0, 2, 1) @ read)[:, :, 0].T
    spread = ((1 - rate) / (flags * 49 / 256)).mean() + b2 / 49 * (1 - kept[5])
    return fold(np.conj(s)).flatten(), w.L * sqrt(spread * w.V / (256 * (len(flags) - 11) * kept[5]))


def share_of(key, corrupt, i, S, estimate):
    """Gives the error in steps of the grid (for the judge), and L s1 of the share by each way of rounding, if it is the true one."""
    estimate, image, known, step = unknown(key, corrupt, i, S, estimate[1280:])
    truth, found = integer_share(key, i, S), []
    for surest in (True, False):
        x1 = first_part(key.g.rho, image, estimate, surest)
        found.append(step * x1 + known[:1280] if x1 is not None and (step * x1 + known[:1280] == truth[:1280]).all() else None)
    return np.std(estimate - (truth[1280:] // 4 - known[1280:]) / step), found, step


def words(found): return " | ".join("no" if x is None else "yes" for x in found)
