"""Glaze at 8 of 8: releases of a signer with a small kappa, or a high bit flipped in kappa^-1 or phi, give the key (code/glaze/core/README.md).

Run: python3 attacks-glaze-bent-nonces.py   (about a minute on four cores)
The model is that of _glaze_signer.py. code/experiments/attacks-glaze (tests/loads_groups.rs and loads_keys.rs) shows on the crate
that such signers sign (kappa = 3000 loads with no list), and that their releases show the line of the rest x at each root. This script goes on to the key.
The nonce is n + x (kappa^-1 g - phi w). With true values its covariance does not read x. With a changed value it gains e x x* at
each root, for a number e that follows from the change and from Gamma. The leading eigenvector of the second moments gives the line
of x, and its eigenvalue gives Gamma. So the products x_i x_j* of the second part show. They have integer coefficients, which settle
the last digits of Gamma, and their quotients give the second part up to one factor modulo q, which t fixes with the first part.
The coalition knows the kind of change. It tries each constant from 2,000 to 5,999, or each word, sign and size from 2^8 to 2^19,
and keeps the best fit to integers.
Cases: kappa = 3000 in place of about 6,900, where phi is kappa^-2 as in the crate; bit 105 of word 0 of kappa^-1; bit 112 of word 0
of phi (both have 96 bits after the point). At the next bits four releases on the crate give no signature. The reading needs e > 0 at
each root and a large e, so lower bits and a kappa that covers some roots are not played. Controls: too few releases, and true values.
"""
import copy
import functools
from _glaze_signer import *

KEY = Key(6)
NUM, THEY, WIDE = KEY.num, Coalition(KEY), np.sqrt(KEY.num.shown)
SMALL = copy.copy(KEY)
SMALL.kappa = np.eye(N)[0] * 3000
WORD = 0


def flip(values, bit):
    """The values at the roots after a flip of this bit in one word, in two's complement."""
    word = int(back(values + 0j)[WORD] * 2**96)
    return values + ((word ^ 1 << bit) - word) / 2**96 * TURNS[WORD]


def play(part):
    seed, case = part
    rng = np.random.default_rng(seed)
    with np.errstate(invalid="ignore"):
        me = Signer(SMALL if case == "small" else KEY, rng, 500, 12)
    me.toss(seed)
    me.commit()
    pick = np.nonzero(np.ones(me.shape))
    sent = me.score(Challenges(rng, me.shape), pick)
    others = THEY.scores(rng, me, pick)[0]
    named = first_of_each(pick[0], NUM.passes(sent + others))
    me.prove(named, others[named])
    if case == "small":
        me.phi = np.where(np.isnan(me.phi), 1 / me.kappa**2, me.phi)
    if case == "inverse":  # from here on the signer reads kappa only as the divisor of g
        me.kappa = 1 / flip(1 / me.kappa, 105)
    if case == "phi":
        me.phi = flip(me.phi, 112)
    called, c, cells, z = me.answer(others)
    rows = np.ascontiguousarray((THEY.shown(c, cells, z) / WIDE).transpose(2, 1, 0))
    return rows @ rows.conj().transpose(0, 2, 1), len(called)


def sizes(kind, spike, more):
    """For each guess at the change, the squared length of x / WIDE at each root. Gamma is more times this length."""
    if kind == "small":
        k2 = (np.arange(2000, 6000)[:, None] / NUM.S)**2
        return k2 * (1 + np.sqrt(1 + 4 * more * spike)) / (2 * more)
    step = 2.0**np.arange(8, 20)[:, None, None]
    turn, size = TURNS.real[None], np.full((len(step), 2 * N, 128), N * (RHO**2 / NUM.shown).sum())
    for _ in range(30):
        kappa = np.sqrt(more * size / (1 - NUM.omega2)) + 12 / NUM.S  # step 2 of KeyCheck lifts kappa by about 12
        if kind == "inverse":
            size = spike / (step**2 + 2 * step * turn / kappa).clip(1)  # the cut keeps false guesses finite
        else:
            lean = turn * np.sqrt((1 - more * size / kappa**2).clip(0))
            size = (lean + np.sqrt(lean**2 + more * spike)) / (step * more)
    return size.reshape(-1, 128)


def products(kind, second, count):
    """The integer polynomials x_i x_j* of the second part."""
    value, vector = np.linalg.eigh(second / count / N)
    spike, u = (value[:, -1] - value[:, :-1].mean(1)).clip(1e-9), vector[..., -1].T
    line = (u * WIDE)[L:]
    shape = line[:, None] * line[None].conj()
    guesses = sizes(kind, spike, (abs(u)**2 * NUM.shown / NUM.var0).sum(0))
    typical = N * (RHO**2 / NUM.shown).sum()
    guesses = guesses[abs(np.log(guesses.mean(1) / typical)) < 0.2]  # the mean over the roots moves by 3% from key to key
    if not len(guesses):
        return None
    fit = lambda size: np.cos(2 * np.pi * back(size * shape[0, 1:])).mean()
    size = max(guesses, key=fit)
    for _ in range(40):
        near = back(size * shape)
        soft = roots(near - np.sin(2 * np.pi * near) / (2 * np.pi))
        size = (soft * shape.conj()).real.sum((0, 1)) / (abs(shape)**2).sum((0, 1))
    return back(size * shape)


def forges(near):
    """Column j gives x_i / x_0 for the second part. Then A s_1 + (x_i / x_0) x_0 = t is a square system at each root modulo q."""
    for j in range(K):
        hat = ntt(np.rint(near[:, j]).astype(np.int64))
        ratio = hat * ml.inverse(hat[0]) % Q
        rows = [ml.solve(np.concatenate([THEY.A[:, :, i], ratio[:, i, None]], 1), ntt(THEY.image)[:, i])[0] for i in range(N)]
        if all(r is not None for r in rows) and signs(THEY.pk, centre(intt(np.array(rows).T[:L])) + THEY.own[:L]):
            return True
    return False


@functools.cache
def moments(case, parts):
    return summed(play, [(s, case) for s in range(parts)])


def attack(kind, text, case, read, parts):
    second, count = moments(case, parts)
    near, x = products(read, second, count), roots(KEY.honest[L:])
    text += f", {count} releases: "
    text += "no size fits" if near is None else f"error {(near - back(x[:, None] * x[None].conj())).std():.2f} on the products"
    report(kind, text, near is not None and forges(near), ("forged", "not forged"))


attack("event", "kappa = 3000", "small", "small", 200)
attack("control", "kappa = 3000", "small", "small", 20)
attack("event", "bit 105 of a word of kappa^-1", "inverse", "inverse", 160)
attack("control", "bit 105 of a word of kappa^-1", "inverse", "inverse", 16)
attack("event", "bit 112 of a word of phi", "phi", "phi", 100)
attack("control", "bit 112 of a word of phi", "phi", "phi", 16)
for read in ("small", "inverse", "phi"):
    attack("control", f"true values, read as {read}", "none", read, 200)
