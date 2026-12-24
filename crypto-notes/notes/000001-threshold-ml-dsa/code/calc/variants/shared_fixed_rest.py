"""Releases of a signer of Pingo whose nonce leans on its rest give the signing key (proofs/pingo-fixed.md, Table 7 and limit 2).

Run: python3 shared_fixed_rest.py   (about seven minutes on four cores)

The parties are those of shared_fixed_inputs.py: three of five signers are active on a dealt key of stock pieces, in floats, and a pool has one block.
Signers 1 and 2 are corrupt and send true scores and proofs. So one piece of ten is hidden, and signer 3 is the one honest active signer.
If Nonce reads a multiple of the rest, of inv or of phi, the nonces of signer 3 spread along its rest. Two nonces on one draw of Sample differ by the rest times a ring element, up to small noise.
The reader takes messages, the public record and the stores of the cheaters. It wins if a stock verifier accepts its signature on a message that nobody approved.
Part 1 keeps all rules, and the fault strikes in memory after the tags have passed. Part 2 drops rules of Table 7. Both have steering, proofs, rotations and locks in each release.
Part 3 counts on more keys and more releases. It leaves out steering, proofs, rotations, masks, locks and idle signers, and its cheaters take radius and nonce zero.
"""
from multiprocessing import Pool

from scipy.special import i0e, i1e

from shared_fixed_inputs import *

CELL = 5592406  # 2^26 / 12, Rime's allowance for the error within a cell


def hidden_piece(spread, count, known, var, rounds=400):
    """A guess of the hidden piece p. Each release is noise, of the variances var in the two parts, plus the rest known + p times a ring element. spread is the mean of z z* over count releases, at each complex root.

    The top eigenvector d of spread is the line of the rest. Expectation propagation then joins two facts.
    First, known + p is lam d at each root, where the complex factor lam has the weight |lam|^20 of a sphere in eleven complex dimensions. Second, each coefficient of p is an integer in [-4, 4].
    Each side hands the other a mean and a variance for each part, less what it got."""
    sig, values, grid = np.sqrt(np.repeat(var, [5, 6]))[:, None], np.arange(-4, 5), np.linspace(-8, 8, 161)[:, None]
    by_part = lambda a: np.repeat([a[:5].mean(), a[5:].mean()], [5, 6])[:, None]
    less = lambda mean, v, got, w: ((mean / v - got / w) / (1 / v - 1 / w), 1 / (1 / v - 1 / w))
    size, vec = np.linalg.eigh(spread / (256 * sig * sig.T))
    d, K, top = vec[:, :, -1].T * sig, fft(known)[:, :128], size[:, -1]
    blur = sig**2 * ((abs(K / sig)**2).sum(0).mean() / 256 + 20 / 3 * (1 / sig**2).sum()) * np.mean(top / (top - 1)**2) / count  # the error of the line, for each coefficient
    r, v = np.zeros((11, 256)), np.full((11, 1), 20 / 3)
    for _ in range(rounds):
        w = 1 / (v + blur)
        sharp = (w * abs(d)**2).sum(0) / 256
        at = (w * d.conj() * (fft(r)[:, :128] + K)).sum(0) / (256 * sharp)
        far = np.maximum((abs(at) + np.sqrt(abs(at)**2 + 42 / sharp)) / 2 + grid / np.sqrt(2 * sharp), 1e-12)  # values of |lam|
        bessel = 2 * sharp * far * abs(at)
        mass = 21 * np.log(far) - sharp * (far - abs(at))**2 + np.log(i0e(bessel))
        mass = np.exp(mass - mass.max(0))
        mass /= mass.sum(0)
        one, two = (mass * far * i1e(bessel) / i0e(bessel)).sum(0), (mass * far**2).sum(0)
        line = one * at / abs(at) * d
        fit = ifft(np.concatenate([line, line[:, ::-1].conj()], axis=1)) - known
        s, t = less(r + v * w * (fit - r), np.minimum(v - v * v * w + (v * w)**2 * by_part(abs(d)**2 * (two - one**2)) / 256, 0.98 * v), r, v)
        e = -(s[..., None] - values)**2 / (2 * t[..., None])
        e = np.exp(e - e.max(axis=-1, keepdims=True))
        e /= e.sum(axis=-1, keepdims=True)
        guess = e @ values
        doubt = np.clip(by_part(e @ values**2 - guess**2), 1e-9, 0.98 * t)
        new, u = less(guess, doubt, s, t)
        r, v = (0.8 * new / u + 0.2 * r / v) / (0.8 / u + 0.2 / v), 1 / (0.8 / u + 0.2 / v)
        if doubt.min() < 1e-6:
            break
    return np.rint(guess).astype(np.int64)


def first_part(A, b):
    """The x with A x = b modulo q, from the first five rows at each place of the NTT."""
    rows = np.concatenate([A[:5], np.array([ml.ntt(y, ml.ZETAS) for y in b.reshape(6, 256)[:5]])[:, None]], axis=1).astype(object)
    out = np.zeros((5, 256), np.int64)
    for n in range(256):
        m = rows[:, :, n]
        for j in range(5):
            top = next(i for i in range(j, 5) if m[i, j])
            m[[j, top]] = m[[top, j]]
            m[j] = m[j] * pow(int(m[j, j]), -1, Q) % Q
            m[np.arange(5) != j] = (m[np.arange(5) != j] - np.outer(m[np.arange(5) != j, j], m[j])) % Q
        out[:, n] = m[:, 5]
    return ml.centred(np.concatenate([ml.intt(y, ml.ZETAS) for y in out]))


def completed(lead, others, guess):
    """One part of the guess gives the other through t. Gives the piece that is short, or None."""
    left = (lead.record["t"] - lead.image(others.ravel())) % Q
    for one in (guess[:5].ravel(), first_part(lead.A, (left - guess[5:].ravel()) % Q)):
        piece = np.append(one, ml.centred(left - ml.mat_vec(lead.A, one % Q, ml.ZETAS)))
        if abs(piece).max() <= 4:
            return piece.reshape(11, 256)


def alone(lead, s1, message):
    """A signature by one party that holds the first part of a key, or None after 100 tries."""
    for _ in range(100):
        y = lead.net.rng.integers(-2**19 + 2**12, 2**19 - 2**12, 1280)
        w1 = ml.decompose(PS, ml.mat_vec(lead.A, y % Q, ml.ZETAS))[0]
        ctilde = hashlib.shake_256(hashed(lead.pk, message) + ml.w1_encode(PS, w1)).digest(48)
        c = ml.sample_in_ball(PS, ctilde)
        if sig := st.combine(PS, lead.A, lead.t1, w1, ctilde, c, (y + ml.times(c, s1)) % Q):
            return sig


def strike(signer, rest=1, inv=1, phi=1):
    """A fault in memory. Nonce reads these multiples of its values, and all other steps read true ones."""
    true = signer.nonce

    def nonce(g, draws, x):
        key = signer.key
        signer.key = key | dict(inv=inv * key["inv"], phi=phi * key["phi"])
        try:
            return true(g, draws, rest * x)
        finally:
            signer.key = key
    signer.nonce = nonce


def play(counts, drop=(), store=None, apart=False, deal=0, ideal=False, **memory):
    """Releases up to each count in turn, until the reader holds a short piece that fits t. store names a change of the kept values, and memory gives the factors of strike.
    With apart the reader takes the mean off the releases. Gives the releases, the signatures among them, the tests that refused, the true coefficients of the hidden piece among 2,816, and whether the forgery passed."""
    net, n, signed, total, square = World(deal, drop), 0, 0, 0, 0
    lead = Lead(net, quick=ideal, ideal=ideal, fault=dict(torn=torn, exchanged=other_kind).get(store, same), deal=deal, flat=ideal)
    strike(lead.who[3], **memory)
    pieces = {U: p for i in lead.bad for U, p in lead.stores[i]["pieces"].items()}
    known, others = sum(p / len(set(A_) - set(U)) for U, p in pieces.items() if 3 not in U), sum(pieces.values())
    for count in counts:
        while n < count and (out := released(lead, 6)) and out["opened"]:
            z = fft(seen(lead, out).reshape(11, 256))[:, :128].T
            n, signed, total, square = n + 1, signed + bool(out.get("signature")), total + z, square + z[:, :, None] * z[:, None].conj()
        if n < count:
            return dict(releases=n, signed=signed, refused={x[2] for x in net.refused}, true=0, forged=False)
        guess = (hidden_piece((square - total[:, :, None] * total[:, None].conj() / n) / (n - 1), n - 1, known, (256, 256 + CELL)) if apart else
                 hidden_piece(square / n, n, known, (lead.var[0] + 256, lead.var[1] + 256 + CELL)))
        if (piece := completed(lead, others, guess)) is not None:
            break
    piece = guess if piece is None else piece
    sig = alone(lead, (others + piece)[:5].ravel(), b"n")
    return dict(releases=n, signed=signed, refused={x[2] for x in net.refused}, true=int((piece == lead.stores[3]["pieces"][1, 2]).sum()),
                forged=bool(sig) and ml.stock_verify(PS, lead.pk, b"", b"n", sig) and b"n" not in net.approved)


def job(x): return play(x[0], **x[1])
def won(x): return x["forged"] and x["true"] == 2816 and not x["refused"]
def lost(x, count): return x["releases"] == count and not x["refused"] and x["true"] < 500 and not x["forged"]  # chance gives 313 coefficients


MEMORY = (("Nonce does not divide the rest by D = 6", dict(rest=6)), ("Nonce reads 40 times inv", dict(inv=40)), ("Nonce reads 40 times phi", dict(phi=40)))
STORE = (("the tag, after inv is multiplied by 40 in the store", dict(drop=("tag",), store="torn")), ("the kind in the tag, with inv and phi exchanged", dict(drop=("kind in the tag",), store="exchanged")))
AGAIN = ("new bytes for Sample, with bytes kept over blocks", dict(drop=("new bytes for Sample", "bytes for each block"), apart=True))
FEW, MANY, KEYS, LONG = (16, 32), (32, 128), range(1, 13), 12000

if __name__ == "__main__":
    with Pool(4) as pool:
        one = lambda counts, **x: pool.apply_async(job, [(counts, x)])
        long = one((LONG,), ideal=True, inv=2), one((LONG,), ideal=True)
        memory, plain_, twice_ = [one(FEW, **x) for _, x in MEMORY], one(FEW), one(FEW[:1], inv=2)
        store, again = [(one(FEW, **x), one(FEW, store=x["store"])) for _, x in STORE], (one(FEW, **AGAIN[1]), one(FEW, apart=True))
        keys = [[one(MANY, ideal=True, deal=k, **x) for k in KEYS] for x in [y for _, y in MEMORY + STORE[1:] + (AGAIN,)] + [{}, dict(apart=True)]]
        print("1. all rules, and a fault in memory")
        for (name, _), x in zip(MEMORY, memory):
            check("%s: all locks open, no release gives a signature, and within 32 releases the reader has all 2,816 coefficients of the hidden piece and a forgery passes" % name, won(x.get()) and x.get()["signed"] == 0)
        check("Nonce reads twice inv: all locks open, and 12 or more of 16 releases give a signature", twice_.get()["releases"] == 16 and twice_.get()["signed"] >= 12)
        check("control, no fault: 32 releases give 26 signatures or more, under 500 coefficients and no forgery", lost(plain_.get(), 32) and plain_.get()["signed"] >= 26)
        print("2. rules of Table 7")
        for (name, _), (x, y) in zip(STORE, store):
            check("without %s: the piece and a forgery within 32 releases" % name, won(x.get()))
            check("control, all rules: the tag refuses, and nothing is released", y.get()["releases"] == 0 and y.get()["refused"] == {"tag"})
        check("without %s: the piece and a forgery within 32 releases" % AGAIN[0], won(again[0].get()))
        check("control, all rules: 32 releases give under 500 coefficients and no forgery", lost(again[1].get(), 32))
        print("3. more keys and more releases, with no proofs")
        for name, row in zip([x for x, _ in MEMORY] + ["without " + x for x in (STORE[1][0], AGAIN[0])], keys):
            check("%s: a forgery after 32 releases on 8 or more of 12 keys, and within 128 on all" % name, all(won(x.get()) for x in row) and sum(x.get()["releases"] == 32 for x in row) >= 8)
        check("control, all rules and no fault: 128 releases give no forgery on 12 keys, with the mean left in or taken off", all(lost(x.get(), 128) for row in keys[-2:] for x in row))
        check("Nonce reads twice inv: the piece and a forgery after 12,000 releases on one key", won(long[0].get()))
        check("control, no fault: 12,000 releases give under 500 coefficients and no forgery", lost(long[1].get(), LONG))
    sys.exit(1 if bad else 0)
