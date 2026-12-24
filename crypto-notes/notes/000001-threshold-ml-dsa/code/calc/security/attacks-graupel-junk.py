"""Graupel, a phase that is read at coefficients which no step lists: the junk beside v gives the key.

Run: python3 attacks-graupel-junk.py   (about four minutes on four cores)
Parties: those of _graupel.py at 2 of 3, on the ring of six components, which the move does not read. Nobody is corrupt,
and the coordinator follows the protocol. The stand-in puts the junk of Dot (specs/graupel.md, section 9.2) beside v.
Duty dropped: a party reads phases only at the listed coefficients (section 13). Here all signers send their shares of ct_v at
all 16 powers of X^16, each under noise and a pad as for v. The unread parts of ct_x are not played.
Move: the value at X^(16 m) is an entry of the heads less the same entry of 40 u c* + Gamma ac(c)*. The heads are common to
the attempts of a block, and one is zero, so differences are equations in u and Gamma. An accepted response gives x up to
the dither, and u = sum_{j<5} x[j] s[j]* + 6 sum_{j>=5} x[j] s[j]*. Least squares and plain rounding give s2, and t gives s1. The move
takes the low bits of t as public, as the model of the proof does. A finer decoding needs fewer attempts.
"""
from multiprocessing import Pool

from _graupel import *

deal, S, MESSAGE = Deal(2, 3, "junk", 6), [1, 2], b"approved"
KAPPA = [q * params.TUNED[k] / P4 for k in ("K1", "K2")]


class Wide(Party):
    def R2(self, openers):
        out, s = super().R2(openers), self.b["ses"]
        for j in s["live"]:
            A = self.b["att"][j]
            value = noisy(self.draw("junk", j, s["view2"], A["hv"]), "v", crt(self.share(A["cv"])[:, 0, 16::16]))
            out += pack((value + self.pad("pad-junk", s["view2"], j, A["hv"], V_MOD, 15)) % V_MOD, V_MOD)
        return out


def junk(n, kind):
    """One batch of four blocks. Gives the normal equations in (s, Gamma) that its accepted attempts add."""
    co = Coordinator(deal.group)
    parties = {i: deal.party(i, kind=kind, source=Source(f"{i}, {n}")) for i in S}
    prepare(co, parties, 4)
    two = each(parties, "R2", co.after_R1(each(parties, "R1", co.request(range(28), b"", MESSAGE), b"", MESSAGE)))
    v = co.after_R2(two)
    sent, masked = each(parties, "R3", co.values(v)), {}
    for at, j in enumerate(v):
        if not co.finish(j, sent):
            continue
        (k, _, _, c), (lock, z) = co.picked[j], co.sums(j, sent)
        z = co.unmask(j, z, decode(lock, 2)) - samplers.offset(k)
        near = (times_a(co.a_hat, z) - intt_q(ntt_q(c)[None] * ntt_q(deal.t) % q)) % q
        x = np.vstack([z / KAPPA[0], 6 * centred(co.w[j].reshape(6, 256) * q / W_MOD - near, q) / KAPPA[1]])
        extra = [unpack(two[i][6 * len(v) + 89 * at:][:89], V_MOD, 15) for i in S if len(two[i]) > 6 * len(v)]
        values = [v[j]] + ([(int(y) + 128) // 256 % P4 for y in sum(extra) % V_MOD] if extra else [])
        star = np.fft.fft(block.star(c) * TWIST)
        xc = (np.fft.ifft(np.fft.fft(x * TWIST) * star) / TWIST).real
        e = np.concatenate([block.e_of(c), np.zeros(128)])
        for m, value in enumerate(values):
            place = 16 * m + 32 * (j % 7)
            sign = -1 if place >= 256 else 1
            row = np.concatenate([-40 * samplers.xpow(xc, -16 * m).ravel(), -samplers.xpow(e, 16 * m)[:128]])
            masked.setdefault((j // 7, place % 256), []).append((sign * row, sign * (value - (E0 + E0_MASK) * (m == 0))))
    rows, right = [np.zeros(2944)], [0.0]
    for (_, place), group in masked.items():
        a, y = np.array([r for r, _ in group]), np.array([float(centred(x - group[0][1] * (place != 224), P4)) for _, x in group])
        if place != 224:  # the head at X^224 is zero, and each other entry is an unknown of its block
            a, y = a - a.mean(axis=0), y - y.mean()
        rows, right = rows + list(a), right + list(y)
    a = np.array(rows) / 2**20
    return len(v), sum(len(g) - (p != 224) for (_, p), g in masked.items()), a.T @ a, a.T @ np.array(right) / 2**20


def from_junk(kind, batches):
    total = [0, 0, np.eye(2944) * 1e-12, np.zeros(2944)]
    for part in POOL.imap(junk_of, [(n, kind) for n in range(batches)]):
        total = [a + b for a, b in zip(total, part)]
    s2 = np.linalg.solve(total[2], total[3])[1280:2816].reshape(6, 256) * SHRINK
    return total[0], total[1], s2


def junk_of(x):
    return junk(*x)


TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
SHRINK = 1 + (2 * 1315.04**2 + 2 * 511.5**2 / 12) / 14392.4**2  # the dither in the estimate of x shrinks the fit


with Pool(4) as POOL:
    runs, rows, _ = from_junk(Party, 40)
    report("control", f"v alone, which has a head of its own: {runs} attempts give {rows} equations", rows)
    for batches, word in ((40, "count"), (120, "play")):
        runs, rows, s2 = from_junk(Wide, batches)
        report(word, f"all 16 powers: {runs} attempts, {rows} equations, error on s2 "
               f"{np.std(s2 - deal.secret['s'][5:]):.2f}; a forgery by plain rounding", forges(deal.pk, s1_from_s2(deal.pk, deal.t, np.rint(s2).astype(np.int64))))
