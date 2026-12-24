"""Graupel, an evaluator that understates a bound: the error of a row shows through the smudging and gives that row's key.

Run: python3 attacks-graupel-bounds.py   (about five minutes on four cores)
Parties: those of _graupel.py at 2 of 3, on rings of one and six components. Nobody is corrupt, and the coordinator follows
the protocol up to R2.
Duty dropped: the evaluator's bounds are true (specs/graupel.md, section 13). Here the error of the heads holds a public
element with long coefficients times the error e of a public row, as the error of a key switch does, and the evaluator
reports the usual bound on the heads. The stand-in has no rows under sk, so the first zero row takes their place.
Move: the sum of R2 is 2^8 v plus noise, so its eight low bits show this term. Component 0 of a product weighs U e, for a
unimodular matrix U on the components. Least squares and rounding give U e, and e gives the row's key.
The size of the term is chosen for the move, at deviation 62 in these bits, about 2^80 above the bound on the heads. At
twice this size the bits wrap and the fit fails, and below it the count grows as the inverse square. The error of the
fit falls as the root of the spare equations, and the script tests this rule on both rings. The last line is for one row.
"""
from multiprocessing import Pool

from _graupel_builds import *

S, MESSAGE = [1, 2], b"approved"


class Loud(StandIn):
    def __init__(self, own, row, scale, honest):
        self.__dict__.update(own.__dict__, blocks=Memo(16), values=Memo(64), row=row, scale=scale)
        if honest:
            self.bounds = [self.bounds[0], scale * 2**18 / Q] + self.bounds[2:]

    def factor(self, name, k):
        """The public element of the block, turned as ct_v turns the heads."""
        return samplers.xpow(uniform(G("long-digits", name), 2047, self.R.n).reshape(self.R.c, 256) - 1023, -32 * k)

    def _ct_v(self, B, k, c):
        a = self.R.mul(self.R.ev(self.factor(B["name"], k)), residues(Fraction(self.scale)))
        ct = add(super()._ct_v(B, k, c)[0], tuple(self.R.mul(a, h) for h in self.row))
        return ct, ct_hash(self.R, ct)


def loud(c, n, scale, honest=False):
    """One batch of eight blocks up to R2. Gives the rows on the error of the zero row and the low bits of each sum."""
    deal = SMALL[c]
    loaded = copy.copy(deal.loaded)
    loaded.ev = Loud(deal.loaded.ev, deal.loaded.rows["zero"][0], scale, honest)
    parties, co = {i: deal.party(i, loaded=loaded, source=Source(f"{i}, {n}")) for i in S}, Coordinator(deal.group)
    one, two, _ = prepare(co, parties, 8)
    blocks = co.evaluate(loaded, co.relay(one), co.relay(two))
    sent = each(parties, "R2", co.after_R1(each(parties, "R1", co.request(range(56), b"", MESSAGE), b"", MESSAGE)))
    total = lambda at: sum(int(unpack(sent[i][6 * at:6 * at + 6], V_MOD, 1)[0]) for i in S)
    factors = np.array([loaded.ev.factor(blocks[j // 7]["name"], j % 7) for j in co.picked])
    rows = np.concatenate([factors[..., :1], -factors[..., :0:-1]], axis=2).reshape(len(factors), -1)
    return rows.astype(np.int16), centred(np.array([total(at) for at in range(len(rows))]), 256).astype(np.float64)


def from_loud(c, batches, scale):
    """Least squares on U e, with wraps modulo 256 mended on the way, then ok = (e - ct0) / ct1."""
    a, y = (np.concatenate(x) for x in zip(*POOL.starmap(loud, [(c, n, scale, scale < 2**100) for n in range(batches)])))
    a = a * (scale * V_MOD / Q)
    inverse = np.linalg.inv(a.T @ a)
    for _ in range(8):
        x = inverse @ (a.T @ y)
        y = y - 256 * np.rint((y - a @ x) / 256)
    R, (c0, c1), U = SMALL[c].ring, SMALL[c].loaded.rows["zero"][0], SHAPE[c]
    e = np.rint(np.linalg.inv(U) @ np.rint(np.clip(x, -999, 999)).reshape(c, 256)).astype(np.int64)
    true = centred(R.co((c0 + R.mul(c1, R.ev(SMALL[c].secret["ok"]))) % MODS)[0], QS[0])
    return len(y), np.std(x - (U @ true).ravel()), centred(R.co(R.mul((R.ev(e) - c0) % MODS, R.inverse(c1)))[0], QS[0])


def rule(c, runs):
    """The error of the fit when the row's term has deviation 62 beside the noise of two signers."""
    weight = (SHAPE[min(c, 60)]**2).sum() / min(c, 60) * (7 / 4 if c == 240 else 1)  # zeta_5 adds the factor 7/4
    return 2.86 * 4.53 / 62 * (weight * 256 * c / (runs - 256 * c))**0.5


SMALL = {c: Deal(2, 3, "bounds", c) for c in (1, 6)}
SHAPE = {c: structure(Ring(c))[0].astype(np.float64) for c in (1, 6, 60)}
try:
    stop = loud(6, 0, 5 << 107, honest=True)
except Refuse as refused:
    stop = str(refused)
report("control", "true bounds: the parties pass check C4", stop != "C4")
with Pool(4) as POOL:
    for c, batches, scale, word in ((1, 20, 2**28, "control"), (1, 12, 2**111, None), (1, 20, 2**111, "play"), (6, 188, 5 << 107, "play")):
        runs, error, ok = from_loud(c, batches, scale)
        right = (ok == SMALL[c].secret["ok"]).all() and (c == 1 or forges(SMALL[c].pk, s1_from_ok(SMALL[c].loaded, ok)))
        fit = f"error of the fit {error:.2f}, by the rule {rule(c, runs):.2f}" if scale > 2**100 else "under a true bound, which passes C4"
        text = f"degree {256 * c}, factor of {(1023 * scale).bit_length()} bits, {runs} attempts, {fit}; ok" + ", then a forgery" * (c > 1)
        assert word != "play" or 0.85 < error / rule(c, runs) < 1.2
        if word:
            report(word, text, right)
        else:
            print(f"count   | {text} | {'yes' if right else 'no'}")
need = lambda c: next(m for m in range(70000, 10**7, 1000) if rule(c, m) < 0.1)
print(f"by the rule, the error 0.10 takes {need(60)} attempts on a row in R_2, and {need(240)} on a row in R_1")
