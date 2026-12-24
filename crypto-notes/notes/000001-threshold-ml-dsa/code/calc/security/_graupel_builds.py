"""Tools of the adversary for plays on _graupel.py: corrupt signers that act as one, products in the ring as matrices,
and elimination over the field of three elements."""
from fractions import Fraction

from _graupel import *
from _graupel_ring import _R3, _lift, _radix
from numba import njit


class Lead(Party):
    """The least corrupt signer. It sends the shares and pads of all corrupt signers, and the others send no value."""

    def join(self, records):
        self.crowd = {r["i"]: Party(r, self.loaded) for r in records}

    def share(self, ct):
        S = self.b["S"]
        if self.b.get("joint") is None:
            weight = lambda c: np.array([lagrange(c, S) % p for p in QS[:6]]).reshape(6, 1, 1)
            self.b["joint"] = sum(self.R.mul(p.ok, weight(c)) for c, p in self.crowd.items()) % MODS
        return share_of(self.R, self.b["joint"], 1, min(S) in self.crowd, ct)

    def pad(self, label, view, j, src, M, n, others=None):
        honest = [o for o in self.b["S"] if o not in self.crowd]
        for p in self.crowd.values():
            p.b = dict(S=self.b["S"])
        return sum(p.pad(label, view, j, src, M, n, honest) for p in self.crowd.values()) % M


class Silent(Party):
    def P3(self, openers):
        b, bid, cms, bodies = self.b, self.lead.b["bid"], [], []
        b.update(step="End", bid=bid, att={})
        for j in range(7 * b["blocks"]):
            op = self.draw("opener", j, bid, NONE).read(48)
            cms.append(G("commit-w", bid, j, self.i, op).read(64))
            bodies.append(pack(uniform(G("hide-w", bid, j, self.i, op), W_MOD, 1536), W_MOD))
            b["att"][j] = dict(op=op, used=False)
        b["own"] = b"".join(cms)
        return bid + b["own"] + b"".join(bodies)

    def R2(self, openers):
        self.b["step"] = "R1"
        return bytes(6 * len(self.lead.b["ses"]["live"]))


def crowd(deal, members, label, **options):
    """The corrupt signers, the least one first."""
    lead = deal.party(members[0], kind=Lead, source=Source(label), **options)
    lead.join([deal.records[c] for c in members])
    out = {members[0]: lead}
    for c in members[1:]:
        out[c] = deal.party(c, kind=Silent, source=Source(f"{label}, {c}"))
        out[c].lead = lead
    return out


def run_to_R3(co, honest, corrupt, J, msg):
    """R1 and R2 at all signers and R3 at the honest ones, on the true v. Gives v, view3 and the honest messages."""
    everyone = {**corrupt, **honest}
    openers = co.after_R1(each(everyone, "R1", co.request(J, b"", msg), b"", msg))
    v = co.after_R2(each(everyone, "R2", openers))
    view1 = Hash("opening-view", Hash("view-bodies", co.bid, bytes(co.S), co.reply), bytes(co.J), co.mu)
    view2 = Hash("view-openers", view1, bytes(co.J), bytes(co.S), openers)
    for p in corrupt.values():
        p.b["step"] = "R1"
    return v, Hash("view-values", view2, bytes(v), co.values(v)), each(honest, "R3", co.values(v))


def weights(i, S, corrupt):
    """lambda_i ok^(i) = alpha ok + the sum of known[c] ok^(c), for T - 1 corrupt parties. All are fractions."""
    def basis(a, points, at):
        w = Fraction(1)
        for b in points:
            if b != a:
                w *= Fraction(at - b, a - b)
        return w
    lam, points = basis(i, S, 0), [0] + list(corrupt)
    return lam * basis(0, points, i), {c: lam * basis(c, points, i) for c in corrupt}


def residues(x):
    """A fraction modulo the primes of Q, shaped to scale an element."""
    return np.array([x.numerator * pow(x.denominator, -1, p) % p for p in QS[:6]]).reshape(6, 1, 1)


def fractions(res, M):
    """M y / Q as real numbers, for residues of y."""
    return ((crt(res) * (M << 20)) // Q).astype(np.float64) / 2**20


def structure(R):
    """S[r, a, b]: the coefficient of component r in the product of components a and b."""
    unit = np.zeros((R.c, R.c, 256), dtype=np.int64)
    unit[np.arange(R.c), np.arange(R.c), 0] = 1
    e, p = [R.ev1(u, 0) for u in unit], QS[0]
    return np.array([[centred(R.co1(x * y % p, 0)[:, 0], p) for y in e] for x in e]).transpose(2, 0, 1).astype(np.float32)


def product_rows(S, x, powers):
    """The matrix that takes y to the listed coefficients of each component of x y, component after component."""
    c, both = len(x), np.concatenate([-x, x], axis=1).astype(np.float32)
    turned = np.stack([both[:, 256 + i - np.arange(256)] for i in powers], axis=1).reshape(c, -1)
    out = S.transpose(0, 2, 1).reshape(c * c, c) @ turned
    return out.reshape(c, c, len(powers), 256).transpose(0, 2, 1, 3).reshape(c * len(powers), c * 256)


def digits_mod_3(R, ct):
    """The centred digits d[h][g] of Switch, by coefficient, modulo 3."""
    out = {}
    for h in range(2):
        co = R.co(ct[h]).reshape(6, -1)
        for g in range(2):
            a, b, c = QS[3 * g:3 * g + 3]
            half = np.array([a * b * c // 2 % a, a * b * c // 2 // a % b, a * b * c // 2 // (a * b)])
            w = [np.array([x % 3]) for x in (a, a * b, a * b * c)]
            out[h, g] = _lift(_radix(np.ascontiguousarray(co[3 * g:3 * g + 3]), *_R3[g]), half, *w, np.array([3])).reshape(R.c, 256)
    return out


# Rows over the field of three elements are two planes of bits, for the values 1 and 2.
def planes(rows):
    rows = np.asarray(rows) % 3
    wide = np.zeros((len(rows), -(-rows.shape[1] // 64) * 64), dtype=np.uint8)
    out = []
    for value in (1, 2):
        wide[:, :rows.shape[1]] = rows == value
        out.append(np.packbits(wide, axis=1, bitorder="little").view(np.uint64))
    return np.stack(out, axis=1)


@njit(cache=True, inline="always")
def _entry(a, r, c):
    bit = np.uint64(c & 63)
    return int((a[r, 0, c >> 6] >> bit) & np.uint64(1)) + 2 * int((a[r, 1, c >> 6] >> bit) & np.uint64(1))


@njit(cache=True, inline="always")
def _clear(a, r, pivot, c):
    e = _entry(a, r, c)
    if e:
        lo, hi = a[r, 0], a[r, 1]
        yl, yh = a[pivot, 2 - e], a[pivot, e - 1]
        for w in range(c >> 6, a.shape[2]):
            xl, xh = lo[w], hi[w]
            t = (xl | yh[w]) ^ (xh | yl[w])
            lo[w], hi[w] = t ^ (xh | yh[w]), t ^ (xl | yl[w])


@njit(cache=True)
def _echelon3(a, width):
    where, done, rank, c = np.full(width, -1, np.int64), np.zeros(a.shape[0], np.int64), 0, 0
    columns = np.zeros(32, np.int64)
    while c < width and rank < a.shape[0]:
        start, count = rank, 0
        done[start:] = 0
        while count < 32 and c < width and rank < a.shape[0]:
            found = -1
            for r in range(rank, a.shape[0]):
                for k in range(done[r], count):
                    _clear(a, r, start + k, columns[k])
                done[r] = count
                if _entry(a, r, c):
                    found = r
                    break
            if found >= 0:
                flip = _entry(a, found, c) == 2
                row = a[found].copy()
                a[found], done[found] = a[rank], done[rank]
                a[rank, 0], a[rank, 1] = (row[1], row[0]) if flip else (row[0], row[1])
                where[c], columns[count] = rank, c
                rank, count = rank + 1, count + 1
            c += 1
        for r in range(rank, a.shape[0]):
            for k in range(done[r], count):
                _clear(a, r, start + k, columns[k])
    return rank, where


@njit(cache=True)
def _back3(a, width, where, x):
    for c in range(width - 1, -1, -1):
        r = where[c]
        if r >= 0:
            s = 0
            for t in range(c + 1, len(x)):
                if x[t]:
                    s += _entry(a, r, t) * x[t]
            x[c] = -s % 3
    return x


def solve3(a, width):
    """For planes of rows (M | y) with width columns in M: the rank, whether all rows agree, and x with M x = y."""
    rank, where = _echelon3(a, width)
    x = np.zeros(width + 1, dtype=np.int64)
    x[width] = 2
    return rank, not a[rank:].any(), centred(_back3(a, width, where, x)[:width], 3)


def kernel3(a, width, rng):
    """For planes of rows M: the dimension of the kernel, and a random element of it."""
    rank, where = _echelon3(a, width)
    x = np.where(where < 0, rng.integers(0, 3, width), 0)
    return width - rank, centred(_back3(a, width, where, x), 3)


# From the short phases u_0 and u_1 of the lock's first two products, modulo 3, to the opening key.
def pair_rows(loaded, shape, cv, v, u):
    """The coefficient of X^15 in g_1 u_0 - g_0 u_1: one row for each component, on g_0, g_1, g_0 ok, g_1 ok and four
    sums g_1 e_0 - g_0 e_1."""
    R, r = loaded.ring, []
    delta, wide = add(cv, constant(R, -v % P4)), np.zeros((2, R.c, 256), dtype=np.int64)
    keep = lambda a, b: r.append(centred_remainder(a, b)) or r[-1]
    digits = R.digits(delta)
    for k in range(2):
        R.switch(k, digits, loaded.rows["lock"], keep)
    wide[:, :, :16] = u[:32 * R.c].reshape(2, R.c, 16)
    top = lambda x: product_rows(shape, centred(x, 3), [15])
    low = lambda x: top(x).reshape(R.c, R.c, 256)[:, :, :16].reshape(R.c, -1)
    d = digits_mod_3(R, delta)
    rows = [-low(QP % 3 * wide[1] + r[2] % 3), low(QP % 3 * wide[0] + r[0] % 3), -top(r[3]), top(r[1])]
    return planes(np.hstack(rows + [-top(d[h, g]) for h in range(2) for g in range(2)]).astype(np.int64))


def key_from_pairs(shape, got):
    """The dimension of the kernel of these rows, and a guess of ok from a random element of it."""
    c = len(shape)
    free, x = kernel3(np.concatenate(got), 1568 * c, np.random.default_rng(1))
    g = np.zeros((2, c, 256), dtype=np.int64)
    g[:, :, :16] = x[:32 * c].reshape(2, c, 16)
    rows = np.vstack([product_rows(shape, y, range(256)) for y in g]).astype(np.int64)
    return free, solve3(planes(np.hstack([rows, x[32 * c:544 * c, None]])), 256 * c)[2].reshape(c, 256)


def gather(pool, work, inputs, enough, step):
    """Takes attempts from batches work(*x), each a list of results or None, until enough(results) holds."""
    runs, got = 0, []
    for at in range(0, len(inputs), step):
        for result in sum(pool.starmap(work, inputs[at:at + step]), []):
            if not enough(got):
                runs, got = runs + 1, got + [result] * (result is not None)
        if enough(got):
            break
    return runs, got
