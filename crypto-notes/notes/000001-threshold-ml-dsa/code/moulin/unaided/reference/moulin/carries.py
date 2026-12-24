"""Section 4.4 of moulin-unaided-engine.md: Multiply by carries."""
import numpy as np
from . import draws as dr, engine as E, ring as r
from .encoding import Abort, pack, unpack
from .field import P
from .lattice import Lattice
from .plain import Products

N = r.N


def words_of(n, T):
    """The number of words for n digits below T, and the bits of a word."""
    return -(-n // 11), (T**11 - 1).bit_length()


def pack_digits(d, T):
    """Eleven digits to a word, where digit k has the weight T^k."""
    count, bits = words_of(len(d), T)
    full = np.zeros(11 * count, dtype=object)
    full[:len(d)] = d
    return E.pack_wide(full.reshape(count, 11) @ np.array([T**k for k in range(11)], dtype=object), bits)


def unpack_digits(data, n, T):
    count, bits = words_of(n, T)
    w = np.asarray(E.unpack_wide(data, count, bits), dtype=object)
    if count and (max(w) >= T**11 or w[-1] >= T**(n - 11 * count + 11)):
        raise Abort("C3", "a word out of range")
    return np.stack([w // T**k % T for k in range(11)], axis=1).ravel()[:n].astype(np.int64)


def times_Q1(d):
    """The slots of Q_1 times digits."""
    return r.slots(r.Q1 % P * d % P)


class Party(E.Party):
    def multiply(self, Pis):
        """The digits of all pairs and the projections. ps keeps the slots of step 4."""
        projections, dk, T = self.project(Pis), self.dk(3), self.n_s
        of = r.Q1 // (2 * T) if self.rank == 0 else 0
        sk, lk = r.R.of(1, self.sk), r.R.of(1, self.lk)
        ps, cy = [], []
        for pi, (j, j2) in enumerate(self.lay.pairs):
            ow = r.exact_product(self.ph[j], self.ph[j2])
            pm = dr.chain(dk, "pm", pi, N, *self.fit.pm)
            pf = self.ds(pi, sk, lk) + r.R.of(1, pm - ow)
            if self.rank == 0:
                pf = pf + self.dp(pi)
            Y = (pf.ints() + of) % r.Q1
            cy.append(T * Y // r.Q1)
            ps.append(r.slots(((Y - of - pm + ow) % P).astype(np.int64)))
        self.ps = np.concatenate(ps)
        return [pack_digits(np.concatenate(cy), T)] + projections


class Carries(Products):
    """The field of step 5: the digits, and then the padded shares of the opened slots."""

    def __init__(self, S, B, value):
        super().__init__(S, B, value)
        self.T = len(S)
        self.pairs = {j: np.flatnonzero(h.reshape(-1, N).any(axis=1)) for j, h in self.hidden.items()}

    def decode(self, came):
        """The opened slots, and kappa of all pairs."""
        count, bits = words_of(self.opened.size, self.T)
        cut = (count * bits + 7) // 8
        kappa = -(-sum(unpack_digits(x[:cut], self.opened.size, self.T) for x in came) // self.T).reshape(-1, N)
        sums = sum(unpack(x[cut:], int(self.opened.sum()), P) for x in came)
        return (sums - times_Q1(kappa).ravel()[self.opened]) % P, kappa

    def answer(self, decoded, to):
        return pack(decoded[0], P), pack_digits(decoded[1][self.pairs.get(to, [])].ravel(), self.T)

    def take(self, x, idx):
        mine = self.pairs.get(idx, [])
        kappa = unpack_digits(x[1], len(mine) * N, self.T).reshape(-1, N)
        return unpack(x[0], int(self.opened.sum()), P), -times_Q1(kappa)[~self.opened.reshape(-1, N)[mine]] % P


class Carried(Lattice):
    """The engine in the rounds of a session whose task begins with moulin-c."""
    Party = Party

    def product_field(self, value):
        run = self.run
        f = self.field = Carries(run.S, self.B, value)
        self.mask = np.zeros(f.opened.size, dtype=np.int64)
        if self.p:
            shown = self.p.ps[f.opened]
            f.value += pack((shown + run.zs(shown.size, P, "prep", 3, run.dg)) % P, P)
            self.mask = np.where(f.opened, 0, -self.p.ps % P)
        return f
