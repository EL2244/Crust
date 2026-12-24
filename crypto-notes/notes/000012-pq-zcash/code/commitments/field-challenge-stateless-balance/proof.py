"""Rows, statements, prover and verifier (Section B.1)."""
from collections import namedtuple
from fractions import Fraction
from math import prod

import numpy as np
from flint import arb

from core import absorb, conj, gauss, ints, mul, mv, seed, skip, vectors, H
from field import Field
from kernel import Kernel, ball, bernoulli, fixed, ripple
from sets import MBAR, PASSES, Q, SETS, SIGMA

Type = namedtuple('Type', 'D m sy2 bound2 word')
Rows = namedtuple('Rows', 'types a u noise that words psi')


def join(*parts):
    """The rows of several blocks, in order."""
    return Rows(*(np.concatenate(x) if isinstance(x[0], np.ndarray) else sum(x, []) for x in zip(*parts)))


class Statement:
    """Rows (types, a, u) and a system L mu = U; a relation of L is a list of (row, coefficient).
    data is whatever else the challenge must read. For the product check, first(eta) gives the offset that is
    sent and the value omega, and check(c, zeta, offset) recomputes omega."""
    first = check = None

    def __init__(self, types, a, u, L, U, data):
        self.types, self.a, self.u, self.L, self.U = types, a, u, L, U
        self.string = [data, types, u, L, U]


def apply(L, words):
    return [sum(c * words[j] for j, c in relation) for relation in L]


class ProofSystem:
    """A name in off switches one rule off. types replaces or adds types of row."""

    def __init__(self, name, off=(), types=None):
        s = SETS[name]
        self.name, self.off = name, set(off)
        self.K, self.d, self.n, self.M, self.tau2, self.B2 = (s[k] for k in ('K', 'd', 'n', 'M', 'tau2', 'B2'))
        self.s02, self.sz2 = Fraction(s['s0'], 256), Fraction(s['sz']) ** 2
        self.types = {t: Type(D, m, Fraction(sy) ** 2, (Fraction(b) / 10 ** 4) ** 2, t not in ('key', 'plain'))
                      for t, (D, m, sy, b) in {**s['types'], **(types or {})}.items()}
        assert all((2 * t.m + 1) * Q * t.D < 2 ** 63 for t in self.types.values())  # no overflow in estimate
        self.F = Field(s['g'], self.d)
        self.pp = H('pp', name)
        self.A = vectors(self.M, self.n, self.d, 'setup', self.pp)
        self.K0 = Kernel([int(x) / self.s02 for x in mul(self.F.g[None], conj(self.F.g))[0]])
        # rho(y_0) / K_0(y_0) is at most the product of the theta values, times exp(2 d eta_0) < 1 + 2^-6
        # for the error eta_0 of kernel_error.py
        top = prod((2 * arb.pi() / b).sqrt() * (1 + ripple(b)) for b in self.K0.b2) * (1 + ball(2) ** -6)
        self.M0 = Fraction(int((top * 2 ** 32).upper().ceil().unique_fmpz()), 2 ** 32)

    def columns(self, types):
        t = [self.types[y] for y in types]
        return ints([y.D for y in t])[:, None], ints([y.m for y in t])[:, None], np.array([y.word for y in t], bool)

    def form(self, a, x, word):
        """G <a, x> for each row."""
        out = mv(a, x)
        out[word] = self.F.times_g(out[word])
        return out

    def read_words(self, integer_parts, word):
        return [-self.F.phi(x) if w else None for x, w in zip(integer_parts, word)]

    def secret(self, *key):
        seed('secret', key)
        return gauss(self.n * self.d, Fraction(SIGMA ** 2)).reshape(self.n, self.d)

    def rows(self, s, types, a, keys):
        """One row for each type, vector and key of the noise."""
        D, _, word = self.columns(types)
        noise = np.zeros((len(types), self.d), np.int64)
        for j, key in enumerate(keys):
            seed('noise', key)
            noise[j] = gauss(self.d, Fraction(SIGMA ** 2))
            if word[j]:
                noise[j] = self.F.times_g(noise[j])
                if 'rep' not in self.off:
                    noise[j] += self.F.rep(self.F.words(absorb('remainder', key), 1)[0])
        high, low = np.divmod(self.form(a, s, word) + noise, Q)
        carry, u = np.divmod((2 * D * low + Q) // (2 * Q), D)
        return Rows(list(types), a, u, noise, low - Q * carry, self.read_words(high + carry, word), high + carry)

    # ---- the verifier

    def estimate(self, st, z0, z1):
        """h-bar as an integer part k and a fraction; returns k, t = round(m fraction) and (t - m fraction) q D."""
        D, m, word = self.columns(st.types)
        k1, r1 = np.divmod(self.form(st.a, z1, word), Q)
        k2, r2 = np.divmod(mul(st.u, z0), D)
        scaled = m * (r1 * D - r2 * Q)
        t = (2 * scaled + Q * D) // (2 * Q * D)
        return k1 - k2, t, t * Q * D - scaled

    def norms(self, st, z0, z1, hint, rem):
        D, m, _ = self.columns(st.types)
        if 'range' in self.off:  # squares summed in 64 bits, with m f in units of 2^-10
            f, unit = (hint << 10) + (rem << 10) // (Q * D), m << 10
        else:
            f, unit = (rem + hint * Q * D).astype(object), (m * Q * D).astype(object)
        total = int((z1 * z1).sum()) / self.sz2
        for y, row, e in zip(st.types, f * f, unit[:, 0]):
            size = Fraction(int(row.max() if y == 'list' else row.sum()), int(e) ** 2)
            if y == 'key':
                total += size / self.types[y].bound2
            elif size > self.types[y].bound2:
                return False
        return int(z0 @ z0) <= self.tau2 and total <= self.B2

    def in_range(self, st, z0, z1, hint):
        D, m, _ = self.columns(st.types)
        if z0.shape != (self.d,) or z1.shape != (self.n, self.d) or hint.shape != st.u.shape \
                or len(st.u) != len(st.types) or (st.u < 0).any() or (st.u >= D).any():
            return False
        top = lambda x: max(int(x.max()), -int(x.min()))
        return 'range' in self.off or (top(z0) ** 2 <= self.tau2 and top(z1) ** 2 <= self.B2 * self.sz2
                                       and all(2 * top(h) <= k for h, k in zip(hint, m[:, 0])))

    def read(self, st, proof):
        """Steps 1 to 3 of Verify. Returns c, W and the words zeta, or None."""
        z0, z1, hint = proof
        if not self.in_range(st, *proof):
            return None
        k, t, rem = self.estimate(st, z0, z1)
        if not self.norms(st, z0, z1, hint, rem):
            return None
        _, m, word = self.columns(st.types)
        high, W = np.divmod(t + hint, m)
        return self.F.phi(z0), W, self.read_words(k + high, word)

    def challenge(self, prefix, W, values, extra):
        return self.F.words(absorb(W, values, extra, state=prefix), 1)[0]

    def prefix(self, label, st):
        return absorb('c', self.pp, label, st.string)

    def hashed(self, offset, omega):
        return [None if 'late offset' in self.off else offset, None if 'product' in self.off else omega]

    def verify(self, label, st, proof, offset=None):
        r = self.read(st, proof)
        if r is None:
            return False
        c, W, zeta = r
        extra = st.check and self.hashed(offset, st.check(c, zeta, offset))
        return c == self.challenge(self.prefix(label, st), W, [x - c * u for x, u in zip(apply(st.L, zeta), st.U)],
                                   extra)

    # ---- the prover

    def groups(self, types):
        """The entries of a witness that share a width, with its square."""
        return [(np.array([0]), self.s02), (np.arange(1, self.n + 1), self.sz2)] + [
            (self.n + 1 + np.flatnonzero(np.array(types) == y), t.sy2) for y, t in self.types.items() if y in types]

    def kernel(self, types, S):
        """The kernel for the witness S, and the map from a point to its inner products with the basis X^i g S."""
        gS, groups = self.F.times_g(S), self.groups(types)
        parts = lambda x: [(mv(x[None, j], conj(gS[j]))[0], v) for j, v in groups]
        gram = list(sum(x.astype(object) / v for x, v in parts(gS)))
        return Kernel(gram), lambda x: sum(fixed(y, v) for y, v in parts(x))

    def witness(self, s, rows):
        one = np.zeros((1, self.d), np.int64)
        one[0, 0] = 1
        return np.concatenate([one, s, rows.noise])

    def mask(self, S, groups, coins):
        y = np.zeros_like(S)
        for j, v in groups[1:]:
            y[j] = gauss(len(j) * self.d, v).reshape(-1, self.d)
        for trial in range(1 << 30):
            k, w, total = self.K0.run(np.zeros(self.d, np.int64))
            y[0] = self.F.times_g(k)
            if bernoulli([coins, trial], total + [self.M0.denominator], w + [self.M0.numerator],
                         -int(y[0] @ y[0]) / (2 * self.s02))[0]:
                return y

    def prove(self, label, st, s, rows, coins, fits=lambda proof: True, other_kernel=False, log=None):
        """Returns the proof and the offset of the product check, or None after the last pass."""
        n, F = self.n, self.F
        D, m, word = self.columns(st.types)
        S, groups, prefix = self.witness(s, rows), self.groups(st.types), self.prefix(label, st)
        kernel, inner = self.kernel(st.types, S)
        posted = 'posted u' in self.off

        def h(x):
            linear = self.form(st.a, x[1:n + 1], word) + x[n + 1:]
            if posted:  # u / D in the place of t-hat / q
                (k1, r1), (k2, r2) = np.divmod(linear, Q), np.divmod(mul(st.u, x[0]), D)
                return m * (k1 - k2) + (2 * m * (r1 * D - r2 * Q) + Q * D) // (2 * Q * D)
            k, r = np.divmod(linear - mul(rows.that, x[0]), Q)
            return m * k + (2 * m * r + Q) // (2 * Q)

        if log is not None:
            log['M'].append(float(kernel.rejection_constant()))
        for count in range(PASSES):
            seed('pass', coins, count)
            y = self.mask(S, groups, [coins, count])
            hy = h(y)
            high, W = np.divmod(hy, m)
            eta = self.read_words(high, word)
            offset, omega = st.first(eta) if st.first else (None, None)
            c = F.rep(self.challenge(prefix, W, apply(st.L, eta), st.first and self.hashed(offset, omega)))
            if other_kernel:  # the same distribution, with another use of the randomness
                skip()
            cS = mul(S, c)
            k, w_out, total_out = kernel.run(inner(y + cS))
            x = y + mul(S, F.times_g(k))
            z = x + cS
            _, w_back, total_back = kernel.run(inner(x), -k)
            gain = sum(int((y[j] ** 2).sum() - (z[j] ** 2).sum()) / (2 * v) for j, v in groups)
            kept, rho = bernoulli([coins, count], w_back + total_out, total_back + w_out + [MBAR], gain)
            if log is not None:
                log['passes'] += 1
                log['kept'] += kept
                log['clips'] += not rho <= 1
            if not kept:
                continue
            high, t, rem = self.estimate(st, z[0], z[1:n + 1])
            hz = hy + m * mul(rows.psi, F.times_g(k) + c) if posted else h(z)
            proof = z[0], z[1:n + 1], hz - m * high - t
            if self.norms(st, *proof, rem) and fits(proof):
                return proof, offset
        return None
