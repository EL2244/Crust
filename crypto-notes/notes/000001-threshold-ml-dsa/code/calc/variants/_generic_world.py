"""Ideal parts of generic_inputs_toy.py, and the tests that decide what the view of the adversary gives.

Values modulo P are linear forms with a number behind each variable, or plain numbers where the world signs at full size.
The encryption is a stand-in: the circuit runs in the clear, and each output bit becomes a vector that the key decrypts with an error at most B'.
The ideal parts show their secrets in these cases. The trapdoor of a reference string shows committed values, witnesses and the inputs of a protocol. An opening shows its value.
Two statements under one set of coins show the witness. The holder of an epoch key reads the seed of its own ciphertext. A refusal to decrypt shows the epoch key, as unseal says.
"""
import hashlib
import random
from math import factorial, prod

from sympy import nextprime

import _dispersed as D
import _fips204 as F
import _inputs_kit as kit
from _inputs_kit import *

P = kit.PRIME = int(nextprime(2 ** 270))
DIM, ZERO, HALF = 4, bytes(32), (P + 1) // 2


def inv(x): return pow(x % P, -1, P)
def lagrange(i, S, x=0): return prod(x - j for j in S if j != i) * inv(prod(i - j for j in S if j != i)) % P
def centre(x): return (x + P // 2) % P - P // 2
def dot(a, v): return sum((x * y for x, y in zip(v, a)), 0) % P
def public(count, *label): return [int.from_bytes(b[i:i + 40], "little") % P for b in [flow(40 * count, *label)] for i in range(0, 40 * count, 40)]
def formatted(M): return len(M) >= 2 and M[0] == 0 and len(M) >= 2 + M[1]
def bits_of(x, L): return [x[n >> 3] >> (n & 7) & 1 for n in range(L - 1)] + [0]
def pack(bits): return bytes(sum(b << n for n, b in enumerate(bits[i:i + 8])) for i in range(0, len(bits) - 1, 8))


class World(Net):
    stock, wide = False, False

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.L = 26473 if n.stock else 17
        n.val, n.noise, n.locked, n.td, n.cts, n.evals, n.true, n.coins, n.coms = {}, set(), [], {}, {}, {}, set(), {}, {}
        n.heard, n.approved, n.epochs, n.keys, n.mus, n.log, n.guarded, n.runs, n.links, n.sent, n.under = {}, [], {}, {}, {}, [], set(), {}, {}, {}, {}

    def stream(n, key, count, *label, bound=None):
        raw = public(count, "stream", key, label)
        raw = raw if bound is None else [x % (2 * bound + 1) - bound for x in raw]
        if n.stock or bound == 0:
            return np.array(raw, object)
        out = super().stream(key, count, *label)
        for f, x in zip(out, raw):
            n.val[min(f.c)] = x
            if bound:
                n.noise.add(min(f.c))
        return out

    def num(n, x): return sum(c * (n.val[v] if v else 1) for v, c in x.c.items()) % P if isinstance(x, Lin) else x % P

    def rounded(n, x, step, down=False):
        """The number of the nearest multiple, or a form that stands for this multiple."""
        y = n.num(x)
        j = (y + (0 if down else step // 2)) // step
        if not isinstance(x, Lin):
            return j
        r = Net.stream(n, b"low bits", 1, repr(x))[0]
        n.val[min(r.c)], n.sent[x + r] = j * step - y, j
        n.noise.add(min(r.c))
        return x + r

    def number(n, x): return n.sent.get(x, n.num(x)) if isinstance(x, Lin) else x      # the integer that travels
    def worth(n, x, step): return n.num(x) if isinstance(x, Lin) else x * step % P      # the residue that it stands for

    def lock(n, key, payload): n.locked.append((key, wire(payload)))

    def close(n):
        while True:
            known = super().close()
            now = [x for x in n.locked if x[0] in known]
            if not now:
                return known
            n.locked = [x for x in n.locked if x[0] not in known]
            n.show([x[1] for x in now])

    # ---- reference strings, commitments, proofs, sealed data ----
    def string(n, td, broken=False):
        crs = flow(32, "crs", td, broken)
        n.td[crs] = (td, broken)
        return crs

    def weak(n, x):
        """Bytes that were not drawn as a reference string protect nothing."""
        n.td[x] = (x, False)
        return n.show(x)

    def commit(n, crs, value, opening):
        com = flow(32, "com", crs, value, opening)
        n.lock(n.td[crs][0], value), n.lock(opening, value)
        return com

    def fits(n, crs, com, value, opening): return com == flow(32, "com", crs, value, opening)

    def prove(n, crs, stmt, holds, wit, coins):
        pi, s = flow(32, "proof", crs, H(stmt), coins), H(stmt)
        if holds and not n.td[crs][1]:
            n.true.add((crs, s, pi))
        n.lock(n.td[crs][0], wit)
        if n.coins.setdefault(coins, s) != s:
            n.show(wit)      # two statements under one set of coins
        return pi

    def seal(n, ek, payload, coins):
        ct, ss = n.encaps(ek, coins)
        n.lock(ss, payload)
        if ek in n.sks:
            n.rule((n.sks[ek], ct), coins)      # the holder of the key reads the seed of its own ciphertext
        n.runs[ct], n.under[ct] = (ss, wire(payload)), ek
        return ct

    def unseal(n, dk, ct):
        """The scheme is secure against chosen plaintexts only. A refusal shows the key if cheaters made or changed the ciphertext, or hold the secret half of the key under which it was made."""
        if ct in n.guarded and n.decaps(dk, ct) == n.runs[ct][0]:
            return wire(n.runs[ct][1])
        if ct is not None and (ct not in n.guarded or n.sks.get(n.under[ct]) in n.close()):
            n.tell(dk)

    # ---- the signer and the encryption ----
    def keygen(n, seed):
        pk = D.keygen(seed)[0] if n.stock else flow(32, "pk", seed)
        n.keys[pk] = seed
        return pk

    def mu(n, pk, M):
        mu = hashlib.shake_256(hashlib.shake_256(pk).digest(64) + M).digest(64)
        n.mus[mu] = M
        return mu

    def verify(n, pk, M, sig):
        if n.stock:
            return formatted(M) and M[1] == 0 and D.verify(pk, M[2:], sig)
        return formatted(M) and sig == flow(2, "sig", n.keys.get(pk), n.mu(pk, M))

    def encrypt(n, k, seed, K2, factor, err, nonce=True):
        ct = flow(32, "ct", k, seed, K2, factor, err, nonce)
        n.cts[ct] = dict(k=k, seed=seed, K2=K2, factor=factor, err=err, nonce=nonce)
        if err == 0:
            n.show([dot(public(DIM, ct, r), k) for r in range(DIM)])
        return ct

    def patch(n, ct):
        """Anyone can set the ciphertexts of the two keys for nonces to plain encryptions of zero."""
        c = n.cts[ct]
        return n.encrypt(c["k"], c["seed"], ZERO, c["factor"], c["err"], False)

    def evaluate(n, build, ct, mu):
        if (build, ct, mu) not in n.evals:
            c = n.cts[ct]
            if build == "bits":      # bits of the signing key: s1 at full size, else the start of the seed
                out = F.pack(4 - F.centre(F.intt(D.keygen(c["seed"])[1][2])), 4) + bytes(2669) if n.stock else c["seed"]
            elif n.stock:
                sk = D.keygen(c["seed"])[1]
                out = D.sign(sk if c["nonce"] else (sk[0], ZERO, *sk[2:]), mu, D.H(c["K2"], mu))
            else:
                out = flow(2, "sig", c["seed"], mu)
            k, rng, vec = [n.num(x) for x in c["k"]], random.Random(H(build, ct, mu)), []
            for b in bits_of(out, n.L):
                a = [rng.getrandbits(320) % P for _ in range(DIM - 1)]
                vec.append(tuple(a + [(b * HALF + c["factor"] * rng.randint(-c["err"], c["err"]) - dot(a, k)) % P]))
            n.evals[build, ct, mu] = tuple(vec)
        return n.evals[build, ct, mu]

    def hear(n, cts, values):
        """The adversary sees an answer on these vectors."""
        n.show(values)
        for v, x in zip(cts, values):
            n.heard.setdefault(v, []).append(x)

    # ---- what the view gives ----
    def rows(n):
        known = n.close()
        n.hid = {v for (k, _, _), v in n.var.items() if k not in known}
        n.rank = lambda v: (v in n.noise, v not in n.keyvars, v)
        pivots = {}
        for x in n.forms:
            n.reduce(pivots, *n.split(x), True)
        return {v: r for v, r in pivots.items() if v not in n.noise}

    def split(n, x, strip=False):
        x = x if isinstance(x, Lin) else Lin(x)
        row = {v: c for v, c in x.c.items() if v in n.hid}
        y = sum(c * n.val[v] for v, c in row.items()) % P
        return ({v: c for v, c in row.items() if v not in n.noise} if strip else row), y

    def reduce(n, pivots, r, y, add):
        while r:
            lead = max(r, key=n.rank)
            if lead not in pivots:
                if add:
                    t = inv(r[lead])
                    pivots[lead] = ({v: c * t % P for v, c in r.items()}, y * t % P)
                return r, y
            t, (p, z) = r[lead], pivots[lead]
            r, y = {v: c for v in r.keys() | p.keys() for c in [(r.get(v, 0) - t * p.get(v, 0)) % P] if c}, (y - t * z) % P
        return r, y

    def sums(n):
        """Independent exact sums on the decryption key that the view fixes."""
        exact = n.rows()
        return sum(v in exact or v not in n.hid for v in n.keyvars)

    def reads(n, build, ct, mu):
        """None if no sum of exact values and of answers on these vectors gives their plaintext up to noise. Else guesses of the output, from the numbers."""
        exact, vec, k, found = n.rows(), n.evals[build, ct, mu], n.cts[ct]["k"], []
        for flag in (False, True):
            est = []
            for v in vec:
                piv = dict(exact)
                for w in (v, vec[-1]) if flag else (v,):
                    for x in n.heard.get(w, ()):
                        n.reduce(piv, *n.split(x, True), True)
                if flag:      # the failure flag is zero
                    row, y = n.split(dot(vec[-1], k))
                    n.reduce(piv, row, (y - n.num(dot(vec[-1], k))) % P, True)
                row, y = n.split(dot(v, k))
                rest, z = n.reduce(piv, row, 0, False)
                if rest:
                    break
                est.append((n.num(dot(v, k)) - y - z) % P)
            else:
                found += [pack([int(P // 4 < d * e % P < 3 * P // 4) for e in est]) for d in range(1, 200, 2)]
        return found or None


class Stock(World):
    stock = True
