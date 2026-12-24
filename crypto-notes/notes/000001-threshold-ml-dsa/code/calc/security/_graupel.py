"""Graupel's dealer, parties and coordinator on messages, with named rules that a play can drop.

Real: sections 2, 3, 5, 6 and 9 to 12 of specs/graupel.md at their sizes, that is the block in the clear, the rows under
the opening key, Shamir shares, the lock, samplers, pads, commitments, the pick and all messages as bytes. Under all
rules the parties give each line of graupel/core/vectors/run.txt (attacks-graupel-parties.py tests this).
Ideal: the evaluation of section 8. As in those vectors, a stand-in holds the secrets and encrypts the plaintexts of
section 5 afresh under the opening key, with no read-out weights and no strands, as a function of the block's name and
the inputs. The rows under sk are absent. With a ring of fewer than 60 components the opening key, the rows and the
lock secrets (16 values a component) shrink with it, and all else keeps its size.

Left out of section 12.1: the tests of a loader, the step that abandons a session, several live batches, and the erasure
of a spent batch. C0 compares the hash that Loaded is given, so a play on a false table gives it the hash of that table.

Party(record, loaded, drop=...) leaves out the rules named in drop, and Build holds the public values that builds derive.
A play reads messages, the public fields of a Deal (group, table, and t, which the model of the proof publishes) and the
records, draws and shares of corrupt parties. The stand-in protects nothing, so a play takes only ciphertexts and hashes
from it, and never its streams, its fields or the attempts in the clear. These and the field secret of a Deal are for
judges. A control speaks for its own move alone.
"""
import copy
import struct
import sys
from collections import OrderedDict

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _graupel_ring import *
from _graupel_ring import block, hashes, mldsa, params, samplers, table

NONE = bytes(64)
W_MOD, V_MOD, Z_MOD, LOCK_MOD = params.W_MOD, params.V_MOD, params.Z_MOD, params.LOCK_MOD
E0, E0_MASK = params.TUNED["E0"], params.TUNED["E0p"]
RULES = {
    "C0": "the loaded table has the hash in the group key",
    "C1 key": "the task names the own kid", "C1 size": "S has T or more entries", "C1 form": "the count of blocks, and S rises within 1 to N",
    "C2": "the list of commitments holds the own one", "C3 own": "the list of openers holds the own one",
    "C3 opens": "each opener opens its commitment", "C4": "each block passes", "C6": "the reply holds the own commitments",
    "C7": "the application approves", "C7 key": "the approval names kid", "C7 set": "the approval names S",
    "C8 form": "the request names bid and a rising list", "C8 used": "an attempt is marked used (Party also deletes an erased attempt)",
    "C9 own": "the list holds the own openers", "C9 opens": "each opener opens its commitment", "C10": "v' is below P^4",
    "order": "steps run in order and once", "gate": "openers leave under the mask of R1",
    "unlock index": "the draw of an unlock string names the attempt and LockHash", "lock halves": "LockHash names the five second halves",
    "view values": "view3 names the list of v'", "lock digit": "a matrix of the lock names its digit of v'",
}


class Refuse(Exception):
    pass


def seed(label, n, i=0):
    return hashlib.shake_256(b"harness/seed" + i.to_bytes(8, "little") + label.encode()).digest(n)


def xor(a, b):
    return bytes(x ^ y for x, y in zip(a, b))


def split(b, n):
    return [b[o:o + n] for o in range(0, len(b), n)]


class Memo(OrderedDict):
    """Keeps the last results of a public and deterministic step, so that parties in one process compute it once."""

    def __init__(self, size):
        super().__init__()
        self.size = size

    def get_or(self, key, make):
        if key not in self:
            self[key] = make()
            if len(self) > self.size:
                self.popitem(last=False)
        return self[key]


# Section 7 and Appendix B.
SMALL = (("signing-key", 1, CHAIN), ("zero", 3, CHAIN), ("lock", 20, LOCK))


def draw_secrets(dealer_seed, R):
    D = lambda purpose, n=0: G("dealer", dealer_seed, purpose, n)
    stream = D("signing key")
    while True:
        key = mldsa.keygen_internal(stream.read(32))
        s = np.concatenate([key["s1"], key["s2"]])
        if block.key_test(s):
            break
    trits = lambda st, n: (lambda x: (x & 1) - (x >> 1 & 1))(np.frombuffer(st.read(n), dtype=np.uint8).astype(np.int64))
    stream = D("opening key")
    while True:
        ok = trits(stream, R.n).reshape(R.c, 256)
        if R.c < 60 or table.embed_abs(ok).max() <= 902.5:
            break
    stream = D("lock keys")
    while True:
        g = trits(stream, 80 * R.c).reshape(5, 16 * R.c)
        if (g * g).sum(axis=1).max() <= 27**2:
            break
    stream, a, gamma = D("gamma"), block.key_a(s), []
    for k in range(128):
        centre = 78047541269218047953 * (49 * int(a[0]) if k == 0 else 2 * int(a[k]))
        while True:
            x = int(samplers.Chain(stream, *params.CHAIN["gamma"], centre % 2**64)[0])
            if -26 <= x <= 27:
                break
        gamma.append((centre >> 64) + x)
    e_seed = np.array([dealer_chain(D("seed row", b), "seed", 61440).reshape(240, 256) for b in range(3)])
    return dict(pk=key["pk"], t=key["t"], s=s, ok=ok, g=g, Gamma=gamma, e_seed=e_seed, seed=D("table").read(32), D=D)


def half(R, table_seed, name, r, primes):
    """The uniform half of row r of a kind, in evaluation form."""
    draw = lambda i: uniform(G("uniform-half", table_seed, name, r, hashes.num(QS[i], 4)), QS[i], R.n).reshape(R.c, 256)
    return R.ev(np.array([draw(i) for i in primes]), primes)


def payload(R, name, r, secret):
    """The payload of Table 3, in evaluation form."""
    if name == "lock":
        j, h, g = r // 4, r // 2 % 2, r % 2
        x = np.zeros((R.c, 256), dtype=np.int64)
        x[:, :16] = secret["g"][j].reshape(R.c, 16)
        x = R.ev(x, LOCK)
        x = R.mul(x, R.ev(secret["ok"], LOCK), LOCK) if h else x
        return R.mul(x, np.array([QP % QS[i] if i // 3 == g else 0 for i in LOCK]).reshape(8, 1, 1), LOCK)
    x = np.zeros((6, R.c, 256), dtype=np.int64)
    if name == "signing-key" and R.c >= 5:
        x[:, :5] = secret["s"][None, :5] * np.array([(2 * Q + q) // (2 * q) % p for p in QS[:6]]).reshape(6, 1, 1) % MODS
    return R.ev(x)


def error(R, name, r, secret):
    return dealer_chain(secret["D"]("error " + name, r), "error", R.n).reshape(R.c, 256)


class Deal:
    """A dealt key. alter(secret) may change the secrets before the table is written, and half, payload and error may
    be replaced, to play a faulty dealer. With fewer than five components the signing-key row is empty."""

    def __init__(self, T, N, label, components=60, alter=None, half=half, payload=payload, error=error):
        R = self.ring = Ring(components)
        s = self.secret = draw_secrets(seed(label, 64), R)
        if alter:
            alter(s)
        rows = b""
        for name, count, primes in SMALL:
            mods = np.array([QS[i] for i in primes]).reshape(-1, 1, 1)
            for r in range(count):
                mask = R.mul(half(R, s["seed"], name, r, primes), R.ev(s["ok"], primes), primes)
                c0 = R.co((payload(R, name, r, s) + R.ev(error(R, name, r, s), primes) - mask) % mods, primes)
                rows += b"".join(pack(c0[k], QS[i]) for k, i in enumerate(primes))
        self.table = s["seed"] + rows
        i8 = lambda a: np.ascontiguousarray(a, dtype="<i8").tobytes()
        held = s["seed"] + i8(s["s"]) + i8(s["Gamma"]) + i8(s["ok"]) + s["e_seed"].astype("<i2").tobytes()
        s["file"] = self.table + held  # the stand-in's secrets take the place of the rows under sk
        self.hash = table.table_hash(s["file"])
        self.T, self.N, self.pk, self.t, self.half = T, N, s["pk"], s["t"], half
        self.group = self.hash + bytes([T, N]) + self.pk + self.hash
        D, above = s["D"], []
        for d in range(1, T):
            stream = D("sharing", d)
            above.append(np.array([uniform(stream, p, R.n).reshape(R.c, 256) for p in QS[:6]]))
        self.records = {}
        for i in range(1, N + 1):
            share = np.zeros((6, R.c, 256), dtype=np.int64)
            for c in reversed(above):
                share = (share + c) * i % MODS
            pair = [bytes(32) if j == i else D("pair key", 256 * min(i, j) + max(i, j)).read(32) for j in range(1, N + 1)]
            self.records[i] = dict(group=self.group, i=i, share=pack_q((share + s["ok"][None]) % MODS),
                                   ck=D("coin key", i).read(32), pair=pair)
        self.loaded = Loaded(R, self.table, self.hash, StandIn(R, s), half)

    def stored(self, i):
        """The bytes of a dealt record with no committee (section 12.1), before its checksum."""
        r, none = self.records[i], Hash("committee", self.T, 0, bytes(8))
        return r["group"] + bytes([i]) + r["share"] + b"".join(r["pair"]) + r["ck"] + bytes(8) + none + bytes(64) + bytes([1])

    def party(self, i, **options):
        return options.pop("kind", Party)(self.records[i], options.pop("loaded", self.loaded), **options)


class Loaded:
    """What Load gives: the rows under the opening key in evaluation form, the table's hash and the evaluator."""

    def __init__(self, R, data, table_hash, evaluator, half=half):
        self.ring, self.hash, self.ev, self.rows, at = R, table_hash, evaluator, {}, 32
        for name, count, primes in SMALL:
            self.rows[name] = []
            for r in range(count):
                c0 = []
                for i in primes:
                    n = (R.n * hashes.nbits(QS[i]) + 7) // 8
                    c0.append(unpack(data[at:at + n], QS[i], R.n).reshape(R.c, 256))
                    at += n
                self.rows[name].append((R.ev(np.array(c0), primes), half(R, data[:32], name, r, primes)))
        z = [row[1] for row in self.rows["zero"]]
        self.zero_point = bool(((z[0] == 0) & (z[1] == 0) & (z[2] == 0)).any())
        self.products = Memo(64)


def scaled(values, den):
    """Residues of round(Q m / den)."""
    m = np.asarray(values, dtype=object) % den
    return rns((2 * Q * m + den) // (2 * den))


def ct_hash(R, ct):
    return Hash("ciphertext", pack_q(R.co(ct[0])), pack_q(R.co(ct[1])))


def constant(R, y):
    return (np.broadcast_to(scaled([y], P4).reshape(6, 1, 1), (6, R.c, 256)), np.zeros((6, R.c, 256), dtype=np.int64))


def add(x, y):
    return tuple((a + b) % MODS for a, b in zip(x, y))


class StandIn:
    """The ideal evaluation. noise gives the bits of the errors on x, on v, on the reject bit and of the last stage."""

    noise = (30, 50, 34, 22)
    bounds = [2.4e-32, 1.3e-37, 6.6e-38] + [5.8e-38] * 11

    def __init__(self, R, secret):
        self.R, self.s, self.gamma, self.key = R, secret["s"], secret["Gamma"], secret["seed"]
        self.ok, self.seed = R.ev(secret["ok"]), tuple(np.ascontiguousarray(x) for x in ring.slots_mod_P(secret["e_seed"]))
        self.blocks, self.values = Memo(16), Memo(64)

    def stream(self, label, *parts):
        return hashes.Stream(hashes.kmacxof256(self.key, hashes.enc_args(parts), label.encode()))

    @staticmethod
    def small(stream, bits, n):
        return np.frombuffer(stream.read(16 * n), dtype="<i8")[1::2] >> (63 - bits)

    def encrypt(self, stream, phase, bits):
        R = self.R
        phase = (phase.reshape(6, R.c, 256) + self.small(stream, bits, R.n).reshape(1, R.c, 256)) % MODS
        c1 = R.ev(np.array([uniform(stream, p, R.n).reshape(R.c, 256) for p in QS[:6]]))
        return (R.ev(phase) - R.mul(c1, self.ok)) % MODS, c1

    def clear(self, name):
        """The name of the ciphertexts' streams and the seven attempts of section 5."""
        public = public_residues(name)
        return hashlib.shake_256(public.astype("<u2").tobytes()).digest(48), attempts_of(residues_of(public, self.seed))

    def evaluate(self, name):
        return self.blocks.get_or(name, lambda: self._evaluate(name))

    def _evaluate(self, name):
        R, (name, attempts) = self.R, self.clear(name)
        scale = np.repeat([params.TUNED["K1"]] * 5 + [params.TUNED["K2"]] * 6, 256)
        count = -(-7 * 2816 // R.n)
        phase = np.zeros((6, count * R.n), dtype=np.int64)
        phase[:, :7 * 2816] = scaled(np.concatenate([a["x"].ravel() * scale for a in attempts]), P4)
        stream = self.stream("test/clear-x", name)
        x = [self.encrypt(stream, phase[:, k * R.n:(k + 1) * R.n], self.noise[0]) for k in range(count)]
        heads, hot, stream = np.zeros(256, dtype=object), np.zeros(256, dtype=np.int64), self.stream("test/clear-heads", name)
        for k in range(8):
            heads[32 * k + 16] = int.from_bytes(stream.read(8), "little") % P4
        for k, a in enumerate(attempts):
            heads[32 * k], hot[32 * k + a["cell"]] = (a["E"] + a["r"] - E0 - E0_MASK) % P4, 1
        bounds = struct.pack("<14d", *self.bounds) * 7
        digest = Hash("ciphertexts", b"".join(ct_hash(R, c) for c in x), bounds)
        return dict(name=name, attempts=attempts, x=x, heads=heads, hot=hot, bounds=bounds, hash=digest)

    def read_out(self, shares, k):
        return crt(np.concatenate([x.reshape(6, -1) for x in shares], axis=1)[:, 2816 * k:2816 * (k + 1)])

    def _dot(self, stream, values, den, bits):
        phase = np.zeros((6, self.R.c, 256), dtype=np.int64)
        phase[:, :, ::16] = ((scaled(values[::16], den) + self.small(stream, bits, 16)[None]) % MODS[:, 0])[:, None, :]
        return self.encrypt(stream, phase, self.noise[3])

    def ct_v(self, B, k, c):
        """ct_v of section 9.2, with v at X^0 and junk at the other powers of X^16, and its CtHash."""
        return self.values.get_or((B["name"], k, c.tobytes()), lambda: self._ct_v(B, k, c))

    def _ct_v(self, B, k, c):
        e, u = block.e_of(c), block.u_of(B["attempts"][k]["x"], self.s)
        wide = lambda a: np.concatenate([np.asarray(a, dtype=np.int64), np.zeros(128, dtype=np.int64)])
        v = (samplers.xpow(B["heads"], -32 * k) - 40 * block.negmul(u, block.star(c)).astype(object)
             - block.negmul(wide(self.gamma), block.star(wide(e))).astype(object))
        v[0] += E0
        i8 = lambda a: np.ascontiguousarray(a, dtype="<i8").tobytes()
        ct = add(self._dot(self.stream("test/clear-dot", B["name"], k, i8(c) + i8(e)), v, P4, self.noise[1]), constant(self.R, E0_MASK))
        return ct, ct_hash(self.R, ct)

    def ct_b(self, B, k, v):
        refused = block.refused(v)
        at = np.zeros(256, dtype=np.int64)
        at[32 * k:32 * k + 32] = refused
        stream = self.stream("test/clear-dot", B["name"], k, bytes(refused.tolist()))
        return self._dot(stream, block.negmul(B["hot"], block.star(at)), P, self.noise[2])


def passes(bounds):
    """The test of a block on its 98 bounds (section 8)."""
    t = params.TUNED["noise_thr_bits"]
    for b in (struct.unpack("<14Q", x) for x in split(bounds, 112)):
        if any(b[i] > t[i] for i in range(3)) or any(x > t[1] for x in b[3:]):
            return False
        up = [-int(-struct.unpack("<d", struct.pack("<Q", x))[0] * 2.0**170 // 1) for x in b[3:]]
        if sum(x * x for x in up) > 2**(340 - 243):
            return False
    return True


# Section 9.
def lagrange(i, S):
    w = 1
    for j in S:
        if j != i:
            w = w * j * pow(j - i, -1, Q) % Q
    return w


def lock_shape(signers):
    bits = 4 if signers <= 8 else 3 if signers <= 32 else 2
    return bits, -(-256 // bits)


def encode(place, signers, uk):
    bits, own = lock_shape(signers)
    x, out = int.from_bytes(uk, "little"), np.zeros(own * signers, dtype=np.int64)
    out[place * own:(place + 1) * own] = [(x >> bits * t & (1 << bits) - 1) << 11 - bits for t in range(own)]
    return out


def decode(y, signers):
    bits, own = lock_shape(signers)
    symbols = (np.asarray(y) + 2**(10 - bits)) % LOCK_MOD // 2**(11 - bits)
    join = lambda part: sum(int(v) << bits * t for t, v in enumerate(part)) & 2**256 - 1
    return [join(symbols[p * own:(p + 1) * own]).to_bytes(32, "little") for p in range(signers)]


def lock_rows(B, components, count):
    """B_j as a matrix on the values of g_j: the first count coordinates of B_j g_j, over the integers."""
    i, j = np.ogrid[:256, :4 * components]
    line = lambda b: np.hstack([np.concatenate([-p, p])[256 + i - j] for p in b])
    return np.vstack([line(b) for b in B])[:count]


class Build:
    """The public values that a program derives. A subclass with another name stands for another build."""

    name = "exact"
    remainder = None
    weight = staticmethod(lagrange)

    def matrices(self, bid, j, tilde, v, signers, digit=True):
        lines, out = -(-lock_shape(signers)[1] * signers // 256), []
        for n in range(5):
            part = (v // P**(3 - n) % P,) if n < 4 and digit else ()
            out.append((uniform(G("lock", bid, j, tilde, n, *part), P, lines * 1024) - 384).reshape(lines, 4, 256))
        return out

    def products(self, loaded, B, k, cv, hv, v):
        """ct[0..4] of LockShare, and the hashes of their second halves."""
        def make():
            R, rows = loaded.ring, loaded.rows["lock"]
            d = R.digits(add(cv, constant(R, -v % P4)))
            cts = [R.switch(j, d, rows, self.remainder) for j in range(4)]
            cts.append(R.switch(4, R.digits(loaded.ev.ct_b(B, k, v)), rows, self.remainder))
            return cts, [Hash("ciphertext-half", pack_q(R.co(c[1]))) for c in cts]
        return loaded.products.get_or((self.name, hv, v), make)


EXACT = Build()


def share_of(R, ok, weight, first, ct):
    """Share_i of section 9.1 by coefficient, from the share ok in evaluation form."""
    y = R.mul(R.mul(ct[1], ok), np.array([weight % p for p in QS[:6]]).reshape(6, 1, 1))
    return R.co((y + ct[0]) % MODS if first else y)


def lock_map(R, phases, B, count):
    """The last lines of LockShare, on five elements by coefficient: residues (6, count)."""
    total = 0
    for j, y in enumerate(phases):
        col = np.zeros((6, 4, 256), dtype=np.int64)
        col[:, :, :4 * R.c] = y[:, :, :16].reshape(6, 4, 4 * R.c)
        f = [R.intt_rows((R.ntt_rows(B[j], p) * R.ntt_rows(col[p], p)[None] % QS[p]).sum(axis=1) % QS[p], p).ravel()
             * (pow(P, j, QS[p]) if j < 4 else 1) % QS[p] for p in CHAIN]
        total = (total + np.array(f)) % MODS[:, 0]
    return total[:, :count]


# Section 12.
def read_group(g):
    return dict(T=g[64], N=g[65], pk=g[66:2018], table=g[2018:], kid=Hash("key", g))


_PICKERS, _PICKS = {}, Memo(256)


def pick(pk, mu, w):
    if pk[:32] not in _PICKERS:
        _PICKERS[pk[:32]] = Picker(pk[:32])
    return _PICKS.get_or((pk[:32], mu, w.tobytes()), lambda: _PICKERS[pk[:32]].pick(mu, w))


def open_w(bid, j, S, body, openers):
    return (body - sum(uniform(G("hide-w", bid, j, i, openers[i]), W_MOD, 1536) for i in S)) % W_MOD


class Application:
    """Holds approvals (kid, S, ctx, msg). With everything=True it approves all."""

    def __init__(self, everything=False):
        self.everything, self.given = everything, []

    def approve(self, kid, S, ctx, msg):
        self.given.append((kid, tuple(S), ctx, msg))

    def holds(self, kid, S, ctx, msg):
        """kid or S is None if the party does not ask for it."""
        fits = lambda a: kid in (None, a[0]) and S in (None, a[1]) and (ctx, msg) == a[2:]
        return self.everything or any(fits(a) for a in self.given)


class Source:
    """A source of random bytes: a stream on a label. stuck=True returns the same bytes at each read."""

    def __init__(self, label, stuck=False):
        self.label, self.stuck, self.reads = label, stuck, 0

    def __call__(self, n):
        self.reads += not self.stuck
        return seed(self.label, n, self.reads)


class Party:
    def __init__(self, record, loaded, source=None, application=None, drop=(), build=EXACT):
        assert set(drop) <= set(self.rules()), drop
        self.g, self.i, self.ck, self.pair = read_group(record["group"]), record["i"], record["ck"], record["pair"]
        R, n = loaded.ring, loaded.ring.n * 28 // 8
        self.ok = R.ev(np.array([unpack(record["share"][n * p:n * (p + 1)], QS[p], R.n).reshape(R.c, 256) for p in CHAIN]))
        self.loaded, self.R, self.drop, self.build, self.b = loaded, R, frozenset(drop), build, None
        self.source = source or Source("source of party %d" % self.i)
        self.application = application or Application(everything=True)
        self.a_hat = mldsa.expand_a(self.g["pk"][:32])

    @staticmethod
    def rules():
        return RULES

    def clone(self):
        """A copy of the process: the same keys and batch, and the same source, which goes on."""
        twin = copy.copy(self)
        if self.b is not None:
            twin.b = dict(self.b)
            for field in ("att", "ses"):
                if field in twin.b:
                    twin.b[field] = copy.deepcopy(self.b[field], {id(a.get("cv")): a.get("cv") for a in self.b["att"].values()})
        return twin

    def check(self, rule, holds, erase=True):
        if not holds and rule not in self.drop:
            self.b = None if erase else self.b
            raise Refuse(rule)

    def due(self, step):
        if self.b is None:
            raise Refuse("no batch")
        self.check("order", self.b["step"] == step, erase=False)

    def length(self, holds):
        if not holds:
            self.b = None
            raise Refuse("length")

    def draw(self, purpose, j, view, src):
        return PRF(self.ck, "draw", self.i, self.b["fresh"], purpose, j, view, src)

    def pad(self, label, view, j, src, M, n, others=None):
        """Pad_i, or its terms with the listed signers."""
        total = np.zeros(n, dtype=np.int64)
        for o in self.b["S"] if others is None else others:
            if o != self.i:
                u = uniform(PRF(self.pair[o - 1], label, min(o, self.i), max(o, self.i), view, j, src), M, n)
                total = (total + (u if self.i < o else -u)) % M
        return total

    def share(self, ct):
        S = self.b["S"]
        return share_of(self.R, self.ok, self.build.weight(self.i, S), self.i == min(S), ct)

    def P1(self, task):
        self.check("C0", self.loaded.hash == self.g["table"])
        self.length(len(task) >= 66)
        kid, blocks, S = task[:64], task[64], list(task[65:])
        self.check("C1 key", kid == self.g["kid"])
        self.check("C1 size", len(S) >= self.g["T"])
        self.check("C1 form", 1 <= blocks <= 8 and all(a < b for a, b in zip(S, S[1:])) and 1 <= S[0] and S[-1] <= self.g["N"])
        self.length(self.i in S)
        b = self.b = dict(step="P2", S=S, blocks=blocks, tid=Hash("task", task), fresh=self.source(48), place=S.index(self.i))
        b["op"] = self.draw("coin", 0, b["tid"], NONE).read(48)
        b["cm"] = G("commit-coin", b["tid"], self.i, b["op"]).read(64)
        return b["cm"]

    def P2(self, cms):
        self.due("P2")
        b = self.b
        self.length(len(cms) == 64 * len(b["S"]))
        self.check("C2", split(cms, 64)[b["place"]] == b["cm"])
        b["cms"], b["step"] = cms, "P3"
        return b["op"]

    def nonce(self, j, bid, X):
        return noisy(self.draw("y", j, bid, NONE), "y", X[:1280]), noisy(self.draw("y-prime", j, bid, NONE), "y-prime", X[1280:])

    def P3(self, openers):
        self.due("P3")
        b, S, ev = self.b, self.b["S"], self.loaded.ev
        self.check("C0", self.loaded.hash == self.g["table"])
        self.length(len(openers) == 48 * len(S))
        ops = split(openers, 48)
        self.check("C3 own", ops[b["place"]] == b["op"])
        self.check("C3 opens", all(G("commit-coin", b["tid"], i, o).read(64) == c for i, o, c in zip(S, ops, split(b["cms"], 64))))
        pieces = b"".join(G("coin-piece", b["tid"], i, o).read(64) for i, o in zip(S, ops))
        coin = G("coin", b["tid"], bytes(S), b["cms"], pieces).read(64)
        blocks = [ev.evaluate(G("block", coin, n).read(48)) for n in range(b["blocks"])]
        self.check("C4", all(passes(x["bounds"]) for x in blocks))
        sid = Hash("session", b["tid"], bytes(S), b["cms"], coin)
        bid = b["bid"] = Hash("batch", sid, *[x["hash"] for x in blocks])
        b["step"], b["block"], b["att"], cms, bodies = "End", blocks, {}, [], []
        for n, B in enumerate(blocks):
            shares = [self.share(c) for c in B["x"]]
            for k in range(7):
                j, X = 7 * n + k, ev.read_out(shares, k)
                y, y2 = self.nonce(j, bid, X)
                w = (times_a(self.a_hat, y.reshape(5, 256)).ravel() + y2 + self.pad("pad-w", bid, j, NONE, q, 1536)) % q
                op = self.draw("opener", j, bid, NONE).read(48)
                cms.append(G("commit-w", bid, j, self.i, op).read(64))
                bodies.append(pack((samplers.rd(w) + uniform(G("hide-w", bid, j, self.i, op), W_MOD, 1536)) % W_MOD, W_MOD))
                b["att"][j] = dict(y=y, op=op, used=False)
        b["own"] = b"".join(cms)
        return bid + b["own"] + b"".join(bodies)

    def End(self, reply):
        self.due("End")
        b = self.b
        a, n = 7 * b["blocks"], len(b["S"])
        self.length(len(reply) == (64 * n + 2688) * a)
        cms = split(reply[:64 * n * a], 64 * a)
        self.check("C6", cms[b["place"]] == b["own"])
        b["cmw"] = {i: split(c, 64) for i, c in zip(b["S"], cms)}
        b["body"] = [unpack(x, W_MOD, 1536) for x in split(reply[64 * n * a:], 2688)]
        b["view0"], b["step"] = Hash("view-bodies", b["bid"], bytes(b["S"]), reply), "R1"

    def gate_value(self, o, view1, receiver):
        return PRF(self.pair[o - 1], "view-key", min(o, self.i), max(o, self.i), view1, receiver).read(32)

    def mu(self, ctx, msg):
        return mldsa.mu_of(self.g["pk"], mldsa.format_message(msg, ctx))

    def R1(self, request, ctx, msg):
        self.due("R1")
        b, J = self.b, list(request[64:])
        asks = (None if "C7 key" in self.drop else self.g["kid"], None if "C7 set" in self.drop else tuple(b["S"]))
        if len(ctx) > 255:
            raise Refuse("context")
        self.check("C7", self.application.holds(*asks, ctx, msg), erase=False)
        self.check("C8 form", request[:64] == b["bid"] and J and all(x < y for x, y in zip(J, J[1:])), erase=False)
        if any(j not in b["att"] for j in J):
            raise Refuse("erased")
        self.check("C8 used", not any(b["att"][j]["used"] for j in J), erase=False)
        for j in J:
            b["att"][j]["used"] = True
        mu = self.mu(ctx, msg)
        view1, others, key = Hash("opening-view", b["view0"], bytes(J), mu), [o for o in b["S"] if o != self.i], bytes(32)
        for o in others:
            key = xor(key, self.gate_value(o, view1, self.i))
        b["ses"], b["step"] = dict(J=J, mu=mu, view1=view1), "R2"
        mask = lambda j: bytes(48) if "gate" in self.drop else G("view-mask", view1, self.i, key, j).read(48)
        return b"".join(xor(b["att"][j]["op"], mask(j)) for j in J) + b"".join(self.gate_value(o, view1, o) for o in others)

    def R2(self, openers):
        self.due("R2")
        b, s, S = self.b, self.b["ses"], self.b["S"]
        J = s["J"]
        self.check("C0", self.loaded.hash == self.g["table"])
        self.length(len(openers) == 48 * len(J) * len(S))
        ops = {i: split(x, 48) for i, x in zip(S, split(openers, 48 * len(J)))}
        self.check("C9 own", ops[self.i] == [b["att"][j]["op"] for j in J])
        self.check("C9 opens", all(G("commit-w", b["bid"], j, i, ops[i][n]).read(64) == b["cmw"][i][j] for i in S for n, j in enumerate(J)))
        view2 = s["view2"] = Hash("view-openers", s["view1"], bytes(J), bytes(S), openers)
        s["live"], out = [], b""
        for n, j in enumerate(J):
            picked = pick(self.g["pk"], s["mu"], open_w(b["bid"], j, S, b["body"][j], {i: ops[i][n] for i in S}))
            if picked is None:
                self.erase(j)
                continue
            A = b["att"][j]
            A["tilde"], A["c"] = picked[2], picked[3]
            A["cv"], A["hv"] = self.loaded.ev.ct_v(b["block"][j // 7], j % 7, A["c"])
            value = noisy(self.draw("v", j, view2, A["hv"]), "v", crt(self.share(A["cv"])[:, 0, :1]))
            out += pack((value + self.pad("pad-v", view2, j, A["hv"], V_MOD, 1)) % V_MOD, V_MOD)
            s["live"].append(j)
        b["step"] = "R3"
        return out

    def unlock(self, j, view3, src):
        if "unlock index" in self.drop:
            return self.draw("unlock", 0, view3, NONE).read(32)
        return self.draw("unlock", j, view3, src).read(32)

    def lock_noise(self, j, view3, src, v):
        return self.draw("lock", j, view3, src)

    def lock_value(self, j, v):
        """LockShare in integers mod Q, and LockHash."""
        b, A, n = self.b, self.b["att"][j], len(self.b["S"])
        cts, halves = self.build.products(self.loaded, b["block"][j // 7], j % 7, A["cv"], A["hv"], v)
        B = self.build.matrices(b["bid"], j, A["tilde"], v, n, "lock digit" not in self.drop)
        src = A["hv"] if "lock halves" in self.drop else Hash("lock-ciphertexts", A["hv"], *halves)
        return crt(lock_map(self.R, [self.share(c) for c in cts], B, lock_shape(n)[1] * n)), src

    def ct_z(self, c):
        return tuple(self.R.mul(self.R.poly(c), h) for h in self.loaded.rows["signing-key"][0])

    def R3(self, values):
        self.due("R3")
        b, s, n = self.b, self.b["ses"], len(self.b["S"])
        self.check("C0", self.loaded.hash == self.g["table"])
        self.length(len(values) == 5 * len(s["live"]))
        vs = [int.from_bytes(x, "little") for x in split(values, 5)]
        self.check("C10", all(v < P4 for v in vs))
        view3 = Hash("view-values", s["view2"], bytes(s["live"]), *([] if "view values" in self.drop else [values]))
        out = b""
        for j, v in zip(s["live"], vs):
            A = b["att"][j]
            value, src = self.lock_value(j, v)
            uk = self.unlock(j, view3, src)
            lock = (noisy(self.lock_noise(j, view3, src, v), "lock", value) + encode(b["place"], n, uk)
                    + self.pad("pad-lock", view3, j, src, LOCK_MOD, len(value)))
            cz = self.ct_z(A["c"])
            hz = ct_hash(self.R, cz)
            z = (256 * A["y"] + noisy(self.draw("z", j, view3, hz), "z", crt(self.share(cz)[:, :5]))
                 + self.pad("pad-z", view3, j, hz, Z_MOD, 1280) + uniform(G("mask-z", b["bid"], j, self.i, uk), Z_MOD, 1280))
            out += pack(lock % LOCK_MOD, LOCK_MOD) + pack(z % Z_MOD, Z_MOD)
            self.erase(j)
        b["step"] = "R1"
        return out

    def erase(self, j):
        del self.b["att"][j]


class Coordinator:
    """The steps of section 12.4. A play calls them one by one and changes what it likes in between."""

    def __init__(self, group):
        self.g = read_group(group)
        rho, self.t1 = mldsa.pk_decode(self.g["pk"])
        self.a_hat = mldsa.expand_a(rho)

    def task(self, blocks, S):
        self.S, self.a = list(S), 7 * blocks
        return self.g["kid"] + bytes([blocks]) + bytes(S)

    def relay(self, sent):
        return b"".join(sent[i] for i in self.S)

    def evaluate(self, loaded, cms, openers):
        """The blocks that the two lists name. The evaluation is public, so a coordinator that holds the table runs it too."""
        tid = Hash("task", self.g["kid"] + bytes([self.a // 7]) + bytes(self.S))
        pieces = b"".join(G("coin-piece", tid, i, o).read(64) for i, o in zip(self.S, split(openers, 48)))
        coin = G("coin", tid, bytes(self.S), cms, pieces).read(64)
        return [loaded.ev.evaluate(G("block", coin, n).read(48)) for n in range(self.a // 7)]

    def after_P3(self, sent, change=None):
        """The reply to P3. change(j, body) gives the sum of bodies that the reply holds."""
        a, self.bid = self.a, sent[self.S[0]][:64]
        body = lambda i, j: unpack(sent[i][64 + 64 * a + 2688 * j:][:2688], W_MOD, 1536)
        self.body = [sum(body(i, j) for i in self.S) % W_MOD for j in range(a)]
        if change:
            self.body = [change(j, x) % W_MOD for j, x in enumerate(self.body)]
        self.reply = b"".join(sent[i][64:64 + 64 * a] for i in self.S) + b"".join(pack(x, W_MOD) for x in self.body)
        return self.reply

    def request(self, J, ctx, msg):
        self.J, self.formatted = list(J), mldsa.format_message(msg, ctx)
        self.mu = mldsa.mu_of(self.g["pk"], self.formatted)
        return self.bid + bytes(J)

    def after_R1(self, sent, gate=True):
        S, J = self.S, self.J
        view1 = Hash("opening-view", Hash("view-bodies", self.bid, bytes(S), self.reply), bytes(J), self.mu)
        key = {i: bytes(32) for i in S}
        for i in S:
            for o, e in zip([o for o in S if o != i], split(sent[i][48 * len(J):], 32)):
                key[o] = xor(key[o], e)
        mask = lambda i, j: G("view-mask", view1, i, key[i], j).read(48) if gate else bytes(48)
        ops = {i: [xor(x, mask(i, j)) for x, j in zip(split(sent[i][:48 * len(J)], 48), J)] for i in S}
        self.w = {j: open_w(self.bid, j, S, self.body[j], {i: ops[i][n] for i in S}) for n, j in enumerate(J)}
        self.picked = {j: r for j in J if (r := pick(self.g["pk"], self.mu, self.w[j]))}
        listed = b"".join(b"".join(ops[i]) for i in S)
        self.view2 = Hash("view-openers", view1, bytes(J), bytes(S), listed)
        return listed

    def after_R2(self, sent):
        """v' for each live attempt."""
        total = lambda n: sum(int(unpack(sent[i][6 * n:6 * n + 6], V_MOD, 1)[0]) for i in self.S) % V_MOD
        return {j: (total(n) + 128) // 256 % P4 for n, j in enumerate(self.picked)}

    @staticmethod
    def values(v):
        return b"".join(x.to_bytes(5, "little") for x in v.values())

    def inputs(self, loaded, blocks, j, v, build=EXACT):
        """view3 and LockHash of attempt j, for the returned values v."""
        B = blocks[j // 7]
        cv, hv = loaded.ev.ct_v(B, j % 7, self.picked[j][3])
        halves = build.products(loaded, B, j % 7, cv, hv, v[j])[1]
        return Hash("view-values", self.view2, bytes(self.picked), self.values(v)), Hash("lock-ciphertexts", hv, *halves)

    def parts(self, j, message):
        """The lock and the masked z of attempt j in one message of R3."""
        count = lock_shape(len(self.S))[1] * len(self.S)
        size = (11 * count + 7) // 8
        at = list(self.picked).index(j) * (size + 4960)
        return unpack(message[at:at + size], LOCK_MOD, count), unpack(message[at + size:at + size + 4960], Z_MOD, 1280)

    def sums(self, j, sent):
        lock, z = zip(*(self.parts(j, sent[i]) for i in self.S))
        return sum(lock) % LOCK_MOD, sum(z) % Z_MOD

    def unmask(self, j, z, strings):
        """The response of attempt j with its offset, centred, under the given unlock strings."""
        d = (z - sum(uniform(G("mask-z", self.bid, j, i, u), Z_MOD, 1280) for i, u in zip(self.S, strings))) % Z_MOD
        return mldsa.mod_pm(((d + 128) // 256).reshape(5, 256) + samplers.offset(self.picked[j][0]), q)

    def finish(self, j, sent):
        lock, z = self.sums(j, sent)
        z, (_, w1, tilde, c) = self.unmask(j, z, decode(lock, len(self.S))), self.picked[j]
        h = (mldsa.high_bits((times_a(self.a_hat, z) - intt_q(ntt_q(c)[None] * ntt_q(self.t1 * 2**13) % q)) % q) != w1).astype(np.int64)
        if h.sum() > 55 or z.min() <= -2**19 or z.max() > 2**19:
            return None
        sig = mldsa.sig_encode(tilde, z, h)
        return sig if mldsa.verify_internal(self.g["pk"], self.formatted, sig) else None


def each(parties, step, *message):
    return {i: getattr(p, step)(*message) for i, p in parties.items()}


def prepare(co, parties, blocks=1):
    """An honest run of P1 to End. Gives the messages of the three rounds."""
    one = each(parties, "P1", co.task(blocks, sorted(parties)))
    two = each(parties, "P2", co.relay(one))
    three = each(parties, "P3", co.relay(two))
    each(parties, "End", co.after_P3(three))
    return one, two, three


def session(co, parties, J, msg, ctx=b"", report=None):
    """R1 to R3. report(v) gives the values that the coordinator returns. Gives the true v and the messages of R3."""
    v = co.after_R2(each(parties, "R2", co.after_R1(each(parties, "R1", co.request(J, ctx, msg), ctx, msg))))
    return v, each(parties, "R3", co.values(report(v) if report else v))


# What a found secret gives, from public values, and the judges.
def s1_from_ok(loaded, ok):
    """Decrypts the signing-key row under a guess of the opening key (by coefficient)."""
    R, (c0, c1) = loaded.ring, loaded.rows["signing-key"][0]
    phase = crt(R.co((c0 + R.mul(c1, R.ev(ok))) % MODS)[:, :5])
    return centred((2 * q * phase + Q) // (2 * Q), q).astype(np.int64).reshape(5, 256)


def s1_from_two(z, c, z2, c2):
    """(z - z2) / (c - c2) in R_q, centred. None if c - c2 is no unit."""
    d = ntt_q(c - c2)
    if not d.all():
        return None
    return centred(intt_q(ntt_q(z - z2) * np.array([pow(int(x), -1, q) for x in d]) % q), q)


def s1_from_s2(pk, t, s2):
    """The solution of A s1 = t - s2, or None if there is none."""
    a_hat, right, out = mldsa.expand_a(pk[:32]), ntt_q(t - s2), np.zeros((5, 256), dtype=np.int64)
    for k in range(256):
        rank, agree, out[:, k] = solve(a_hat[:, :, k], right[:, k], q)
        if rank < 5 or not agree:
            return None
    return centred(intt_q(out), q)


def s1_from_surest(pk, t, estimate):
    """The same from an estimate of s2, on the 1,290 of its 1,536 values that lie nearest to an integer."""
    a, (i, j) = intt_q(mldsa.expand_a(pk[:32])), np.ogrid[:256, :256]
    rows = np.vstack([np.hstack([np.concatenate([-p, p])[256 + i - j] for p in line]) for line in a])
    keep = np.argsort(np.abs(estimate - np.rint(estimate)).ravel(), kind="stable")[:1290]
    rank, agree, s1 = solve(rows[keep], (t - np.rint(estimate).astype(np.int64)).ravel()[keep], q)
    return centred(s1, q).reshape(5, 256) if rank == 1280 and agree else None


def truth(deal, co, parties, v):
    """For a judge, before R3: for each live attempt the response with its offset, and the verdict of the test at v."""
    out, any_party = {}, next(iter(parties.values()))
    for j, (k, _, _, c) in co.picked.items():
        y = sum(p.b["att"][j]["y"] for p in parties.values()).reshape(5, 256)
        z = centred(y + intt_q(ntt_q(c)[None] * ntt_q(deal.secret["s"][:5]) % q) + samplers.offset(k), q)
        out[j] = z, block.accepts(v[j], any_party.b["block"][j // 7]["attempts"][j % 7]["cell"])
    return out


def stock_accepts(pk, msg, sig, ctx=b""):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg, ctx or None)
        return True
    except InvalidSignature:
        return False


def forges(pk, s1, msg=b"never approved"):
    """Signs a new message from s1 and the public key alone. True if the stock verifier accepts."""
    if s1 is None or np.abs(s1).max() > 5000:
        return False
    rng, (rho, t1) = np.random.default_rng(0), mldsa.pk_decode(pk)
    a_hat, mu = mldsa.expand_a(rho), mldsa.mu_of(pk, mldsa.format_message(msg, b""))
    for _ in range(300):
        y = rng.integers(-2**18, 2**18, (5, 256))
        w1 = mldsa.high_bits(times_a(a_hat, y))
        tilde = mldsa.H(mu + pack(w1, 16), 48)
        c = mldsa.sample_in_ball(tilde)
        z = y + centred(intt_q(ntt_q(c)[None] * ntt_q(s1) % q), q)
        h = (mldsa.high_bits((times_a(a_hat, z) - intt_q(ntt_q(c)[None] * ntt_q(t1 * 2**13) % q)) % q) != w1).astype(np.int64)
        if h.sum() <= 55 and stock_accepts(pk, msg, mldsa.sig_encode(tilde, z, h)):
            return True
    return False


def report(kind, text, got, words=("yes", "no")):
    """One line for a play or a control. A play must gain, and a control must not."""
    print(f"{kind:7} | {text} | {words[0] if got else words[1]}", flush=True)
    if bool(got) != (kind == "play"):
        sys.exit("unexpected results: " + text)
