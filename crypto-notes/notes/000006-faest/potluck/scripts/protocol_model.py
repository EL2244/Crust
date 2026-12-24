"""Potluck's signing protocol with a trusted party in place of the MPC, for attacks.py.

The group is 3-of-5 with one pool. Signer 1 and the coordinator are corrupt. Each rule of the
protocol can be dropped by name. The signature scheme is that of ../rust/tools/faest.py.
"""
import dataclasses
import functools
import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rust" / "tools"))
import faest as F
from faest import field_mul, pack, to_bytes, to_int, unpack, xor, xor_all

SIGNERS, THRESHOLD, CORRUPT = (1, 2, 3, 4, 5), 3, 1


class Refused(Exception):
    """An honest party or the trusted party stops. The argument is what the adversary still sees."""


# The single signer, split as in the paper's figure of the scheme

@dataclasses.dataclass
class Presignature:
    p: F.Parameters
    iv_pre: bytes
    iv: bytes
    c: bytes
    c_mult: bytes
    u_tilde: bytes
    d: bytes
    chall_2: bytes
    commitments: list
    a: list = None  # secret
    nodes: dict = None  # secret


def presign(p, pk, witness, r, iv_pre, binding, iv=None):
    """PreSign on any witness, valid or not. A given iv replaces the hash that derives it."""
    iv = iv or F.shake(F.H_IV, iv_pre + binding, 16)
    tree = F.Tree(p, iv, {0: r})
    c, c_mult, u, v, u_masks, v_masks = F.vole_commit(p, iv, r, tree)
    chall_1 = F.shake(F.H_CHALL_1, binding + tree.com + c + c_mult + iv_pre, 136)
    u_tilde = pack(F.vole_hash(chall_1, F.split_bits(u, [1] * p.witness_bits), u_masks))
    v_tilde = pack(F.vole_hash(chall_1, v, v_masks))
    witness = to_int(witness)
    d = to_bytes(witness ^ u, p.witness_bits // 8)
    chall_2 = F.shake(F.H_CHALL_2, chall_1 + u_tilde + v_tilde + d, 56)
    bits = [F.SignerCommitment([witness >> i & 1, v_i]) for i, v_i in enumerate(v)]
    constraints = [z.lifted(F.DEGREE) for z in F.owf_constraints(p, pk, bits)]
    masks = xor(v_masks[:F.PROOF_MASKS] + [0], [0] + u_masks[:F.PROOF_MASKS])
    a = [F.zk_hash(chall_2, [z[j] for z in constraints]) ^ masks[j] for j in range(F.DEGREE)]
    return Presignature(p, iv_pre, iv, c, c_mult, u_tilde, d, chall_2, tree.commitments, a, tree.nodes)


def last_challenge(variant, p, chall_2, a, mu, start=0):
    """The least admissible counter from start on, and its challenge."""
    challenge = F.LastChallenge(variant, p, mu)
    for counter in range(start, 2**32):
        digest = challenge.digest(chall_2, a, to_bytes(counter, 4))
        hidden = challenge.hidden_leaves(digest)
        if hidden is not None and len(F.revealed_nodes(p, hidden)) <= p.t_open:
            return counter, digest


def hidden_leaves(p, digest):
    return F.split_bits(to_int(digest), p.depths)


def finish(variant, pre, a, nodes, mu, start=0):
    p = pre.p
    counter, digest = last_challenge(variant, p, pre.chall_2, a, mu, start)
    hidden = hidden_leaves(p, digest)
    opening = [pre.commitments[i][j] for i, j in enumerate(hidden)]
    opening += [nodes[n] for n in F.revealed_nodes(p, hidden)]
    decom = b"".join(opening).ljust(p.opening_bytes(p.t_open), b"\0")
    a_sent = pack(F.mask_coefficients(variant, mu, a[1:]))
    return F.Signature(pre.c, pre.c_mult, pre.u_tilde, pre.d, a_sent, decom, digest,
                       pre.iv_pre, to_bytes(counter, 4))


def digest_of(pk, message):
    return F.shake(F.H_MESSAGE, pk + message, 32)


def new_key(p, rng):
    k = to_bytes(rng.getrandbits(128) & ~1, 16)
    return k, F.public_key(p, k, rng.randbytes(16))


# Field arithmetic and sharing

@functools.cache
def inverse(a):
    result = 1
    for _ in range(127):  # a^(2^128 - 2)
        a = field_mul(a, a)
        result = field_mul(result, a)
    return result


def lagrange(i, quorum):
    return functools.reduce(field_mul, (field_mul(j, inverse(i ^ j)) for j in quorum if j != i))


def scale(factor, vector):
    return [field_mul(factor, entry) for entry in vector]


def share(rng, value):
    polynomial = [rng.getrandbits(128) for _ in range(THRESHOLD - 1)] + [value]
    return {i: F.horner(polynomial, i) for i in SIGNERS}


def interpolate(shares):
    """Recovers a vector from a map of signers to their shares of it."""
    return functools.reduce(xor, (scale(lagrange(i, shares), s) for i, s in shares.items()))


def prf(key, label, count):
    return unpack(hashlib.shake_256(key + repr(label).encode()).digest(16 * count))


def at(coefficients, mu):
    """Evaluates a ticket, or a pad or share of one, at a digest."""
    mu_0, mu_1 = unpack(mu)
    macs = F.chunks(coefficients[7:], 3)
    return coefficients[:7] + [c ^ field_mul(x, mu_0) ^ field_mul(y, mu_1) for c, x, y in macs]


class Group:
    def __init__(self, p, rng, dropped=None):
        self.p, self.rng, self.dropped = p, rng, dropped
        k, self.pk = new_key(p, rng)
        self.label = F.derive_binding(F.PRIME, p, self.pk, None)
        k, xi = to_int(k), rng.getrandbits(128)
        theta = field_mul(xi, field_mul(xi, xi) ^ k)
        shares = [share(rng, value) for value in (k, xi, theta)]
        self._shares = {i: [s[i] for s in shares] for i in SIGNERS}
        self._pair_keys = {frozenset((i, j)): rng.randbytes(32) for i in SIGNERS for j in SIGNERS}

    def presign(self, shift=(0, 0, 0), fault=None):
        """Steps P1 to P5. The corrupt signer shifts (k, xi, theta) by changing its input shares.

        fault(k) is the witness that results from an error added to one multiplication.
        """
        inputs = {i: self._shares[i] for i in SIGNERS[:THRESHOLD]}
        error = scale(inverse(lagrange(CORRUPT, inputs)), shift)
        inputs[CORRUPT] = xor(inputs[CORRUPT], error)
        k, xi, theta = interpolate(inputs)

        check = theta ^ field_mul(xi, field_mul(xi, xi) ^ k)
        if self.dropped != "omega":
            check = field_mul(check, self.rng.getrandbits(128))
        if check and self.dropped != "key check":
            raise Refused(check)
        if fault and self.dropped != "multiplication check":
            raise Refused

        k = to_bytes(k, 16)
        witness = fault(k) if fault else F.extend_witness(self.p, k, self.pk[:16])
        pre = presign(self.p, self.pk, witness, self.rng.randbytes(16), self.rng.randbytes(16), self.label)
        return Session(self, pre)


class Signer:
    def __init__(self, session, i, chall_2):
        self.session, self.group, self.i, self.chall_2 = session, session.group, i, chall_2
        self.seed = self.group.rng.randbytes(32)
        *self.delta, self.beta = prf(self.seed, "mac", 10)
        if self.group.dropped == "mac covers a":
            self.delta[:7] = [0] * 7
        if self.group.dropped == "mac covers mu":
            self.delta[7:] = [0] * 2
        self.s = prf(self.seed, "ticket", 7 + 3 * len(SIGNERS))

    def pad(self, node):
        return prf(self.seed, node, 1)[0]

    def mac_coefficients(self, a):
        return [self.beta ^ xor_all(map(field_mul, self.delta, a)), *self.delta[7:]]

    def mask(self, j, quorum, mu):
        dropped = self.group.dropped
        if dropped == "masks":
            return [0] * (7 + len(SIGNERS))
        label = (self.session.sid, dropped == "masks cover Q" or sorted(quorum),
                 dropped == "masks cover mu" or mu)
        return prf(self.group._pair_keys[frozenset((self.i, j))], label, 7 + len(SIGNERS))

    def round_1(self, quorum, message):
        mu = digest_of(self.group.pk, message)
        if self.i != CORRUPT:
            self.session.approve(self.i, quorum, mu)
        masks = [self.mask(j, quorum, mu) for j in quorum if j != self.i]
        return functools.reduce(xor, masks, scale(lagrange(self.i, quorum), at(self.s, mu)))

    def round_2(self, message, a, mac, chall_2=None, start=0):
        """The last two arguments are what a coordinator would like the signer to use."""
        dropped, mu = self.group.dropped, digest_of(self.group.pk, message)
        if dropped != "mac" and at([0] * 7 + self.mac_coefficients(a), mu)[7] != mac:
            raise Refused
        if dropped != "stored ch2" or chall_2 is None:
            chall_2 = self.chall_2
        if dropped != "own counter":
            start = 0
        _, digest = last_challenge(F.PRIME, self.group.p, chall_2, a, mu, start)
        revealed = F.revealed_nodes(self.group.p, hidden_leaves(self.group.p, digest))
        return {node: self.pad(node) for node in revealed}


class Session:
    """One presignature. An attack reads public, s_hat, k_hat and corrupt, and calls the rounds."""

    def __init__(self, group, pre):
        self.group, self.sid = group, group.rng.randbytes(16)
        self.signers = {i: Signer(self, i, pre.chall_2) for i in SIGNERS}
        self.corrupt = self.signers[CORRUPT]
        ticket = pre.a + [c for s in self.signers.values() for c in s.mac_coefficients(pre.a)]
        shares = [share(group.rng, c) for c in ticket]
        self.s_hat = {i: xor([x[i] for x in shares], s.s) for i, s in self.signers.items()}
        self.k_hat = {}
        for node, value in pre.nodes.items():
            if node:
                shares = share(group.rng, to_int(value))
                self.k_hat[node] = {i: shares[i] ^ s.pad(node) for i, s in self.signers.items()}
        early = pre.a if group.dropped == "a secret" else None
        self.public = dataclasses.replace(pre, a=early, nodes=None)
        self._answered, self._complete = {}, None

    def approve(self, i, quorum, mu):
        """Single use as defined in the paper: all complete requests have one digest."""
        quorum = frozenset(quorum)
        answered = self._answered.get((quorum, mu), set()) | {i}
        if answered >= quorum - {CORRUPT}:
            if self._complete not in (None, mu) and self.group.dropped != "single use":
                raise Refused
            self._complete = mu
        self._answered[quorum, mu] = answered

    def ticket(self, message, quorum=(1, 2, 3)):
        """Round 1 as an honest coordinator runs it."""
        mu = digest_of(self.group.pk, message)
        terms = [xor(self.signers[i].round_1(quorum, message),
                     scale(lagrange(i, quorum), at(self.s_hat[i], mu))) for i in quorum]
        return functools.reduce(xor, terms)

    def open(self, message, ticket, **wishes):
        """Round 2 with signers 2 and 3 and the corrupt one. Returns the nodes."""
        a, macs = ticket[:7], dict(zip(SIGNERS, ticket[7:]))
        pads = {i: self.signers[i].round_2(message, a, macs[i], **wishes) for i in (2, 3)}
        nodes = {}
        for node in pads[2].keys() & pads[3].keys():
            all_pads = {CORRUPT: self.corrupt.pad(node), 2: pads[2][node], 3: pads[3][node]}
            shares = {i: [self.k_hat[node][i] ^ pad] for i, pad in all_pads.items()}
            nodes[node] = to_bytes(interpolate(shares)[0], 16)
        return nodes

    def sign(self, message):
        """Both rounds. Returns the ticket, the nodes and the signature."""
        ticket = self.ticket(message)
        nodes = self.open(message, ticket)
        mu = digest_of(self.group.pk, message)
        return ticket, nodes, finish(F.PRIME, self.public, ticket[:7], nodes, mu)
