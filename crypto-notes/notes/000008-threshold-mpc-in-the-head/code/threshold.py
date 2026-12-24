"""The threshold protocol of Figure 1 for any selection signature.

A dealer stands in for the preprocessing functionality. The script signs with
every parameter set, at 2 of 3 and at 3 of 5, with plain and compact tables. It
also sends false requests, which the holders must refuse, and counts bytes.

    python3 threshold.py [--write DIR] [SET ...]

The exit status is 1 if a signature fails or a false request is answered.
With --write, each key, message and signature is written to DIR for reference.sh.
"""
import argparse
import hashlib
import pathlib
import random
import sys

import numpy as np

import schemes
from schemes import field

SEED_BYTES, NONCE_BYTES = 32, 16


def prf(key, length, *fields):
    """A vector of the given length from SHAKE256; each field is prefixed by its length."""
    state = hashlib.shake_256(key)
    for item in fields:
        state.update(len(item).to_bytes(8, "little") + item)
    return field.vector(state.digest(16 * length))


def message_digest(pk, msg):
    """The digest of (pk, msg) in K^2, as a vector."""
    return prf(b"digest", 2, pk, msg)


def lagrange(i, quorum):
    """The weight of point i in the interpolation at 0 from the points of quorum."""
    numerator = denominator = 1
    for j in quorum:
        if j != i:
            numerator = field.mul(numerator, j)
            denominator = field.mul(denominator, i ^ j)
    return field.mul(numerator, field.inverse(denominator))


def share(secret, t, points, rng):
    """Shamir shares of degree t - 1 of a vector."""
    coefficients = [field.vector(rng(secret.size)) for _ in range(t - 1)]
    shares = {}
    for i in points:
        value = np.zeros_like(secret)
        for c in reversed(coefficients):
            value = field.scale(i, value ^ c)
        shares[i] = value ^ secret
    return shares


def evaluate(coefficients, k, digest):
    """A ticket, or a share or pad of one, at Y = digest.

    The first k coefficients stand for a. Then each MAC has three: the constant
    term and the coefficients of Y1 and Y2.
    """
    y1, y2 = field.to_ints(digest)
    macs = coefficients[k:]
    value = macs[0::3] ^ field.scale(y1, macs[1::3]) ^ field.scale(y2, macs[2::3])
    return np.concatenate([coefficients[:k], value])


def new_sid(signers, rng):
    """A session identifier: the points of the signers, then a nonce."""
    return bytes(sorted(signers)) + rng(NONCE_BYTES)


def signers_of(sid):
    return list(sid[:-NONCE_BYTES])


class Holder:
    """A key holder. It keeps a seed and a short string for each session."""

    def __init__(self, scheme, pk, t, point, pair_keys):
        self.scheme, self.pk, self.t, self.point, self.pair_keys = scheme, pk, t, point, pair_keys
        self.pending, self.sessions = {}, {}

    def _expand(self, sid, seed):
        """MAC key (delta, beta), pad on the ticket and pad on the table."""
        k, m = self.scheme.hidden_length, len(signers_of(sid))
        lengths = [k + 2, 1, k + 3 * m, self.scheme.table_length]
        values = prf(seed, sum(lengths), self.pk, sid, bytes([self.point]))
        return np.split(values, np.cumsum(lengths)[:-1])

    def input(self, sid, rng):
        """The inputs to F_pre, once for each sid."""
        if sid in self.pending or sid in self.sessions:
            raise ValueError("sid is not new")
        self.pending[sid] = rng(SEED_BYTES)
        return self._expand(sid, self.pending[sid])

    def output(self, sid, pub):
        self.sessions[sid] = (self.pending.pop(sid), self.scheme.stored(pub))

    def round1(self, sid, quorum, msg):
        """The answer to a request that the caller has approved, or None."""
        if sid not in self.sessions:
            return None
        if len(set(quorum)) != len(quorum) or len(quorum) < self.t:
            return None
        if self.point not in quorum or not set(quorum) <= set(signers_of(sid)):
            return None
        seed, _ = self.sessions[sid]
        _, _, ticket_pad, _ = self._expand(sid, seed)
        digest = message_digest(self.pk, msg)
        pad = evaluate(ticket_pad, self.scheme.hidden_length, digest)
        answer = field.scale(lagrange(self.point, quorum), pad)
        for j in quorum:
            if j != self.point:
                answer ^= prf(self.pair_keys[j], len(answer), self.pk, sid,
                              bytes(sorted(quorum)), digest.tobytes())
        return answer

    def round2(self, sid, msg, a, mac):
        """The pads on the entries that the challenge selects, or None."""
        if sid not in self.sessions or a.shape != (self.scheme.hidden_length, 16):
            return None
        seed, stored = self.sessions[sid]
        delta, beta, _, table_pad = self._expand(sid, seed)
        tagged = field.to_ints(a) + field.to_ints(message_digest(self.pk, msg))
        if mac != field.to_ints(beta)[0] ^ field.inner(field.to_ints(delta), tagged):
            return None
        return self.scheme.phi(challenge(self.scheme, self.pk, stored, a, msg), table_pad)


def make_holders(scheme, pk, t, n, rng):
    """Holders at the points 1 to n, with a fresh key for each pair."""
    points = range(1, n + 1)
    keys = {frozenset((i, j)): rng(32) for i in points for j in points if i < j}
    return {i: Holder(scheme, pk, t, i, {j: keys[frozenset((i, j))] for j in points if j != i})
            for i in points}


def challenge(scheme, pk, stored, a, msg):
    return scheme.sel(scheme.last_hash(scheme.inp(pk, stored, a), scheme.digest(msg)))


def preprocess(scheme, sk, t, sid, holders, rng):
    """The functionality F_pre. Returns pub and the padded shares of ticket and table."""
    signers = signers_of(sid)
    inputs = {i: holders[i].input(sid, rng) for i in signers}
    pub, a, x = scheme.pre(sk, rng)
    k = scheme.hidden_length
    parts = [a]
    for j in signers:
        delta, beta, _, _ = inputs[j]
        on_a = field.inner(field.to_ints(delta[:k]), field.to_ints(a))
        parts += [beta ^ field.from_ints([on_a]), delta[k:]]
    ticket_shares = share(np.concatenate(parts), t, signers, rng)
    table_shares = share(x, t, signers, rng)
    padded_tickets = {i: ticket_shares[i] ^ inputs[i][2] for i in signers}
    padded_tables = {i: table_shares[i] ^ inputs[i][3] for i in signers}
    for i in signers:
        holders[i].output(sid, pub)
    return pub, padded_tickets, padded_tables


class Coordinator:
    """The untrusted coordinator of one session. It holds the outputs of F_pre."""

    def __init__(self, scheme, sid, pub, padded_tickets, padded_tables):
        self.scheme, self.sid, self.pub = scheme, sid, pub
        self.padded_tickets, self.padded_tables = padded_tickets, padded_tables

    def ticket(self, quorum, msg, answers):
        """(a, MAC of each signer) from the answers of round 1."""
        k = self.scheme.hidden_length
        digest = message_digest(self.pub["pk"], msg)
        value = np.zeros((k + len(signers_of(self.sid)), 16), np.uint8)
        for i in quorum:
            padded = evaluate(self.padded_tickets[i], k, digest)
            value ^= answers[i] ^ field.scale(lagrange(i, quorum), padded)
        return value[:k], dict(zip(signers_of(self.sid), field.to_ints(value[k:])))

    def signature(self, msg, a, answers):
        """The signature from t answers of round 2, or None if it does not verify."""
        scheme, pk = self.scheme, self.pub["pk"]
        ch = challenge(scheme, pk, scheme.stored(self.pub), a, msg)
        z = 0
        for i, pads in answers.items():
            own_share = scheme.phi(ch, self.padded_tables[i]) ^ pads
            z = z ^ field.scale(lagrange(i, list(answers)), own_share)
        sig = scheme.enc(self.pub, a, ch, z)
        return sig if scheme.verify(pk, scheme.digest(msg), sig) else None


def size(value):
    """Bytes in a string or an array."""
    return value.nbytes if isinstance(value, np.ndarray) else len(value)


def false_requests(coordinator, holders, quorum, msg, a, macs):
    """Requests of round 2 that no complete request supports, for each signer."""
    sid, other = coordinator.sid, b"another message"
    pk = coordinator.pub["pk"]
    # One member of the quorum answers for another message, so the masks do not cancel.
    mixed = {i: holders[i].round1(sid, quorum, other if i == quorum[0] else msg) for i in quorum}
    mixed_a, mixed_macs = coordinator.ticket(quorum, msg, mixed)
    altered = a.copy()
    altered[0, 0] ^= 1
    longer = np.concatenate([a, message_digest(pk, msg)])
    signers = signers_of(sid)
    for i in signers:
        neighbour = signers[signers.index(i) - 1]
        yield i, msg, mixed_a, mixed_macs[i]
        yield i, other, mixed_a, mixed_macs[i]
        yield i, msg, altered, macs[i]
        yield i, other, a, macs[i]
        yield i, other, longer, macs[i]
        yield i, msg, a, macs[neighbour]


def run(name, compact, t, n, coins, directory):
    rng = coins.randbytes
    scheme = schemes.load(name, compact)
    sk, pk = scheme.gen(rng)
    holders = make_holders(scheme, pk, t, n, rng)
    points = list(holders)
    sid = new_sid(points, rng)
    coordinator = Coordinator(scheme, sid, *preprocess(scheme, sk, t, sid, holders, rng))

    msg = f"a message for {name}, {t} of {n}".encode()
    quorum = sorted(coins.sample(points, coins.randint(t, n)))
    first = {i: holders[i].round1(sid, quorum, msg) for i in quorum}
    a, macs = coordinator.ticket(quorum, msg, first)
    second = {i: holders[i].round2(sid, msg, a, macs[i]) for i in coins.sample(points, t)}
    sig = coordinator.signature(msg, a, second)

    requests = list(false_requests(coordinator, holders, quorum, msg, a, macs))
    refused = sum(holders[i].round2(sid, *request) is None for i, *request in requests)
    valid = sig is not None
    other = valid and scheme.verify(pk, scheme.digest(b"another message"), sig)
    table = "compact" if compact else "plain"
    if directory and valid:
        stem = directory / f"{name}.{table}.{t}of{n}"
        for suffix, data in ((".pk", pk), (".msg", msg), (".sig", sig)):
            pathlib.Path(str(stem) + suffix).write_bytes(data)
    seed, stored = holders[points[0]].sessions[sid]
    public = sum(size(value) for key, value in coordinator.pub.items() if key != "pk")
    print(f"{name:22} {table:7} {t}/{n}  {'yes' if valid else 'NO':>5} {'YES' if other else 'no':>5}"
          f" {refused:3}/{len(requests):<3}"
          f" {size(first[quorum[0]]):6} {16 * scheme.answer_length:6} {len(seed) + len(stored):6}"
          f" {public:8} {size(coordinator.padded_tickets[points[0]]):6} {size(coordinator.padded_tables[points[0]]):8}"
          f" {len(sig or b''):6}", flush=True)
    return valid, other, refused, len(requests)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", type=pathlib.Path)
    parser.add_argument("sets", nargs="*", default=schemes.NAMES)
    args = parser.parse_args()
    if args.write:
        args.write.mkdir(parents=True, exist_ok=True)
    print("Bytes: round 1 and round 2 (at most) are sent by one holder; 'keeps' is its state for a session;")
    print("'public' is pub without pk; 'ticket' and 'table' are the padded shares of one holder.")
    print(f"{'set':22} {'table':7} t/n  valid other refused round1 round2  keeps"
          f"   public ticket    table    sig")
    results = [run(name, compact, t, n, random.Random(f"{name} {compact} {t} {n}"), args.write)
               for name in args.sets for compact in (False, True) for t, n in ((2, 3), (3, 5))]
    valid, other, refused, requests = (sum(column) for column in zip(*results))
    print(f"{valid} of {len(results)} signatures verify, {other} verify on another message; "
          f"{refused} of {requests} false requests of round 2 refused")
    if valid < len(results) or other or refused < requests:
        sys.exit("threshold.py: a check failed")


if __name__ == "__main__":
    main()
