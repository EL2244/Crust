"""Tests of the clauses of Figure 1 in threshold.py that honest runs do not exercise.

Each test uses a key with one more holder than there are signers, at thresholds 2 and 3.
The tests read the seeds of holders in order to compute shares, pads and masks.

    python3 test_threshold.py [SET ...]
"""
import copy
import hashlib
import io
import itertools
import pathlib
import random
import sys
import tempfile
from contextlib import contextmanager, redirect_stdout
from unittest import mock

import numpy as np

import schemes
import threshold
from schemes import field
from threshold import evaluate, lagrange, message_digest, prf, signers_of

MSG, OTHER = b"a message", b"another message"


class Setting:
    """A key with t-out-of-(m + 1) holders and two sessions among the same m signers."""

    def __init__(self, name, t, m):
        self.rng = random.Random(f"{name} {t} {m}").randbytes
        self.scheme, self.t = schemes.load(name, compact=True), t
        self.k = self.scheme.hidden_length
        self.sk, self.pk = self.scheme.gen(self.rng)
        self.holders = threshold.make_holders(self.scheme, self.pk, t, m + 1, self.rng)
        points = list(self.holders)
        self.outsider = points[1]
        self.signers = [i for i in points if i != self.outsider]
        self.sid, self.coordinator = self.session()
        self.second_sid, self.second_coordinator = self.session()

    def session(self):
        sid = threshold.new_sid(self.signers, self.rng)
        outputs = threshold.preprocess(self.scheme, self.sk, self.t, sid, self.holders, self.rng)
        return sid, threshold.Coordinator(self.scheme, sid, *outputs)

    def inputs(self, i, sid=None):
        """(delta, beta, pad on the ticket, pad on the table) of signer i."""
        sid = sid or self.sid
        return self.holders[i]._expand(sid, self.holders[i].sessions[sid][0])

    def shares(self, c):
        """The shares of the ticket and of the table in the session of coordinator c, by signer."""
        return {i: np.concatenate([c.padded_tickets[i], c.padded_tables[i]])
                ^ np.concatenate(self.inputs(i, c.sid)[2:]) for i in self.signers}

    def ticket(self, quorum, msg=MSG):
        answers = {i: self.holders[i].round1(self.sid, quorum, msg) for i in quorum}
        return self.coordinator.ticket(quorum, msg, answers)

    def mask(self, i, j, sid, quorum, msg):
        """What the key of the pair (i, j) adds to the answer of i, up to the same under another key."""
        altered = copy.copy(self.holders[i])
        altered.pair_keys = {**altered.pair_keys, j: bytes(32)}
        return self.holders[i].round1(sid, quorum, msg) ^ altered.round1(sid, quorum, msg)


def interpolate(values):
    result = 0
    for i, value in values.items():
        result = result ^ field.scale(lagrange(i, list(values)), value)
    return result


def subsets(points, least, most=None):
    for size in range(least, (most or len(points)) + 1):
        yield from map(list, itertools.combinations(points, size))


def differ(u, v):
    """Do two vectors differ in every entry?"""
    return u.shape == v.shape and bool((u != v).any(axis=1).all())


def distinct(*vectors):
    rows = [row.tobytes() for row in np.concatenate(vectors)]
    return len(set(rows)) == len(rows)


@contextmanager
def digests(table):
    """Replaces the digest of some messages by chosen pairs of field elements."""
    original = threshold.message_digest
    threshold.message_digest = lambda pk, msg: field.from_ints(table[msg])
    try:
        yield
    finally:
        threshold.message_digest = original


def test_encodings(s):
    """Inputs of the PRF are encoded injectively; sid is new and names the signers."""
    key = bytes(32)
    assert differ(prf(key, 1, b"ab", b"c"), prf(key, 1, b"a", b"bc"))
    assert differ(prf(key, 1, b"a"), prf(key[:-1] + b"\1", 1, b"a"))
    assert bytes(prf(key, 1, b"ab")) == hashlib.shake_256(key + bytes([2, 0, 0, 0, 0, 0, 0, 0]) + b"ab").digest(16)
    assert s.sid != s.second_sid and signers_of(s.sid) == s.signers and len(s.sid) == len(s.signers) + 16
    assert list(s.holders) == list(range(1, len(s.signers) + 2))
    digest = message_digest(s.pk, MSG)
    assert digest.shape == (2, 16) and distinct(digest)
    assert differ(digest, message_digest(s.pk, OTHER)) and differ(digest, message_digest(s.pk[::-1], MSG))


def test_inputs(s):
    """Seeds are fresh; MAC keys and pads are disjoint parts of PRF_seed(pk, sid, i); one input for each sid."""
    sessions = [(i, sid) for i in s.signers for sid in (s.sid, s.second_sid)]
    seeds = [s.holders[i].sessions[sid][0] for i, sid in sessions]
    assert len(set(seeds)) == len(seeds) and set(map(len, seeds)) == {32}
    assert distinct(*(part for place in sessions for part in s.inputs(*place)))
    i, j = s.signers[:2]
    other_key = copy.copy(s.holders[i])
    other_key.pk = s.pk[::-1]
    under = lambda holder, sid, seed: np.concatenate(holder._expand(sid, seed))
    assert distinct(under(s.holders[i], s.sid, seeds[0]), under(s.holders[i], s.second_sid, seeds[0]),
                    under(s.holders[j], s.sid, seeds[0]), under(other_key, s.sid, seeds[0]),
                    under(s.holders[i], s.sid, seeds[0][:-1] + bytes([seeds[0][-1] ^ 1])))
    pending = threshold.new_sid(s.signers, s.rng)
    s.holders[i].input(pending, s.rng)
    assert s.holders[i].round1(pending, s.signers, MSG) is None
    for sid in (pending, s.sid):
        try:
            s.holders[i].input(sid, s.rng)
        except ValueError:
            continue
        raise AssertionError("a second input for one sid")
    assert not s.holders[s.outsider].sessions and not s.holders[j].pending


def test_sharing(s):
    """Shares have degree t - 1 and fresh coefficients, and F_pre publishes no share and no entry of a or x."""
    fresh = []
    for c in (s.coordinator, s.second_coordinator):
        shares = s.shares(c)
        secret = interpolate({i: shares[i] for i in s.signers[:s.t]})
        for group in subsets(s.signers, 1):
            value = interpolate({i: shares[i] for i in group})
            assert np.array_equal(value, secret) if len(group) >= s.t else differ(value, secret)
        noise = [shares[i] ^ secret for i in s.signers]
        if s.t > 2:   # the random parts of two shares are not proportional
            u, v = map(field.to_ints, noise[:2])
            assert field.mul(u[0], v[1]) != field.mul(u[1], v[0])
        # The first entry of a table can be a part of the key, which all sessions share.
        fresh += noise + [np.delete(secret, len(c.padded_tickets[s.signers[0]]), axis=0)]
        published = [*c.pub.values(), *c.padded_tickets.values(), *c.padded_tables.values()]
        published = b"".join(bytes(np.ascontiguousarray(v)) if isinstance(v, np.ndarray) else v for v in published)
        assert not any(row.tobytes() in published for row in np.concatenate([secret, *shares.values()]))
    assert distinct(*fresh)


def test_round1_refusals(s):
    i, rest = s.signers[0], s.signers[1:]
    holder = s.holders[i]
    for sid, quorum in ((s.sid[:-1] + bytes([s.sid[-1] ^ 1]), s.signers),   # unknown sid
                        (s.sid, [i] + rest[:s.t - 2]),                       # fewer than t
                        (s.sid, [i, i] + rest[:s.t - 2]),                    # t entries, one repeated
                        (s.sid, [i] + rest[:1] + rest[:s.t - 1]),            # t members, one repeated
                        (s.sid, rest[:s.t]),                                 # without the holder
                        (s.sid, [i, s.outsider] + rest[:s.t - 1])):          # a holder outside S
        assert holder.round1(sid, quorum, MSG) is None, quorum
    assert s.holders[s.outsider].round1(s.sid, s.signers + [s.outsider], MSG) is None


def test_masks(s):
    """Each pair has its own key and masks every entry, by sid, Q and both parts of the digest."""
    keys = {frozenset((i, j)): key for i, h in s.holders.items() for j, key in h.pair_keys.items()}
    assert len(set(keys.values())) == len(keys) and set(map(len, keys.values())) == {32}
    with digests({MSG: [5, 7], b"1": [6, 7], b"2": [5, 8]}):
        for i, j in zip(s.signers, s.signers[1:] + s.signers[:1]):
            masks = [s.mask(i, j, s.sid, q, MSG) for q in subsets(s.signers, s.t) if i in q and j in q]
            assert np.array_equal(masks[-1], s.mask(i, j, s.sid, s.signers[::-1], MSG))
            masks += [s.mask(i, j, sid, s.signers, msg)
                      for sid, msg in ((s.second_sid, MSG), (s.sid, b"1"), (s.sid, b"2"))]
            assert distinct(*masks, np.zeros((1, 16), np.uint8))


def test_partial_quorum(s):
    """t - 1 corrupt signers and the answer of one of two honest members do not give the ticket."""
    corrupt, (i, j) = s.signers[:s.t - 1], s.signers[s.t - 1:s.t + 1]
    quorum, digest = corrupt + [i, j], message_digest(s.pk, MSG)
    padded = {p: evaluate(s.coordinator.padded_tickets[p], s.k, digest) for p in quorum}
    known = {c: padded[c] ^ evaluate(s.inputs(c)[2], s.k, digest) for c in corrupt}
    a, macs = s.ticket(quorum)
    ticket = np.concatenate([a, field.from_ints(macs.values())])

    def guess(keys):
        """The ticket, if the masks under these keys are all that hides the pad of i."""
        answer = s.holders[i].round1(s.sid, quorum, MSG)
        for key in keys:
            answer ^= prf(key, len(answer), s.pk, s.sid, bytes(quorum), digest.tobytes())
        return interpolate({**known, i: padded[i] ^ field.scale(field.inverse(lagrange(i, quorum)), answer)})

    keys = [s.holders[c].pair_keys[i] for c in corrupt]
    assert differ(guess(keys), ticket)
    assert np.array_equal(guess(keys + [s.holders[i].pair_keys[j]]), ticket)


def test_round2_refusals(s):
    """The MAC has a constant term, covers each entry of a and of the digest, and is tested in full."""
    with digests({MSG: [5, 7], b"1": [6, 7], b"2": [5, 8], b"twice": [10, 14]}):
        a, macs = s.ticket(s.signers)
        for i in s.signers:
            ask = lambda msg, a, mac: s.holders[i].round2(s.sid, msg, a, mac)
            assert ask(MSG, a, macs[i]) is not None
            assert s.holders[i].round2(s.second_sid, MSG, a, macs[i]) is None
            assert s.holders[i].round2(s.sid[:-1], MSG, a, macs[i]) is None
            assert ask(b"1", a, macs[i]) is None and ask(b"2", a, macs[i]) is None
            assert ask(b"twice", field.scale(2, a), field.mul(2, macs[i])) is None
            assert ask(MSG, a[:-1], macs[i]) is None and ask(MSG, np.concatenate([a, a[:1]]), macs[i]) is None
            for entry in range(s.k):
                altered = a.copy()
                altered[entry, 15] ^= 0x80
                assert ask(MSG, altered, macs[i]) is None
            for bit in range(128):
                assert ask(MSG, a, macs[i] ^ 1 << bit) is None
        assert s.holders[s.outsider].round2(s.sid, MSG, a, macs[s.signers[0]]) is None


def test_outputs(s):
    """All quorums give one ticket and one signature, shifted answers give none, and holders keep no state."""
    state = lambda: repr([vars(holder) for holder in s.holders.values()])
    before, msg = state(), b"a third message"
    a, macs = s.ticket(s.signers, msg)
    for quorum in subsets(s.signers, s.t):
        other_a, other_macs = s.ticket(quorum[::-1], msg)
        assert np.array_equal(a, other_a) and macs == other_macs
    answers = {i: s.holders[i].round2(s.sid, msg, a, macs[i]) for i in s.signers}
    signatures = {s.coordinator.signature(msg, a, {i: answers[i] for i in group})
                  for group in subsets(s.signers, s.t, s.t)}
    assert len(signatures) == 1 and None not in signatures
    # The answers uncover phi(x) and are computed from the stored part of pub.
    ch = threshold.challenge(s.scheme, s.pk, s.scheme.stored(s.coordinator.pub), a, msg)
    for i in s.signers:
        assert s.holders[i].sessions[s.sid][1] == s.scheme.stored(s.coordinator.pub)
        assert np.array_equal(answers[i], s.scheme.phi(ch, s.inputs(i)[3]))
    group = {i: answers[i].copy() for i in s.signers[:s.t]}
    group[s.signers[0]][-1, 0] ^= 1
    assert s.coordinator.signature(msg, a, group) is None
    assert state() == before


def test_script(s):
    """Masks do not cancel in mixed answers. The script writes what it signs and fails on each of three conditions."""
    def main(result, *arguments):
        with mock.patch.object(threshold, "run", return_value=result), mock.patch.object(sys, "argv", ["", *arguments]):
            try:
                threshold.main()
            except SystemExit as stop:
                return stop.code

    a, macs = s.ticket(s.signers)
    assert differ(next(threshold.false_requests(s.coordinator, s.holders, s.signers, MSG, a, macs))[2], a)
    with tempfile.TemporaryDirectory() as folder, redirect_stdout(io.StringIO()):
        folder = pathlib.Path(folder, "new", "signatures")
        assert main((True, False, 2, 2), "--write", str(folder)) is main((True, False, 2, 2), "--write", str(folder)) is None
        assert all(main(result) for result in ((False, False, 2, 2), (True, True, 2, 2), (True, False, 1, 2)))
        threshold.run(s.scheme.name, True, s.t, s.t, random.Random(0), folder)
        pk, msg, sig = (pathlib.Path(folder, f"{s.scheme.name}.compact.{s.t}of{s.t}.{end}").read_bytes()
                        for end in ("pk", "msg", "sig"))
        assert s.scheme.verify(pk, s.scheme.digest(msg), sig)


TESTS = [test_encodings, test_inputs, test_sharing, test_round1_refusals, test_masks, test_partial_quorum,
         test_round2_refusals, test_outputs, test_script]

if __name__ == "__main__":
    for name in sys.argv[1:] or ["mqom-gf16-fast-ct"]:
        for t, m in ((2, 3), (3, 5)):
            setting = Setting(name, t, m)
            for test in TESTS:
                test(copy.deepcopy(setting))
            print(f"{name:22} t = {t}, {m} signers of {m + 1} holders: {len(TESTS)} tests pass", flush=True)
