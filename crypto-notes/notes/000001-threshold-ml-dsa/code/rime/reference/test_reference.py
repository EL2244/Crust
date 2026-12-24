#!/usr/bin/env python3
"""Cheating parties and malformed input. Each refusal stands beside a run that passes. Run: python3 -m unittest"""
import unittest

import fips
import keygen
import repair
import two_signers
from core import Abort, pack, unpack
from honest import KINDS, World, yes
from suites import BOUND, SUITES, params, suite_of


def flip(b, at): return b[:at] + bytes([b[at] ^ 1]) + b[at + 1:]


def key(name, T, N, options=0):
    for k in range(16):
        world = World(bytes([k]) * 32)
        try:
            return world, *world.make_key(params(suite_of(SUITES[name].byte + options), T, N))
        except Abort:
            pass


class Options(unittest.TestCase):
    def test_the_open_and_one_round_suites_take_no_option(self):
        for byte in (9, 10, 13):
            self.assertIsNotNone(suite_of(byte))
            for bits in range(32, 256, 32):
                self.assertIsNone(suite_of(byte + bits))
        self.assertIsNotNone(suite_of(1 + 224))


class Base(unittest.TestCase):
    def refused(self, why, party, call, *inputs):
        with self.assertRaises(Abort) as e:
            call(*inputs)
        self.assertEqual((str(e.exception), e.exception.party), (why, party))

    def committed(self, signers=(1, 2)):
        signer, session = KINDS[self.g.P.form]
        xs = {i: signer(keygen.recover(self.seeds[i], self.world.description, self.data)) for i in signers}
        co = session(self.g, {i: x.offer(bytes([i]) * 48) for i, x in xs.items()})
        co.take_commitments({i: xs[i].commit(b, bytes([9 + i]) * 48) for i, b in co.commit_requests({i: bytes(32) for i in xs}).items()})
        return xs, co


class Standards(Base):
    def test_kmacxof256_sample_4(self):
        out = fips.kmacxof256(bytes(range(0x40, 0x60)), bytes(range(4)), b"My Tagged Application").read(64)
        self.assertEqual(out[:16].hex(), "1755133f1534752aad0748f2c706fb5c")


class KeyGeneration(Base):
    def run_with(self, change, T=3, N=3, last=lambda certifications: certifications):
        """A run in which change(k, i, reply) may alter the reply of round k to party i, and last(certifications) the certifications."""
        world = World(bytes(32))
        seeds = {i: world.fresh(f"identity/{i}") for i in range(1, N + 1)}
        d = keygen.describe(params(SUITES["gaussian-65"], T, N), b"test", [keygen.identity(s)[0] for s in seeds.values()])
        parties, co = {i: keygen.Party(s, d, bytes(32)) for i, s in seeds.items()}, keygen.Coordinator(d)
        messages = {i: p.message() for i, p in parties.items()}
        for k in range(1, 5):
            messages = {i: parties[i].step(change(k, i, b)) for i, b in co.replies(messages).items()}
        return co.recovery_data(last(messages))

    def test_replies(self):
        self.run_with(lambda k, i, b: b)
        at = lambda round_, party, place: lambda k, i, b: flip(b, place) if (k, i) == (round_, party) else b
        self.refused("the own entry was changed", 0, self.run_with, at(1, 1, 0))
        self.refused("empty deal", 0, self.run_with, at(1, 2, 100))
        self.refused("signature", 0, self.run_with, at(2, 2, 5))
        self.refused("tag", 0, self.run_with, lambda k, i, b: flip(b, len(b) - 1) if (k, i) == (3, 2) else b)
        self.refused("opening", 0, self.run_with, at(4, 2, 0))
        self.refused("too long", 0, self.run_with, lambda k, i, b: b + b"\0")

    def test_a_signed_false_coin_names_its_party(self):
        seeds = [bytes([i]) * 32 for i in (1, 2)]
        d = keygen.describe(params(SUITES["masked-65"], 2, 2), b"test", [keygen.identity(s)[0] for s in seeds])
        parties, co = {i: keygen.Party(s, d, bytes(32)) for i, s in enumerate(seeds, 1)}, keygen.Coordinator(d)
        first = {i: p.message() for i, p in parties.items()}
        first[1] = flip(first[1], 40)  # Party 1 lists another digest of its coin, and signs this view.
        parties[1].mine = first[1], b""
        second = {i: parties[i].step(b) for i, b in co.replies(first).items()}
        self.refused("coin", 1, co.replies, second)

    def test_split_view_fails_at_the_signatures(self):
        self.refused("signature", 0, self.run_with, lambda k, i, b: flip(b, 0) if (k, i) == (1, 2) else b)

    def test_a_run_ends_at_its_first_failed_test(self):
        seeds = [bytes([i]) * 32 for i in (1, 2)]
        d = keygen.describe(params(SUITES["masked-65"], 2, 2), b"test", [keygen.identity(s)[0] for s in seeds])
        parties = {i: keygen.Party(s, d, bytes(32)) for i, s in enumerate(seeds, 1)}
        replies = keygen.Coordinator(d).replies({i: p.message() for i, p in parties.items()})
        parties[2].step(replies[2])
        self.refused("too long", 0, parties[1].step, replies[1] + b"\0")
        self.refused("the run is over", 0, parties[1].step, replies[1])

    def test_descriptions(self):
        keys = bytes(2592) + bytes([1]) * 2592
        for head, good in ((b"\1\1\2\2\0", True), (b"\2\1\2\2\0", False), (b"\1\x42\2\2\0", False), (b"\1\x89\2\2\0", False),
                           (b"\1\x0b\2\2\0", False), (b"\1\x21\2\2\0\3\0", True), (b"\1\x21\2\2\0\2\0", False), (b"\1\x21\2\2\0\x0d\0", False)):
            keygen.read_description(head + keys) if good else self.refused("no such parameter set", 0, keygen.read_description, head + keys)

    def test_recovery_data(self):
        data = self.run_with(lambda k, i, b: b)
        keygen.check(data)
        # The network can change a certification, so a change names nobody.
        self.refused("certification", 0, keygen.check, flip(data, 4 + 9 + 3 * 2592))
        self.refused("certification", 0, self.run_with, lambda k, i, b: b, 3, 3, lambda c: c | {2: flip(c[2], 0)})
        self.refused("the description does not list this seed's key", 0, keygen.recover, bytes(32), keygen.check(data).d.bytes, data)

    def test_certifications_of_other_lengths_are_refused(self):
        # The sum of the lengths is right.
        self.refused("certification", 0, self.run_with, lambda k, i, b: b, 3, 3, lambda c: {1: c[1] + b"\0", 2: c[2], 3: c[3][:-1]})
        self.refused("certification", 0, self.run_with, lambda k, i, b: b, 3, 3, lambda c: {1: c[1], 2: c[2], 3: c[3][:-1]})

    def test_recovery_takes_the_trusted_description_alone(self):
        world, seeds, data = key("masked-65", 2, 2)
        g, trusted = keygen.check(data), world.description
        self.assertEqual(keygen.recover(seeds[1], trusted, data).g.gid, g.gid)
        keygen.acknowledge(seeds[1], trusted, g.gid, data, bytes(32))
        # The party trusts another name, another co-signer, a shorter or a longer string. All certifications in the data are true.
        for other in (flip(trusted, 5), flip(trusted, len(trusted) - 1), trusted[:-1], trusted + data[4 + len(trusted):][:1], b""):
            self.refused("the data hold another description", 0, keygen.recover, seeds[1], other, data)
            self.refused("the data hold another description", 0, keygen.acknowledge, seeds[1], other, g.gid, data, bytes(32))


class Masked(Base):
    @classmethod
    def setUpClass(cls):
        cls.world, cls.seeds, cls.data = key("masked-65", 2, 3)
        cls.g = keygen.check(cls.data)

    def test_a_state_serves_once(self):
        xs, co = self.committed()
        requests = co.reveal_requests(b"", b"m")
        values = {i: xs[i].reveal(b, yes) for i, b in requests.items()}
        self.refused("no state for this step", 0, xs[1].reveal, requests[1], yes)
        requests = co.sign_requests(values)
        values = {i: xs[i].sign(b) for i, b in requests.items()}
        self.refused("no state for this step", 0, xs[1].sign, requests[1])
        self.assertTrue(co.finish(values))

    def test_a_failed_test_uses_the_state_up(self):
        xs, co = self.committed()
        requests = co.reveal_requests(b"", b"m")
        self.refused("not approved", 0, xs[2].reveal, requests[2], lambda *_: False)
        self.refused("no state for this step", 0, xs[2].reveal, requests[2], yes)
        xs[1].reveal(requests[1], yes)
        for why, change in (("not a signer set of this party", lambda b: b[:64] + b"\6\0" + b[66:]),
                            ("the own digest is not listed", lambda b: flip(b, 66)), ("too short", lambda b: b[:99])):
            xs, co = self.committed()
            request = co.reveal_requests(b"", b"m")[1]
            self.refused(why, 0, xs[1].reveal, change(request), yes)
            self.refused("no state for this step", 0, xs[1].reveal, request, yes)
        xs, co = self.committed()
        request = co.reveal_requests(b"", b"m")[1]
        self.refused("no state for this step", 0, xs[1].sign, request[:64] + bytes(96))  # A step out of order finds no state.
        xs[1].reveal(request, yes)

    def test_false_seed_and_false_response(self):
        xs, co = self.committed()
        values = {i: xs[i].reveal(b, yes) for i, b in co.reveal_requests(b"", b"m").items()}
        self.refused("opening", 2, co.sign_requests, values | {2: flip(values[2], 0)})
        self.refused("silence", 0, co.sign_requests, values | {2: b""})
        self.refused("silence", 0, type(co), self.g, {1: bytes(64), 2: b""})
        requests = co.sign_requests(values)
        self.refused("a seed does not open its digest", 0, xs[1].sign, flip(requests[1], 64 + 48))
        xs, co = self.committed()
        values = {i: xs[i].sign(b) for i, b in co.sign_requests({i: xs[i].reveal(b, yes) for i, b in co.reveal_requests(b"", b"m").items()}).items()}
        self.assertTrue(co.finish(values))
        wrong = values[2][:2] + pack(unpack(values[2][2:], 23) // 2, 23)
        self.assertIsNone(co.finish(values | {2: wrong}))  # A wrong response under masks names nobody.


class Bound(Base):
    def test_a_co_signer_must_vouch_for_the_session(self):
        self.world, self.seeds, self.data = key("flags-65", 2, 3, BOUND)
        self.g = keygen.check(self.data)
        for change, refusal in ((lambda b: b, None), (lambda b: flip(b, len(b) - 1), "tag")):
            xs, co = self.committed()
            requests = co.sign_requests({i: xs[i].reveal(b, yes) for i, b in co.reveal_requests(b"", b"m").items()})
            self.refused(refusal, 0, xs[1].sign, change(requests[1])) if refusal else xs[1].sign(requests[1])
        xs, co = self.committed()
        one, other = co.reveal_requests(b"", b"another message"), co.reveal_requests(b"", b"m")
        self.refused("opening", 0, co.sign_requests, {1: xs[1].reveal(one[1], yes), 2: xs[2].reveal(other[2], yes)})
        xs, co = self.committed()
        request = co.reveal_requests(b"", b"m")[1]
        self.refused("another signer set", 0, xs[1].reveal, request[:64] + b"\5\0" + request[66:], yes)


class Open(Base):
    @classmethod
    def setUpClass(cls):
        cls.world, cls.seeds, cls.data = key("open-65", 2, 3)
        cls.g = keygen.check(cls.data)

    def test_the_judge(self):
        xs, co = self.committed()
        values = {i: xs[i].reveal(b, yes) for i, b in co.reveal_requests(b"", b"m", bytes(32)).items()}
        self.refused("audit", 1, co.sign_requests, values | {1: flip(values[1], 50)})
        self.refused("session signature", 2, co.sign_requests, values | {2: flip(values[2], 300)})
        values = {i: xs[i].sign(b) for i, b in co.sign_requests(values).items()}
        self.assertTrue(co.finish(values))
        codes, at = unpack(values[1][:3], 2)[:11], 3
        for code in codes:
            if code == 1:
                self.refused("a response is long", 1, co.finish, values | {1: flip(values[1], at)})
            if code == 2:
                self.refused("a false excuse", 1, co.finish, values | {1: flip(values[1], at)})
            at += [0, 3200, 48, 0][code]
        self.assertTrue({1, 2} <= set(codes))


class Coordinators(Base):
    FORMS = (("masked-65", 0), ("flags-65", 0), ("masked-65", BOUND), ("open-65", 0))

    def test_a_first_handle_of_another_length_names_its_sender(self):
        for name, options in self.FORMS + (("stamped-87", 0), ("plain-87", 0)):
            g = keygen.check(key(name, 2, 3, options)[2])
            session = KINDS[g.P.form][1]
            session(g, {1: bytes(64), 2: bytes(64)})
            for size in (63, 65):
                self.refused("handle", 2, session, g, {1: bytes(64), 2: bytes(size)})

    def test_the_value_of_the_host_is_judged_first(self):
        for name, options in self.FORMS:
            self.world, self.seeds, self.data = key(name, 2, 3, options)
            self.g = keygen.check(self.data)
            xs, co = self.committed()
            requests = co.reveal_requests(b"", b"m", *[bytes(32)] * (name == "open-65"))
            early = xs[2].reveal(requests[2], yes)
            false = [("too short", early[:-1]), ("too long", early + bytes(1))] + [("opening", flip(early, 0))] * (not options)
            if name == "open-65":
                false += [("audit", flip(early, 50)), ("session signature", flip(early, 300))]
            for why, value in false:
                self.refused(why, 2, two_signers.remote_request, co, 2, requests, value)
            two_signers.reveal_and_sign(xs[1], 2, two_signers.remote_request(co, 2, requests, early), yes)


class Repair(Base):
    def test_repair(self):
        world, seeds, data = key("estimates-65", 3, 5)
        record, g, new = world.confirm(seeds, data), keygen.check(data), bytes([7]) * 32
        ek = repair.device_key(new, g.d.pid, record, 2, g.gid)[1]
        self.refused("another key than the published one", 0, repair.device_key, new, g.d.pid, record, 2, bytes(64))
        parcels = [repair.assist(seeds[j], keygen.recover(seeds[j], world.description, data), 2, ek, yes) for j in (1, 4, 5)]
        again, before = keygen.recover(new, world.description, data, 2, repair.rebuild(new, g.gid, data, 2, parcels)), keygen.recover(seeds[2], world.description, data)
        self.assertEqual((again.key, again.pair, again.seeds), (before.key, before.pair, before.seeds))
        self.refused("seeds are missing", 0, repair.rebuild, new, g.gid, data, 2, parcels[1:])
        self.refused("another key than the one asked for", 0, repair.rebuild, new, bytes(64), data, 2, parcels)
        self.refused("seeds are missing", 0, repair.rebuild, new, g.gid, data, 2, [flip(parcels[0], 9)] + parcels[1:])
        self.refused("not admitted", 0, repair.assist, seeds[1], keygen.recover(seeds[1], world.description, data), 2, ek, lambda *_: False)
        helper = keygen.recover(seeds[1], world.description, data)
        self.refused("a fault", 0, repair.assist, bytes(32), helper, 2, ek, yes)
        helper.seeds = {U: bytes(32) for U in helper.seeds}
        self.refused("a fault", 0, repair.assist, seeds[1], helper, 2, ek, yes)


if __name__ == "__main__":
    unittest.main()
