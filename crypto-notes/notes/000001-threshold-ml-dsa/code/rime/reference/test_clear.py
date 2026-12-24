#!/usr/bin/env python3
"""The clear form: honest runs, cheaters and disputes. Run: python3 -m unittest test_clear"""
import os
import unittest
from unittest import mock

import clear_form as cf
import fips
import keygen
import two_signers
from core import Abort, le
from demo import stock_verifies
from honest import yes
from open_form import frame, heard
from test_reference import Base, flip, key


class Clear(Base):
    @classmethod
    def setUpClass(cls):
        cls.world, cls.seeds, cls.data = key("clear-65", 2, 3)
        cls.g = keygen.check(cls.data)

    def signers(self, kind=cf.ClearSigner, which=(1, 2), cheat=2):
        return {i: (kind if i == cheat else cf.ClearSigner)(keygen.recover(self.seeds[i], self.world.description, self.data), self.seeds[i]) for i in which}

    def revealed(self, xs, mode=0, aud=bytes(32)):
        co = cf.ClearSession(self.g, {i: x.offer(os.urandom(48), mode) for i, x in xs.items()}, mode)
        co.take_commitments({i: xs[i].commit(b, os.urandom(48)) for i, b in co.commit_requests({i: os.urandom(32) for i in xs}).items()})
        return co, {i: xs[i].reveal(b, yes) for i, b in co.reveal_requests(b"", b"m", aud).items()}

    def settle(self, xs, co, dispute):
        def quiet(call):
            def run(i, b):
                try:
                    return call(xs[i], b)
                except Abort:
                    return None
            return run
        return cf.settle(co, dispute, quiet(lambda x, b: x.attest(b, os.urandom(32))), quiet(lambda x, b: x.accuse(b)))

    def test_signs_in_both_modes(self):
        for name, T, N in (("clear-65", 2, 3), ("clear-65", 3, 5), ("clear-87", 3, 3)):
            world, seeds, data = key(name, T, N)
            g, shares = keygen.check(data), {i: keygen.recover(seeds[i], world.description, data) for i in list(seeds)[-T:]}
            for mode in (0, 1) if N < 5 else (1,):
                sig = world.sign_clear(seeds, shares, b"c", b"m", mode)
                self.assertTrue(stock_verifies(g.P.suite.level, g.pk, b"c", b"m", sig))
                self.assertFalse(stock_verifies(g.P.suite.level, g.pk, b"c", b"n", sig))

    def test_a_wrong_residue_is_convicted(self):
        class Wrong(cf.ClearSigner):
            def pair_seeds(self, s, k): return {j: flip(x, 0) for j, x in super().pair_seeds(s, k).items()}

        class Stubborn(Wrong):
            def claim(self, s, j, x): return super().claim(s, j, x)[0], bytes(64)

        class Silent(Wrong):
            def attest(self, request, fresh): raise Abort("silent")
        for kind, result in ((Wrong, ([2], [])), (Stubborn, ([2], [])), (Silent, ([], [2]))):
            xs = self.signers(kind)
            co, values = self.revealed(xs)
            self.assertEqual(self.settle(xs, co, self.dispute(co.sign_requests, values)), result)

    def test_an_outsider_convicts_on_a_signed_false_hash_alone(self):
        class Liar(cf.ClearSigner):
            def claim(self, s, j, x): return super().claim(s, j, x)[0], bytes(64)
        xs = self.signers(Liar)
        co, _ = self.revealed(xs)
        said = {i: xs[i].attest(co.m[i].hd + le(3 - i, 2) + bytes(1), bytes(32)) for i in xs}
        name, pair = cf.numbered_cell(co.P, co, 1, 2, 0), xs[1].accuse(co.m[1].hd + said[2])
        self.assertTrue(cf.convicts(self.g, 2, 1, name, said[2], pair))
        for case in ((1, 2, name, said[1], pair), (1, 2, name, said[2], pair), (2, 3, name, said[2], pair), (2, 1, flip(name, 9), said[2], pair),
                     (2, 1, name, flip(said[2], 70), pair), (2, 1, name, said[2], flip(pair, 0)), (1, 2, name, said[1], flip(pair, 0)),
                     (2, 2, name, said[2], pair), (2, 4, name, said[2], pair), (2, 1, name[1:], said[2], pair)):
            self.assertFalse(cf.convicts(self.g, *case))

    def dispute(self, call, values):
        with self.assertRaises(cf.Dispute) as e:
            call(values)
        return e.exception

    def test_two_cheaters_cannot_stall(self):
        class Junk(cf.ClearSigner):
            def pair_seeds(self, s, k): return {j: flip(x, self.i) for j, x in super().pair_seeds(s, k).items()}
            def claim(self, s, j, x): return super().claim(s, j, x)[0], bytes([self.i]) * 64
            def accuse(self, request): return os.urandom(32)
        xs = {i: Junk(keygen.recover(self.seeds[i], self.world.description, self.data), self.seeds[i]) for i in (1, 2)}
        co, values = self.revealed(xs)
        self.assertEqual(self.settle(xs, co, self.dispute(co.sign_requests, values)), ([1, 2], []))

    def test_tags(self):
        xs = self.signers()
        co, values = self.revealed(xs)
        requests = co.sign_requests({1: values[1], 2: flip(values[2], len(values[2]) - 1)})
        signed = {i: xs[i].sign(b) for i, b in requests.items()}
        self.assertEqual(signed[1], bytes([1, 2, 0]))
        self.assertEqual(self.settle(xs, co, self.dispute(co.take_outcomes, signed)), ([2], []))
        co, values = self.revealed(xs)
        signed = {1: xs[1].sign(co.sign_requests(values)[1]), 2: bytes([1, 1, 0])}  # a false complaint
        self.assertEqual(self.settle(xs, co, self.dispute(co.take_outcomes, signed)), ([2], []))
        self.refused("a complaint about nobody", 2, co.take_outcomes, {1: signed[1], 2: bytes([1, 3, 0])})

    def test_no_key_opens_between_honest_parties(self):
        xs = self.signers()
        old = None
        for change in (lambda b: b, lambda b: flip(b, 0), lambda b: old):
            co, _ = self.revealed(xs)
            said = {i: xs[i].attest(co.m[i].hd + le(3 - i, 2) + bytes(1), bytes(32)) for i in xs}
            self.refused("no evidence", 0, xs[1].accuse, co.m[1].hd + change(said[2]))
            self.refused("no state for this step", 0, xs[2].attest, co.m[2].hd + le(1, 2) + bytes(1), bytes(32))
            self.refused("no evidence", 0, xs[2].accuse, co.m[2].hd + said[1])  # the refused call changed nothing
            old = said[2]
        co, values = self.revealed(xs)
        xs[1].a.pair[2] = flip(xs[1].a.pair[2], 0)
        self.refused("a fault", 0, xs[1].attest, co.m[1].hd + le(2, 2) + bytes(1), bytes(32))
        self.refused("no state for this step", 0, xs[1].sign, co.sign_requests(values)[1])

    def test_one_fault_in_attest_is_caught(self):
        class Faulty(cf.ClearSigner):
            calls = 0

            def claim(self, s, j, x):
                name, a = super().claim(s, j, x)
                self.calls += 1
                return name, flip(a, 0) if self.calls == self.at else a
        for at in (1, 2):
            xs = self.signers(Faulty)
            xs[2].at = at
            co, _ = self.revealed(xs)
            self.refused("a fault", 0, xs[2].attest, co.m[2].hd + le(1, 2) + bytes([4]), bytes(32))

    def test_split_audits_give_no_response(self):
        xs = self.signers()
        co = cf.ClearSession(self.g, {i: x.offer(os.urandom(48)) for i, x in xs.items()})
        co.take_commitments({i: xs[i].commit(b, os.urandom(48)) for i, b in co.commit_requests({i: os.urandom(32) for i in xs}).items()})
        other = xs[2].reveal(co.reveal_requests(b"", b"m", bytes([9]) * 32)[2], yes)
        own = xs[1].reveal(co.reveal_requests(b"", b"m", bytes(32))[1], yes)
        self.assertEqual(xs[1].sign(co.m[1].hd + own[:48] + other[:48] + other[-32:]), bytes([1, 2, 0]))

    def test_the_judge(self):
        xs = self.signers()
        co, values = self.revealed(xs)
        signed = {i: xs[i].sign(b) for i, b in co.sign_requests(values).items()}
        co.take_outcomes(signed)
        self.refused("a response is long", 2, co.take_outcomes, {1: signed[1], 2: flip(signed[2], len(signed[2]) - 9)})
        co, values = self.revealed(xs)
        self.refused("audit", 1, co.sign_requests, {1: flip(values[1], 50), 2: values[2]})

    def test_two_signers_in_one_round(self):
        xs, sig = self.signers(), None
        while not sig:
            co = cf.ClearSession(self.g, {i: x.offer(os.urandom(48)) for i, x in xs.items()})
            co.take_commitments({i: xs[i].commit(b, os.urandom(48)) for i, b in co.commit_requests({i: os.urandom(32) for i in xs}).items()})
            co.take_outcomes(self.world.two(0, co, xs, co.reveal_requests(b"", b"m", os.urandom(32)), 1))
            sig = co.signature()
        self.assertTrue(stock_verifies(65, self.g.pk, b"", b"m", sig))

    def test_a_first_handle_of_another_length_names_its_sender(self):
        cf.ClearSession(self.g, {1: bytes(64), 2: bytes(64)})
        for size in (63, 65):
            self.refused("handle", 2, cf.ClearSession, self.g, {1: bytes(64), 2: bytes(size)})

    def test_the_value_of_the_host_is_judged_first(self):
        xs = self.signers()
        co = cf.ClearSession(self.g, {i: x.offer(os.urandom(48)) for i, x in xs.items()})
        co.take_commitments({i: xs[i].commit(b, os.urandom(48)) for i, b in co.commit_requests({i: os.urandom(32) for i in xs}).items()})
        requests = co.reveal_requests(b"", b"m", bytes(32))
        early = xs[2].reveal(requests[2], yes)
        for why, value in (("too short", early[:-1]), ("too long", early + bytes(1)), ("opening", flip(early, 0)), ("audit", flip(early, 50))):
            self.refused(why, 2, two_signers.remote_request, co, 2, requests, value)
        self.refused("silence", 0, two_signers.remote_request, co, 2, requests, b"")
        self.assertEqual(co.suspects(), [2])
        reply = two_signers.reveal_and_sign(xs[1], 2, two_signers.remote_request(co, 2, requests, early), yes)
        value = two_signers.split_reply(co.P, reply)[0]
        self.refused("another local value", 0, two_signers.remote_request, co, 2, requests, flip(early, len(early) - 1))
        self.refused("another local value", 0, co.sign_requests, {1: value, 2: flip(early, len(early) - 1)})

    def test_silence_hides_no_dispute(self):
        world, seeds, data = key("clear-65", 3, 5)
        self.g = keygen.check(data)
        xs = {i: cf.ClearSigner(keygen.recover(seeds[i], world.description, data), seeds[i]) for i in (1, 2, 3)}
        co, values = self.revealed(xs)
        values[1] = flip(values[1], len(values[1]) - 33)  # Party 1 sends a false tag for party 2.
        signed = {i: xs[i].sign(b) for i, b in co.sign_requests(values).items()}
        with self.assertRaises(cf.Dispute) as e:
            co.take_outcomes(signed | {3: b""})
        self.assertEqual(self.settle(xs, co, e.exception), ([1], []))
        co, values = self.revealed(xs)
        self.refused("silence", 0, co.sign_requests, values | {3: b""})
        co, values = self.revealed(xs)
        signed = {i: xs[i].sign(b) for i, b in co.sign_requests(values).items()}
        self.refused("silence", 0, co.take_outcomes, signed | {3: b""})

    def test_frames_and_modes(self):
        framed = frame(self.g, 2, 4, b"request", b"reply")
        self.assertEqual([heard(self.g, *x, framed) for x in ((2, 4, b"request"), (1, 4, b"request"), (2, 5, b"request"), (2, 4, b""))],
                         [b"reply", b"", b"", b""])
        xs = self.signers()
        co = cf.ClearSession(self.g, {i: x.offer(os.urandom(48), 0) for i, x in xs.items()}, 1)
        self.refused("the handle has another mode", 0, xs[1].commit, co.commit_requests({i: bytes(32) for i in xs})[1], os.urandom(48))

    def test_accuse_verifies_twice(self):
        for verdicts in ((True, True), (True, False)):
            xs = self.signers()
            co, _ = self.revealed(xs)
            said = {i: xs[i].attest(co.m[i].hd + le(3 - i, 2) + bytes(1), bytes(32)) for i in xs}
            request = co.m[1].hd + flip(said[2], 0)  # A false hash, under a verifier whose verdicts are set.
            with mock.patch.object(fips.verify, "__wrapped__", side_effect=verdicts):
                if all(verdicts):
                    self.assertEqual(xs[1].accuse(request), xs[1].a.pair[2])
                else:
                    self.refused("no evidence", 0, xs[1].accuse, request)

    def test_respond(self):
        xs = self.signers()
        co, values = self.revealed(xs, 1)
        co.take_outcomes({i: xs[i].sign(b) for i, b in co.sign_requests(values).items()})
        none = co.m[1].hd + bytes(1)
        self.assertEqual((xs[1].respond(none), xs[1].respond(none)), (b"", b""))
        self.refused("no state for this step", 0, xs[1].respond, none)
        self.refused("these responses cannot be wanted", 0, xs[2].respond, co.m[2].hd + bytes([63]))


if __name__ == "__main__":
    unittest.main()
