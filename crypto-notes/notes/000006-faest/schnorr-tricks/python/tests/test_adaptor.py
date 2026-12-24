"""Sales of a key, at full size. Copying a party stands for replaying one session's state."""

import copy
import itertools
from unittest import mock

import adaptor
import estimates
from adaptor import LINK, Holder, Signer
from aes import VerifierAlgebra
from common import Refused, cut, to_bytes, xor
from faest import Faest
from tests import TestCase, first_commit, flip

MESSAGE = b"pay"


class AdaptorTest(TestCase):
    def setUp(self):
        super().setUp()
        self.use(Faest("EM-128f", "v3"))

    def use(self, scheme):
        self.scheme = scheme
        self.key, self.public_key = scheme.generate_keys(self.random)
        self.t, self.target = scheme.generate_keys(self.random)

    def start(self):
        holder = Holder(self.scheme, self.t, self.target, self.random)
        return holder, self.signer(holder.first_message)

    def signer(self, first_message):
        return Signer(self.scheme, self.key, self.public_key, MESSAGE, self.target,
                      first_message, self.random)

    def offer(self, holder, signer):
        return holder.offer(self.public_key, MESSAGE, signer.second_message)

    def assert_signer_refuses(self, reason, signer, offer):
        with self.assertRaisesRegex(Refused, reason):
            copy.copy(signer).presign(offer, self.fail)

    def test_a_sale_and_its_retry(self):
        for variant in ("v3", "prime"):
            self.use(scheme := Faest("EM-128f", variant))
            records, signatures = [], []
            for _ in range(2):
                holder, signer = self.start()
                offer = self.offer(holder, signer)
                presignature = signer.presign(offer, records.append)
                signatures.append(holder.complete(presignature))
                sent = holder.first_message, signer.second_message, offer, presignature
                self.assertEqual([len(message) for message in sent], [32, 17, 8466, 4170])
                self.assert_verdict(False, scheme, self.public_key, MESSAGE, presignature)
                self.assert_verdict(True, scheme, self.public_key, MESSAGE, signatures[-1])
                self.assert_signer_refuses("session used", signer, offer)
                self.assertRaisesRegex(Refused, "session used", self.offer, holder, signer)

            for signature in signatures:
                found = adaptor.extract(scheme, records, MESSAGE, signature)
                self.assertEqual(found, (self.target, self.t))
            # A signer that drops the record of an abandoned session pays for nothing.
            self.assertIsNone(adaptor.extract(scheme, records[1:], MESSAGE, signatures[0]))

            self.assertIsNone(adaptor.extract(scheme, records, MESSAGE, flip(signatures[0], 0)))
            plain = scheme.sign(self.key, self.public_key, MESSAGE, self.random(16))
            self.assertIsNone(adaptor.extract(scheme, records, MESSAGE, plain))
            *starts, _ = itertools.accumulate(scheme.layout.values(), initial=0)
            flips = [flip(presignature, start) for start in starts]
            for bad in (records[0].presignature, plain, presignature[1:], bytes(4170), *flips):
                self.assertRaises(Refused, holder.complete, bad)

    def test_a_presignature_on_another_iv(self):
        """It is refused before s is used, so that the verdict says nothing about s."""
        holder, signer = self.start()
        self.assertRaisesRegex(Refused, "no offer", holder.complete, bytes(4170))
        with mock.patch.object(LINK, "make_proof", return_value=b""):
            self.offer(holder, signer)
        plain = self.scheme.sign(self.key, self.public_key, MESSAGE, self.random(16))
        holder.node = min(self.scheme.parse(plain).opened)
        self.assertRaisesRegex(Refused, "not this session", holder.complete, plain)

    def test_what_the_hashes_cover(self):
        """With a dead generator, the coins still depend on the secrets and the statement."""
        zero, other = bytes(16), self.random(16)
        statement = adaptor.Statement(bytes(32), self.target, zero, bytes(32), zero)
        changed = [statement._replace(**{name: flip(value, 0)})
                   for name, value in statement._asdict().items()]

        def proof_root(statement=statement, t=zero, s=zero):
            return first_commit(LINK, lambda: LINK.make_proof(statement, t, s, bytes(32)))[2]

        self.assert_distinct([proof_root(), proof_root(t=other), proof_root(s=other),
                              *map(proof_root, changed)])
        self.assertNotEqual(LINK.hash(4, bytes(48), 16), self.scheme.hash(4, bytes(48), 16))

        holder, signer = self.start()
        holder.random = signer.random = bytes
        holders, signers = [holder, copy.copy(holder)], [signer, copy.copy(signer)]
        holders[1].t = signers[1].key = other
        with (mock.patch.object(LINK, "make_proof", return_value=bytes(8386)),
              mock.patch.object(LINK, "check_proof")):
            offer, _ = (self.offer(each, signer) for each in holders)
            calls = [first_commit(self.scheme, lambda: each.presign(offer, self.fail))
                     for each in signers]
        self.assert_distinct(each.s for each in holders)
        self.assert_distinct(value for _, _, root, _, _, high in calls for value in (root, high))

    def test_size_of_the_proof(self):
        statement = adaptor.Statement(bytes(32), self.target, bytes(16), bytes(32), bytes(16))
        algebra, wires = mock.Mock(wraps=VerifierAlgebra(1)), [(0, 1)] * LINK.witness_bits
        constraints = LINK.constraints(algebra, wires, statement)
        algebra.booleans.assert_called_once_with(wires)
        self.assertEqual((LINK.witness_bits, len(constraints), LINK.signature_bytes),
                         (2624, 3025, 8386))

    def test_bad_requests(self):
        holder, signer = self.start()
        for node in (0, 1, 2, 127, 255):
            with self.assertRaisesRegex(Refused, "node"):
                copy.copy(holder).offer(self.public_key, MESSAGE, bytes(16) + bytes([node]))
        self.public_key = flip(self.public_key, 20)
        self.assertRaisesRegex(Refused, "not our key", self.signer, holder.first_message)
        with self.assertRaisesRegex(Refused, "not our key"):
            Holder(self.scheme, self.t, flip(self.target, 20))

    def test_altered_offers(self):
        holder, signer = self.start()
        offer = self.offer(copy.copy(holder), signer)
        for bad in (offer[:-1], offer + b"\0"):
            self.assert_signer_refuses("length", signer, bad)
        for bad in (flip(offer, 0), flip(offer, 31), self.offer(self.start()[0], signer)):
            self.assert_signer_refuses("commitment", signer, bad)
        for end in itertools.accumulate([48, 16, 16, *LINK.layout.values()]):
            self.assert_signer_refuses("proof", signer, flip(offer, end - 1))
        for message, reply in ((b"another", signer.second_message),
                               (MESSAGE, flip(signer.second_message, 0))):
            misdirected = copy.copy(holder).offer(self.public_key, message, reply)
            self.assert_signer_refuses("proof", signer, misdirected)

    @mock.patch.object(LINK, "check_satisfied", lambda constraints: None)
    def test_proofs_of_false_statements(self):
        holder, signer = self.start()
        nonce, children, ciphertext, _ = cut(self.offer(holder, signer), 32, 32, 16, 8386)
        context, z = adaptor.session(
            self.scheme, self.public_key, MESSAGE, self.target, holder.iv_pre, holder.node)
        for truth, *claim, t in ((True, children, ciphertext, self.t),
                                 (False, flip(children, 0), ciphertext, self.t),
                                 (False, flip(children, 31), ciphertext, self.t),
                                 (False, children, flip(ciphertext, 5), self.t),
                                 (False, children, flip(ciphertext, 5), flip(self.t, 5))):
            statement = adaptor.Statement(context, self.target, z, *claim)
            proof = LINK.make_proof(statement, t, holder.s, self.random(32))
            self.assertEqual(LINK.check_proof(statement, proof), truth)
            if not truth:
                self.assert_signer_refuses("proof", signer, b"".join([nonce, *claim, proof]))

        self.t = b"\3" + self.random(15)  # a key that the specification excludes cannot sign
        self.target = self.scheme.public_key(self.t, self.random(16))
        with mock.patch.object(self.scheme, "is_key"):
            holder, signer = self.start()
        self.assert_signer_refuses("proof", signer, self.offer(holder, signer))

    @mock.patch.object(LINK, "make_proof", lambda *arguments: b"")
    def test_neither_party_can_repeat_an_iv(self):
        holder, signer = self.start()
        ivs = {xor(holder.nonce[:16], self.signer(holder.first_message).nonce) for _ in range(100)}
        for _ in range(100):
            self.offer(holder := self.start()[0], signer)
            ivs.add(holder.iv_pre)
        self.assertEqual(len(ivs), 200)

    @mock.patch.object(adaptor, "LEAST_WEIGHT", 64)  # no attempt is thinned out, to save time
    def test_faults_release_nothing(self):
        holder, signer = self.start()
        while signer.node not in range(15, 31):
            holder, signer = self.start()
        offer = self.offer(copy.copy(holder), signer)
        with self.assertRaises(OSError):
            copy.copy(signer).presign(offer, mock.Mock(side_effect=OSError("disk full")))

        def faulty_prove(state, key):
            Faest.prove(self.scheme, state, key).a[0] ^= 1
            return state

        with mock.patch.object(self.scheme, "prove", faulty_prove):
            self.assert_signer_refuses("self-check", signer, offer)
        with mock.patch.object(adaptor, "keep", lambda node, opened, coin: 2 * node + 1 in opened):
            self.assert_signer_refuses("self-check", signer, offer)

        # A rewound signer with a dead generator builds different trees for different offers.
        signer.random = bytes
        first, second = (self.scheme.parse(copy.copy(signer).presign(each, [].append)).opened
                         for each in (offer, self.offer(holder, signer)))
        self.assertEqual(set(first.values()) & set(second.values()), {bytes(16)})

    def test_nodes_are_drawn_in_proportion_to_weight(self):
        while not (challenge := self.scheme.challenge(self.random(15) + bytes(1))):
            pass
        expected = [node for node in challenge.opened for depth in range(2, 7)
                    if (node + 1) >> depth == 1 for _ in range(2 ** (6 - depth))]
        coins = [challenge.digest[:15] + to_bytes(coin, 32) for coin in range(len(expected))]
        with mock.patch.object(adaptor, "hashed", side_effect=coins):
            self.assertCountEqual([adaptor.draw_node(self.scheme, b"") for _ in coins], expected)

    def test_thinning_restores_the_law_of_the_challenge(self):
        """Exactly, with a sample of challenges standing in for the set of all of them."""
        openings = estimates.sample_openings(300)
        drawn, kept = estimates.adaptor_rates(openings)
        for opened in openings:
            nodes = adaptor.weighted_nodes(opened)
            self.assertGreaterEqual(len(nodes), adaptor.LEAST_WEIGHT)
            chance = sum(drawn[node] / kept[node] * adaptor.keep(node, opened, bytes([coin]))
                         for node in set(nodes) for coin in range(len(nodes))) / len(nodes)
            self.assertAlmostEqual(chance, 1)
