"""The lemmas on correctness and rejection, as their text stands, where noise and searches are in reach.

At the draft's parameters no search finds noise outside the margin or runs through every message. Here
the same definitions run with a small n and q, or with a wider distribution.
"""
import functools, itertools, random

import test_answers as answers
from test_answers import CHECK, LEVELS, flipped
from verus import Seq, Spec, Struct, eq

spec, draw = Spec(), random.Random(2)
noise = lambda n: Seq(draw.randbytes(n))
own = spec.params
spec.replace("params", lambda s: getattr(s, "changed", None) or own(s))
answers.use_libraries(spec)
correct = spec.lemma("lemma_correct_for_seed")
fails = spec.lemma("lemma_fails_outside_margin")
accepts = spec.lemma("lemma_accepts_only_encapsulations")


def variant(level, ephemeral=False, **changed):
    """The set of this level with some parameters changed."""
    s = Struct(level=LEVELS[level], prg="Prg::Shake", ephemeral=ephemeral)
    s.changed = Struct(**{**vars(own(s)), **changed})
    return s, s.changed


def inputs(p):
    return noise(spec.seed_len(p)), noise(p.len_sec // 8), noise(p.len_salt // 8)


class Lemmas(answers.Deep):
    def test_decode_is_right_exactly_in_the_margin(self):
        inside, outside = spec.lemma("lemma_decode_encode"), spec.lemma("lemma_decode_outside_margin")
        for level in LEVELS:
            s, p = variant(level)
            q, half = 2 ** p.log_q, 2 ** (p.log_q - p.b - 1)
            for val, x in itertools.product((0, 1, 2 ** p.b - 1), range(-q // 2, q // 2)):
                self.assertEqual(spec.dc(p, (spec.ec(p, val) + x) % q) == val, spec.in_margin(p, x))
            for x in (-q // 2, -1, 0, q // 2 - 1):
                self.same([spec.centered(p, x + k * q) for k in range(-3, 4)], [x] * 7)
            for (i, j), k, (x, right) in itertools.product(((0, 0), (3, 5), (7, 7)), (-1, 0, 2), (
                    (-half - 1, False), (-half, True), (half - 1, True), (half, False))):
                u, x = noise(8 * p.b), x + k * q
                error = lambda a, b: x if (a, b) == (i, j) else 0
                m = spec.matrix(8, 8, lambda a, b: (spec.encode(p, spec.bits(u))[a][b] + error(a, b)) % q)
                self.same([f(s, u, error, m) for f in inside], [right and k == 0, right])
                self.same([f(s, u, x, m, i, j) for f in outside], [not right, not right])

    def test_noise_inside_and_outside_the_margin(self):
        """At q = 2^10 the noise falls on both sides, and decapsulation is right exactly inside."""
        for (level, n), ephemeral in itertools.product((("640", 16), ("976", 8), ("1344", 16)), (False, True)):
            s, p = variant(level, ephemeral, n=n, log_q=10)
            seen = set()
            for _ in range(30):
                case = (s, *inputs(p))
                holds, right = (f(*case) for f in correct)
                self.assertEqual(holds, right)
                beyond = [at for at in itertools.product(range(8), repeat=2) if fails[0](*case, *at)]
                self.assertEqual(holds, not beyond)
                self.assertEqual(fails[1](*case, 0, 0), not holds)
                seen.add(holds)
            self.assertEqual(seen, {False, True})

    def test_noise_in_the_support_is_not_enough(self):
        """The n, q and B of FrodoKEM-640, with every sample 12 or -12."""
        s, p = variant("640", t_x=Seq([-1] * 13))
        case = (s, *inputs(p))
        self.same([f(*case) for f in correct], [False, False])
        self.assertTrue(fails[1](*case, 0, 0))

    def test_a_key_that_loads_need_not_decapsulate(self):
        s, p = variant("976", n=16)
        seed, u, salt = inputs(p)
        pk, sk = spec.keygen(p, seed)
        c, ss = spec.encaps(p, pk, u, salt)
        at = p.len_sec // 8 + len(pk)
        other = Seq(sk[:at] + [sk[at] != 1, 0] + sk[at + 2:])
        self.assertTrue(spec.is_loadable(p, other) and all(f(s, seed, u, salt) for f in correct))
        self.same(spec.decaps(p, c, other), spec.shake(p, Seq(c + sk[:p.len_sec // 8]), p.len_sec))

    def test_seed_form(self):
        s, p = variant("976", n=16)
        seed = inputs(p)[0]
        form, sec = spec.seed_form(p, seed), p.len_sec // 8
        self.same([spec.is_seed_form(p, flipped(form, at)) for at in range(len(form))],
                  [at < sec for at in range(len(form))])
        self.assertFalse(spec.is_seed_form(p, Seq(form + [0])) or spec.is_seed_form(p, Seq(form[:-1])))

    def test_rejection_over_all_messages(self):
        """With messages of one byte the search for an encapsulation is complete. Decapsulation keeps the
        lemma on every ciphertext with one bit changed. Without its check, or half of it, it does not."""
        s, p = variant("640", n=8, n_hat=2, log_q=16, len_sec=8)
        spec.candidates[:] = [Seq([x]) for x in range(256)]
        seed, u, salt = inputs(p)
        pk, sk = spec.keygen(p, seed)
        encaps = spec.encaps
        once = functools.cache(lambda pk, u, salt: encaps(p, Seq(pk), Seq(u), Seq(salt)))
        spec.replace("encaps", lambda _, *given: once(*map(bytes, given)))
        c, ss = spec.encaps(p, pk, u, salt)
        first, second = spec.packed_len(p), spec.packed_len(p) + spec.c2_len(p)
        changed = {at: flipped(c, at // 8, 1 << at % 8) for at in range(8 * second)}
        changed[8 * second] = flipped(c, second)
        self.assertTrue(all(f(s, sk, x) for f in accepts for x in (c, *changed.values())))
        self.assertFalse(eq(ss, spec.shake(p, Seq(c + sk[:1]), 8)))
        decaps = spec.decaps
        for check, within in (("true", range(8 * second + 1)), ("big_c == big_c1", range(8 * first)),
                              ("b1 == b2", range(8 * first, 8 * second))):
            spec.replace("decaps", spec.altered("decaps", CHECK, check))
            broken = [at for at, x in changed.items() if not accepts[1](s, sk, x)]
            honest = accepts[1](s, sk, c)
            spec.replace("decaps", decaps)
            self.assertTrue(honest and len(broken) > len(within) // 2 and set(broken) <= set(within), check)
        spec.replace("encaps", encaps)
        spec.candidates.clear()
