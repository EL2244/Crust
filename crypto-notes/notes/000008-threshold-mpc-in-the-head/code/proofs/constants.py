"""Constants of the security bounds, in exact arithmetic unless a line says otherwise.

A closed form that is linear in q_p is checked at q_p = 0 and q_p = 2^64. The terms that it covers
are convex in q_p, so it holds in between. The script fails if a printed constant does not hold.
The shares of admissible index vectors (lower bounds) and the bits tested in grinding are read from
openings.out. The counts of calls and salt bits are compared with the sessions in hidden_calls.out.
"""
import re
from fractions import Fraction
from math import ceil, comb, expm1, factorial, log2, pi, sqrt
from pathlib import Path

LAMBDA, QP = 128, 2 ** 64


def rows(file, pattern):
    return re.findall(pattern, Path(__file__).with_name(file).read_text(), re.M)


SEL = {name: (Fraction(share), int(bits)) for name, share, bits in
       rows('openings.out', r'^(\S+) +([01]\.\d+) +\S+ +(\d+) ')}
RECORDED = [(name, *map(int, counts)) for name, *counts in
            rows('hidden_calls.out', r'^(\S+) +(\d+) +\d+ +(\d+) +(\d+) ')]


def compare_with_sessions(name, calls, hidden, salt_bits):
    sessions = [counts for set_name, *counts in RECORDED if set_name == name]
    assert sessions and all((pre, bits) == (calls, salt_bits) and h <= hidden for pre, h, bits in sessions), name


def two(exponent):
    return Fraction(2) ** exponent


def log2_up(x, digits=1):
    """Least multiple of 10^-digits that is at least log2 x."""
    s = 10 ** digits
    k = ceil(s * (log2(x.numerator) - log2(x.denominator))) - 2
    while x ** s > two(k):
        k += 1
    return k / s


def per_session(term):
    """The least c with term(q_p) <= c q_p for q_p <= 2^64."""
    assert term(0) == 0
    return term(QP) / QP


def depth(leaves):
    return (leaves - 1).bit_length()


def min_entropy():
    print('Min-entropy: bits of the free coefficients in a')
    for name, rho, field_bits in (('MQOM fast', 16, 8), ('MQOM short, shorter', 8, 16), ('Mirath fast', 16, 8),
                                  ('Mirath short', 11, 12), ('RYDE', 3, 53)):
        print(f'  {name:20} {2 * rho * field_bits}')
    print(f"  {'SDitH':20} {3 * LAMBDA}")


# ---- SDitH, Mirath and RYDE: seeds as keys

SEL_CALLS = 2 ** 14  # bound on the mean number of cipher calls of sel, for SDitH with grinding by the cipher


def calls_of_sel():
    print(f'Mean number of cipher calls of sel, below 2^{log2(SEL_CALLS):.0f}')
    for name in ('sdith-fast-cipherpow', 'sdith-short-cipherpow'):
        share, tested_bits = SEL[name]
        mean = 2 / (share * (two(-tested_bits) - two(-96)))
        assert mean < SEL_CALLS
        print(f'  {name:22} share at least {float(share)}, mean at most {ceil(mean)}')


def seeds_as_keys(name, tau, n, nb, nu0, salt_bits, nu, a, b, sel=0, hashed=False):
    """Checks eps_zk <= a q' 2^-128 + q_p 2^-b."""
    leaves = tau * n
    d, rec = depth(leaves), 2 * (leaves - 1) + (nb + 2) * leaves
    hidden = lambda qp: qp * tau * (2 * d + nb + 2)
    if name.startswith('sdith'):
        compare_with_sessions(name, rec, hidden(1), salt_bits)
    factor = lambda qp: (nu0 + 1) * nu + hidden(qp) * two(-LAMBDA)

    def rest(qp):
        m = hidden(qp)
        return ((factor(qp) * (rec + sel) * qp + qp * tau * (d + comb(nb + 2, 2)) + Fraction(m * (nu0 - 1), 2))
                * two(-LAMBDA) + m * m * two(-LAMBDA - salt_bits)
                + Fraction(2 * m ** (nu + 1), factorial(nu + 1)) * two(-salt_bits * nu)
                + hashed * qp * qp * two(-2 * LAMBDA))
    assert factor(QP) <= a and per_session(rest) <= two(-b), name
    assert tau * (d + comb(nb + 2, 2)) * two(-LAMBDA) < two(-117)   # uniform blocks of some key repeat
    print(f'  {name:22} D + 1 = {d + 1}, nu = {nu}, Rec <= {rec}, term in q_p 2^{log2_up(per_session(rest), 2):.2f}: '
          f"eps_zk <= {a} q' 2^-128 + q_p 2^-{b}")


def all_seeds_as_keys():
    print('Seeds as keys, ideal cipher')
    seeds_as_keys('sdith-fast', 18, 128, 9, 1, 103, 4, 9, 109)
    seeds_as_keys('sdith-fast-cipherpow', 17, 128, 9, 1, 102, 4, 9, 109, SEL_CALLS)
    seeds_as_keys('sdith-short', 11, 2048, 9, 1, 103, 4, 9, 106)
    seeds_as_keys('sdith-short-cipherpow', 11, 2048, 9, 1, 102, 4, 9, 106, SEL_CALLS)
    # Blocks of a stream: each column of a matrix and each element of the mask fills whole bytes.
    for name, tau, n, nb, b in (('Mirath, RYDE fast', 17, 256, 5, 106), ('RYDE short', 12, 2048, 5, 103),
                                ('RYDE faster', 30, 32, 5, 103), ('Mirath 2.0.1 1a-short', 11, 4096, 5, 103),
                                ('Mirath 2.0.1 1b-short', 11, 4096, 6, 103), ('Mirath 2.1.0 1a-short', 12, 2048, 5, 103),
                                ('Mirath 2.1.0 1b-short', 12, 2048, 6, 103)):
        seeds_as_keys(name, tau, n, nb, tau + 2, LAMBDA, 3, 3 * tau + 10, b, hashed=True)
    print('Seeds as keys, hybrid bound from one key, q_p tau (D + 1) q_p calls 2^-128: '
          'least power of two q_p at which it exceeds 1')
    for name, tau, n, nb, sel, level in (
            ('sdith-fast', 18, 128, 9, 0, 53), ('sdith-fast-cipherpow', 17, 128, 9, SEL_CALLS, 53),
            ('sdith-short', 11, 2048, 9, 0, 52), ('sdith-short-cipherpow', 11, 2048, 9, SEL_CALLS, 52),
            ('Mirath, RYDE fast', 17, 256, 5, 0, 53), ('RYDE short', 12, 2048, 5, 0, 52), ('RYDE faster', 30, 32, 5, 0, 54),
            ('Mirath 2.0.1 1a-short', 11, 4096, 5, 0, 52), ('Mirath 2.0.1 1b-short', 11, 4096, 6, 0, 51),
            ('Mirath 2.1.0 1a-short', 12, 2048, 5, 0, 52), ('Mirath 2.1.0 1b-short', 12, 2048, 6, 0, 52)):
        leaves = tau * n
        least = lambda calls: next(k for k in range(65) if tau * (depth(leaves) + 1) * calls * 4 ** k > 2 ** LAMBDA)
        # The fewest calls: no sel, and hashed commitments where the scheme has them.
        fewest = 2 * (leaves - 1) + (nb + 2 * name.startswith('sdith')) * leaves
        assert least(fewest) == level and least(fewest + sel) == level, name
        print(f'  {name:22} 2^{level}')


# ---- MQOM: salts as keys

NU = 4


class Mqom:
    def __init__(self, name, tau, log_n, w, variables, base_bits):
        self.name, self.tau, self.log_n, self.w, self.n = name, tau, log_n, w, 2 ** log_n
        self.one_tree, self.share = name.endswith('ot'), SEL[name][0]
        key_bits, extension_bits = variables * base_bits, 8 if log_n <= 8 else 16
        self.equations = key_bits // extension_bits
        self.equation_blocks = ceil((variables + comb(variables + 1, 2)) * extension_bits / LAMBDA)
        leaves, per_leaf = tau * self.n, 2 + ceil((key_bits + LAMBDA) / LAMBDA)
        self.salt_bits = 104 if self.one_tree else 112
        self.hidden = tau * ((depth(leaves) if self.one_tree else log_n - 1) + per_leaf)
        self.rec = (leaves - 1 if self.one_tree else tau * (self.n - 2)) + per_leaf * leaves
        # A tweak is selector + 4 index. All differ, and their last bit is 0.
        tweaks = [s + 4 * e for e in range(tau) for s in (0, 1)]
        tweaks += [3 + 4 * (e + 64 * b) for e in range(tau) for b in range(per_leaf - 2)]
        tweaks += ([2 + 4 * k for k in range(1, leaves)] if self.one_tree
                   else [2 + 4 * (e + 64 * j) for e in range(tau) for j in range(log_n)])
        assert len(set(tweaks)) == len(tweaks) and max(tweaks) < 2 ** (LAMBDA - self.salt_bits - 1)
        compare_with_sessions(name, self.rec, self.hidden, self.salt_bits)
        assert SEL[name][1] == w - 1
        # The condition of Theorem 5.1 of the specification, and the size of its main term.
        assert (log_n - 1) * tau >= 72 + log2(LAMBDA) and (log_n - 1) * tau + w == LAMBDA

    def eps_1(self, qp, seeded=False):
        """With seeded, the roots of correlated trees may come from one seed."""
        hidden = self.hidden + seeded * self.tau
        return comb(qp, NU + 1) * two(-self.salt_bits * NU) + qp * qp * hidden * two(-LAMBDA - self.salt_bits)

    def eps_zk(self, qp, calls, guess=0, seeded=False):
        """With probability guess for each guess in PGOW."""
        q_e = calls + qp * self.rec
        pgow = 0 if self.one_tree else 2 * NU * q_e * guess
        return (((2 if self.one_tree else 1) * q_e + seeded * calls) * NU * two(-LAMBDA) + pgow
                + self.eps_1(qp, seeded))

    def cap_on_sel(self, qp):
        """If each trial succeeds with probability at least p, then (2 q_p + 200) / p trials give fewer
        than q_p successes with probability at most e^-100 < 2^-144."""
        return 2 * (2 * qp + 200) / (self.share * (two(1 - self.w) - two(-40)))

    def key_only(self, qp, q, calls):
        """Theorem 5.1 without eps_mq, for the forger that runs q_p sessions itself, with tau + 2 in place
        of 3, the term for two seeds with one commitment, and the step from messages to strings."""
        trials = (2 * qp + 200) / self.share
        gives_up = 4 * two(-144) + 2 * qp * (qp + 2 ** 14) * two(-222)
        q_ic = calls + qp * self.rec + self.cap_on_sel(qp)
        q_ro = 2 * q + 1 + self.equations + qp * (2 * self.tau + 3) + trials
        return ((q_ro * (1 + two(-68)) + q_ic * (Fraction(4, 3) + two(-6)) + 1) * two(-LAMBDA) + gives_up
                + ((self.tau + 2) * q_ro ** 2 + (4 * self.n + 1) * q_ro * q_ic + 2 * q_ic ** 2
                   + Fraction((q + 2 * qp + 1) ** 2, 2)) * two(-2 * LAMBDA))

    def pre(self, qp, q, calls, seeded=False):
        """The bound on Adv^pre without eps_mq, if a guess in PGOW succeeds with probability 2^-128."""
        return (self.key_only(qp, q, calls) + self.eps_zk(qp, calls, two(-LAMBDA), seeded)
                + 3 * qp * (q + qp) * two(-2 * LAMBDA))


MQOM = [Mqom('mqom-gf16-fast-ct', 17, 8, 9, 64, 4), Mqom('mqom-gf16-short-ct', 12, 11, 8, 64, 4),
        Mqom('mqom-gf2-shorter-ct', 10, 12, 18, 160, 1), Mqom('mqom-gf16-fast-ot', 17, 8, 9, 64, 4),
        Mqom('mqom-gf16-short-ot', 12, 11, 8, 64, 4), Mqom('mqom-gf2-shorter-ot', 10, 13, 8, 160, 1)]


def salts_as_keys():
    print(f'Salts as keys (MQOM), nu = {NU}')
    for s in MQOM:
        small, linear = s.eps_1(QP), per_session(lambda qp: s.eps_zk(qp, 0))
        assert small <= two(-95 if s.one_tree else -104)
        assert 'fast' not in s.name or linear <= two(-110 if s.one_tree else -111)
        print(f"  {s.name:20} hidden calls <= {s.hidden}, Rec <= {s.rec}, eps_1 <= 2^{log2_up(small):.1f}, "
              f"{(2 if s.one_tree else 1) * NU} q' 2^-128 + q_p 2^{log2_up(linear, 2):.2f}"
              + ('' if s.one_tree else f", {2 * NU} (q' + {s.rec} q_p) guesses, in all "
                 f"{3 * NU} q' 2^-128 + q_p 2^{log2_up(per_session(lambda qp: s.eps_zk(qp, 0, two(-LAMBDA))), 2):.2f}"))
    print("Roots from one seed: 8 q' in place of 4 q'")
    for s in MQOM[:3]:
        small, linear = s.eps_1(QP, True), per_session(lambda qp: s.eps_zk(qp, 0, 0, True))
        assert small <= two(-104) and s.eps_zk(0, 1, 0, True) == 8 * two(-LAMBDA)
        assert s.eps_zk(0, 1, two(-LAMBDA), True) == 16 * two(-LAMBDA)   # with plain guessing
        assert 'fast' not in s.name or linear <= two(-111)
        print(f'  {s.name:20} hidden calls <= {s.hidden + s.tau}, eps_1 <= 2^{log2_up(small):.1f}, '
              f'term in q_p 2^{log2_up(linear, 2):.2f}')


def keys_of_gen():
    print('From the keys of Gen to uniform instances: equations, blocks of each, delta, equal keys')
    for s in MQOM[:3]:
        delta = s.equations * comb(s.equation_blocks, 2) * two(-LAMBDA)
        equal_keys = comb(s.equations, 2) * two(-LAMBDA)
        assert delta <= two(-104) and equal_keys <= two(-119)
        print(f'  {s.name[:-3]:20} {s.equations}, {s.equation_blocks}, 2^{log2_up(delta):.1f}, 2^{log2_up(equal_keys):.1f}')


def whole_bound():
    cap, gen = max(s.cap_on_sel(QP) for s in MQOM), max(s.equations * s.equation_blocks for s in MQOM)
    assert cap < 2 ** 84 and gen < 2 ** 14
    assert all(s.rec + s.cap_on_sel(QP) / QP < 2 ** 15 for s in MQOM if 'fast' in s.name)   # Sim and sel, one session
    print(f'Cipher calls of the key-only forger: at most 2^{log2_up(cap):.1f} for sel, and {gen} for Gen')
    print("Adv^pre - eps_mq <= (A q' + B q) 2^-128 + (q_p + 1) 2^C + (D q^2 + E q q' + F q'^2) 2^-256 if a guess in")
    print("PGOW succeeds with probability 2^-128; it is below 1 up to q' = 2^G with q = 2^64, and up to q = q' = 2^H")
    for s, seeded in [(s, False) for s in MQOM] + [(MQOM[0], True)]:
        pre = lambda qp, q, calls: s.pre(qp, q, calls, seeded)
        f = lambda q, calls: pre(QP, q, calls) - pre(QP, 0, 0)   # a polynomial of degree 2
        a, b = (4 * f(0, 1) - f(0, 2)) / 2, (4 * f(1, 0) - f(2, 0)) / 2
        squares = [x * two(2 * LAMBDA) for x in (f(1, 0) - b, f(1, 1) - f(0, 1) - f(1, 0), f(0, 1) - a)]
        sessions = max(pre(0, 0, 0), pre(QP, 0, 0) / (QP + 1))
        below = lambda bound: max(k for k in range(1000, 1270) if bound(int(2 ** (k / 10))) < 1) / 10
        cipher, both = below(lambda x: pre(QP, QP, x)), below(lambda x: pre(QP, x, x))
        assert a <= (10 if s.one_tree else 18 if seeded else 14) * two(-LAMBDA) and b <= 3 * two(-LAMBDA)
        assert 'fast' not in s.name or sessions <= two(-109) and squares[0] <= 77 and squares[1:] == [2050, 2]
        assert cipher >= (123 if seeded else 124) and both >= (122 if 'fast' in s.name else 119)
        print(f"  {s.name + ', one seed' * seeded:28} A {float(a * 2 ** LAMBDA):.2f}, B {float(b * 2 ** LAMBDA):.2f}, "
              f'C {log2_up(sessions, 2):.2f}, D {float(squares[0])}, E {squares[1]}, F {squares[2]}, '
              f'G {cipher:.1f}, H {both:.1f}')
    for a, limit in ((14, 124), (18, 123)):
        printed = lambda q, calls: ((a * calls + 3 * q) * two(-128) + (QP + 1) * two(-109)
                                    + (77 * q * q + 2050 * q * calls + 2 * calls * calls) * two(-256))
        values = printed(2 ** 64, 2 ** limit), printed(2 ** 122, 2 ** 122)
        assert max(values) < 1
        print(f"  With A, ..., F = {a}, 3, -109, 77, 2050, 2: {float(values[0]):.3f} at (q, q') = (2^64, 2^{limit}), "
              f'{float(values[1]):.3f} at (2^122, 2^122)')


def budgets_in_lean():
    print('Terms for one signature from budgets that hold on every path, as in lean/')
    print(f"  {'enc, fast-ot':22} 8 * 61033 calls: 2^{log2_up(8 * 61033 * two(-LAMBDA)):.1f}")
    print(f"  {'sel, SDitH cipherpow':22} 9 * 3 * 2^33 calls: 2^{log2_up(9 * 3 * 2 ** 33 * two(-LAMBDA)):.1f}")


def birthday_search():
    print('Birthday search if iota is known, expected counts in floating point (log2): messages, hash calls, AES calls')
    for s in MQOM:
        share = float(s.share)
        messages = sqrt(pi / 2 * s.n ** s.tau * share)
        print(f'  {s.name:20} {log2(messages):.1f}, {log2(messages * (3 + 1 / share)):.1f}, '
              f'{log2(messages * 2 ** s.w / share):.1f}')


# ---- Three parties, end to end

def end_to_end():
    print('The factor 1 + eta for batches of 2^10 and q_p = 2^64')
    for name, blocks, eta in (('fast', 21, -11), ('short', 22, -9)):
        exponent = (2 ** 54 + 1) * 2 ** (2 * (10 + blocks)) / 2 ** LAMBDA
        assert expm1(exponent) < 2 ** eta
        print(f'  {name:5} fewer than 2^{blocks} blocks of a stream for each presignature: eta = 2^{eta}')


if __name__ == '__main__':
    for part in (min_entropy, calls_of_sel, all_seeds_as_keys, salts_as_keys, keys_of_gen, whole_bound,
                 budgets_in_lean, birthday_search, end_to_end):
        part()
