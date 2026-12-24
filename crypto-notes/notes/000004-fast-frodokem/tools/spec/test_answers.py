"""The Verus specification on known answers: python3 -m unittest discover -s tools/spec

AES is compared with FIPS 197 and SHAKE with hashlib. The tests of whole operations then run the first
case of each set in code/tests/vectors/frodo.txt, with SHAKE from hashlib and, if it is installed, AES
from the package cryptography. With SPEC_ALONE=1 they use the specification's own. SPEC_SETS is a
regular expression that picks sets by name.
"""
import collections, functools, gc, hashlib, os, random, re, sys, threading, unittest

from verus import SRC, Seq, Spec, Struct, eq

spec, draw = Spec(), random.Random(1)
gc.disable()
sys.setrecursionlimit(1 << 16)
threading.stack_size(1 << 29)
LEVELS = {"640": "Level::N640", "976": "Level::N976", "1344": "Level::N1344"}
CHECK = "b1 == b2 && big_c == big_c1"  # of the re-encryption, in decaps
unhex = lambda s: Seq(bytes.fromhex(s))
noise = lambda n: Seq(draw.randbytes(n))
words = lambda b: [b[i] + 256 * b[i + 1] for i in range(0, len(b), 2)]
unwords = lambda w: Seq(b"".join((x % 65536).to_bytes(2, "little") for x in w))
lanes = lambda b: Seq(int.from_bytes(b[i:i + 8], "little") for i in range(0, len(b), 8))
xor = lambda *parts: [functools.reduce(int.__xor__, column) for column in zip(*parts)]
shake128 = lambda m, n: Seq(hashlib.shake_128(bytes(m)).digest(n))
shake256 = lambda m, n: Seq(hashlib.shake_256(bytes(m)).digest(n))


def flipped(b, at, bit=1):
    return Seq(b[:at] + [b[at] ^ bit] + b[at + 1:])


def params(level, prg="Prg::Shake", ephemeral=False):
    return spec.params(Struct(level=LEVELS[level], prg=prg, ephemeral=ephemeral))


def use_libraries(spec):
    """SHAKE and AES from libraries, unless SPEC_ALONE is set. Equal inputs to SHAKE give one object."""
    alone = os.environ.get("SPEC_ALONE")
    for name, shake in (("shake128", shake128), ("shake256", shake256)):
        once = functools.lru_cache(16)(lambda m, n, shake=getattr(spec, name) if alone else shake: shake(Seq(m), n))
        spec.replace(name, lambda m, n, once=once: once(bytes(m), n))
    if alone:
        return
    try:
        from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
        keyed = functools.lru_cache(8)(lambda key: Cipher(algorithms.AES(bytes(key)), modes.ECB()).encryptor())
        spec.replace("aes", lambda key, block: Seq(keyed(key).update(bytes(block))))
    except ImportError:
        pass


class Deep(unittest.TestCase):
    def same(self, a, b):
        self.assertTrue(list(a) == list(b))

    def run(self, result=None):
        """Sums are recursions, which need a deep stack."""
        thread = threading.Thread(target=super().run, args=(result,))
        thread.start()
        thread.join()


class Answers(Deep):
    def exactly(self, holds, out, used=None):
        """holds is true of out, and false when one byte changes, among those that are used."""
        self.assertTrue(holds(out))
        for at in range(len(out)):
            self.assertEqual(holds(flipped(out, at, 0x80)), used is not None and at not in used, at)

    def test_1_aes(self):
        """Appendix C of the 2001 edition of FIPS 197, and 300 encryptions in a chain."""
        block = unhex("00112233445566778899aabbccddeeff")
        self.same(spec.aes(Seq(range(16)), block), unhex("69c4e0d86a7b0430d8cdb78070b4c55a"))
        self.same(aes256(Seq(range(32)), block), unhex("8ea2b7ca516745bfeafc49904b496089"))
        self.assertEqual(len(spec.schedule_128(block)), 176)
        self.assertEqual(sorted(map(spec.sbox, range(256))), list(range(256)))
        for _ in range(300):
            block = spec.aes(block, block)
        self.same(block, unhex("adf298c9b28bba1ac57d9edf4918ec01"))
        for f in (spec.sub_bytes, spec.shift_rows, spec.mix_columns):
            self.assertEqual(len(f(block)), 16)
        self.same(spec.rcon(10), [0x36, 0, 0, 0])
        self.same(spec.rot_word(unhex("09cf4f3c")), unhex("cf4f3c09"))
        self.same(spec.sub_word(unhex("cf4f3c09")), unhex("8a84eb01"))
        self.same(spec.xor_word(unhex("8b84eb01"), unhex("2b7e1516")), unhex("a0fafe17"))

    def test_2_shake(self):
        for rate, own, other in ((168, spec.shake128, shake128), (136, spec.shake256, shake256)):
            for size in (0, 1, 7, 8, rate - 2, rate - 1, rate, rate + 1, 2 * rate, 2 * rate + 9):
                m, whole = noise(size), size // rate * rate
                for out in (0, 1, rate - 1, rate, rate + 1, 2 * rate, 2 * rate + 1):
                    self.same(own(m, out), other(m, out))
                last = spec.finalized(m, rate, 0x1F)
                self.same(spec.stream(last, rate, 2 * rate + 1), other(m, 2 * rate + 1))
                self.same(spec.absorbed(spec.pad(m, rate, 0x1F), rate), last)
                self.same(spec.squeezed(last, rate, rate + 1), other(m, 2 * rate + 1)[rate:])
                self.assertTrue(spec.absorbed_is_blocks(m, rate))
                self.assertEqual(spec.whole(size, rate), whole)
                state = spec.absorbed(m, rate)
                for pos in range(-1, rate):
                    self.assertEqual(spec.absorbing_at(state, m, rate, pos), pos == size - whole)
                self.assertFalse(spec.absorbing_at(flipped(state, 24), m, rate, size - whole))
            block = noise(rate)
            before = lanes(block + [0] * (200 - rate))
            self.assertTrue(spec.absorbing_at(before, block, rate, rate))
            self.assertFalse(spec.absorbing_at(before, Seq(), rate, rate))
            self.assertFalse(spec.absorbing_at(before, block, rate, rate + 1))
        self.same(map(spec.rc, range(600)), (spec.rc_register(t) & 1 for t in range(600)))
        for valid in (spec.valid_rate, spec.sponge_rate):
            self.same(filter(valid, range(256)), [136, 168])
        self.same(filter(spec.valid_suffix, range(256)), [0x1F])
        b = noise(208)
        self.same(spec.lanes(b), lanes(b[:200]))
        self.same(spec.xor_prefix(lanes(b[:200]), Seq(b[8:19])), lanes(xor(b[:200], b[8:19] + [0] * 189)))
        self.same(spec.xor_block(lanes(b[:200]), Seq(b[8:31])), lanes(xor(b[:200], b[8:24] + [0] * 184)))
        self.same([spec.partial_le(b, i) for i in range(9)], [int.from_bytes(b[:i], "little") for i in range(9)])
        states = lanes(noise(600))
        after = Seq(x for u in range(3) for x in spec.keccak_p(Seq(states[25 * u:25 * u + 25])))
        self.exactly(lambda a: spec.permuted(states, a), after)
        self.assertFalse(spec.permuted(states, Seq(after + [0])))

    def test_3_tables(self):
        """Tables 4 and 6 of the draft."""
        for level, counts in (("640", [9288, 8720, 7216, 5264, 3384, 1918, 958, 422, 164, 56, 17, 4, 1]),
                              ("976", [11278, 10277, 7774, 4882, 2545, 1101, 396, 118, 29, 6, 1]),
                              ("1344", [18286, 14320, 6876, 2023, 364, 40, 2])):
            p = params(level)
            samples = [spec.sample(p, spec.string16(r)) for r in range(65536)]
            self.assertEqual(collections.Counter(samples), {s * i: c for i, c in enumerate(counts) for s in (1, -1)})
            self.assertEqual(samples[-2:], [p.d, -p.d])
            self.assertEqual((len(p.t_x), p.t_x[-1]), (len(counts), 32767))
            table = unwords((p.t_x + [32767] * 6)[:12])
            edges = [2 * t + k for t in p.t_x[:-1] for k in range(4)]
            self.same([spec.sample_word(table, r) for r in edges], [samples[r] for r in edges])
            self.exactly(lambda a: spec.samples(table, unwords(edges), a), unwords(samples[r] for r in edges))
            self.assertFalse(spec.samples(table, Seq(), unwords([0])))
            zero = [[0] * p.n for _ in range(8)]
            for i, j in ((0, 0), (7, 0), (0, p.n - 1), (7, p.n - 1)):
                for x in (-p.d - 1, -p.d, p.d, p.d + 1):
                    zero[i][j] = x
                    self.assertEqual(spec.in_support(p, Seq(map(Seq, zero))), abs(x) <= p.d)
                zero[i][j] = 0
            half = 2 ** (p.log_q - p.b - 1)
            self.same([spec.in_margin(p, x) for x in (-half - 1, -half, half - 1, half)], [0, 1, 1, 0])
            self.same([spec.dc(p, spec.ec(p, 1) + x) for x in (-half - 1, -half, half - 1, half)], [0, 1, 1, 2])
            self.same([spec.dc(p, 2 ** p.log_q - half + x) for x in (-1, 0)], [2 ** p.b - 1, 0])
        for name, sizes in {"640": (64, 19888, 9616, 9752, 16), "976": (88, 31296, 15632, 15792, 24),
                            "1344": (112, 43088, 21520, 21696, 32), "e640": (48, 19888, 9616, 9720, 16),
                            "e976": (64, 31296, 15632, 15744, 24), "e1344": (80, 43088, 21520, 21632, 32)}.items():
            file, level = "frodo/ephemeral:" if name[0] == "e" else "frodo/mod:", name.lstrip("e")
            for prg in ("Prg::Aes", "Prg::Shake"):
                alg = Struct(level=LEVELS[level], prg=prg)
                self.same([spec[f"{file}spec_{x}"](alg) for x in "seed_len dk_len ek_len ct_len ss_len n uses_aes".split()],
                          [*sizes, int(level), prg == "Prg::Aes"])
        self.same(filter(spec.valid_n, range(2000)), [640, 976, 1344])
        self.same(filter(spec.small, range(65536)), [*range(13), *range(65524, 65536)])
        for at in range(3):
            for x in (12, 13, -12, -13):
                self.assertEqual(spec.all_small(unwords([0] * at + [x] + [0] * (2 - at))), abs(x) == 12)
        self.same([spec.signed(spec.string16(x)) for x in (-32768, -1, 0, 32767)], [-32768, -1, 0, 32767])
        self.same([spec.round(a, 4) for a in range(-3, 7)], [-1, 0, 0, 0, 0, 1, 1, 1, 1, 2])

    def test_3_encodings(self):
        """Sections 6.1 to 6.4 and the matrix operations, against integers and strings."""
        b = noise(30)
        low, high = [x >> k & 1 for x in b for k in range(8)], [int(c) for x in b for c in f"{x:08b}"]
        for to_bits, to_bytes, bits in ((spec.bits, spec.bytes, low), (spec.pack_bits, spec.pack_bytes, high)):
            self.same(to_bits(b), bits)
            self.same(to_bytes(Seq(bits)), b)
        self.same(map(list, spec.strings16(Seq(low))), [low[i:i + 16] for i in range(0, 240, 16)])
        self.same(spec.string16(b[0] + 256 * b[1]), low[:16])
        for level, shake in (("640", shake128), ("976", shake256), ("1344", shake256)):
            p = params(level)
            self.same(spec.shake(p, b, 256), shake(b, 32))
            q, rows = 2 ** p.log_q, lambda m: list(map(list, m))
            matrix = lambda n1, n2: Seq(Seq(draw.randrange(q) for _ in range(n2)) for _ in range(n1))
            x, y, z = matrix(2, 4), matrix(2, 4), matrix(4, 3)
            packed = int("".join(f"{e:0{p.log_q}b}" for row in x for e in row), 2).to_bytes(p.log_q, "big")
            self.same(spec.pack(p, x, 2, 4), packed)
            self.same(rows(spec.unpack(p, Seq(packed), 2, 4)), rows(x))
            for m in (x, Seq(x[:1])):
                self.same(rows(spec.transpose(m)), map(list, zip(*m)))
            self.same(rows(spec.mat_add(p, x, y)), [[(s + t) % q for s, t in zip(*r)] for r in zip(x, y)])
            self.same(rows(spec.mat_sub(p, x, y)), [[(s - t) % q for s, t in zip(*r)] for r in zip(x, y)])
            self.same(rows(spec.mat_mul(p, x, z)), [[sum(map(int.__mul__, r, c)) % q for c in zip(*z)] for r in x])
            self.assertTrue(spec.over_zq(p, x.update(0, Seq([0, q - 1] * 2)), 2, 4) and not spec.over_zq(p, x, 1, 4))
            for i in (0, 1):
                for row in ([-1, 0, 0, 0], [q, 0, 0, 0], [0, 0, 0, -1], [0, 0, 0, q], [0] * 5):
                    self.assertFalse(spec.over_zq(p, x.update(i, Seq(row)), 2, 4))
            u = noise(8 * p.b)
            digits = [int.from_bytes(u, "little") >> p.b * i & 2 ** p.b - 1 for i in range(64)]
            encoded = spec.encode(p, spec.bits(u))
            self.same(rows(encoded), [[d << p.log_q - p.b for d in digits[i:i + 8]] for i in range(0, 64, 8)])
            self.same(spec.bytes(spec.decode(p, encoded)), u)
            st = [draw.randrange(-p.d, p.d + 1) for _ in range(8 * p.n)]
            by_row = [st[i:i + p.n] for i in range(0, 8 * p.n, p.n)]
            self.same(rows(spec.st_from_bytes(p, unwords(st))), by_row)
            self.same(spec.st_to_bytes(p, Seq(map(Seq, by_row))), unwords(st))

    def test_4_routines(self):
        """The statements about the routines, on a small matrix and plain loops."""
        n, stride, first, count = 16, 40, 4, 8
        s, rows, before = noise(16 * n), noise(n * stride), noise(16 * n)
        a = [words(rows[r * stride:r * stride + 2 * n]) for r in range(n)]
        st = [words(s[2 * n * k:2 * n * k + 2 * n]) for k in range(8)]
        stored = spec.stored(rows, stride)
        dot = lambda x, y: sum(p * q for p, q in zip(x, y))
        a_s = [dot(a[i], st[k]) for i in range(n) for k in range(8)]
        s_a = [[dot(st[k], [row[j] for row in a]) for j in range(n)] for k in range(8)]
        part = [[dot(st[k][first:first + count], [row[j] for row in a]) for j in range(n)] for k in range(8)]
        flat = lambda m: [x for row in m for x in row]
        tiles = lambda m: [x for t in range(0, n, 8) for row in m for x in row[t:t + 8]]
        plus = lambda m: unwords(x + y for x, y in zip(words(before), m))
        self.exactly(lambda o: spec.adds_as(n, stored, s, before, o), plus(a_s))
        self.exactly(lambda o: spec.adds_sa(n, stored, s, before, o), plus(flat(s_a)))
        self.exactly(lambda o: spec.is_as(n, stored, first, count, s, o), unwords(a_s[8 * first:8 * (first + count)]))
        self.exactly(lambda o: spec.is_sa_tile(n, stored, first, s, o), unwords(flat(r[first:first + 8] for r in s_a)))
        for tiled, order in ((False, flat), (True, tiles)):
            self.exactly(lambda o: spec.is_sa(tiled, n, stored, s, o), unwords(order(s_a)))
            self.exactly(lambda o: spec.adds_rows(tiled, n, stored, first, count, s, before, o), plus(order(part)))
        other = [words(before[2 * n * k:2 * n * k + 2 * n]) for k in range(8)]
        self.exactly(lambda o: spec.is_dot8(n, s, before, o), unwords(dot(x, y) for x in st for y in other))

        key = noise(16)
        rk = spec.schedule_128(key)
        block = lambda i, j: unwords([i, j, 0, 0, 0, 0, 0, 0])
        for i, j in ((0, 0), (258, 1339), (1343, 263)):
            self.assertEqual(spec.aes_matrix(rk)(i, j), words(spec.aes(key, block(i, j & ~7)))[j & 7])
            self.assertEqual(spec.shake_matrix(key, 1344)(i, j), words(shake128(unwords([i]) + key, 2688))[j])
        for level in LEVELS:
            for prg, row in (("Prg::Aes", lambda i: spec.aes(key, block(i, 0)) + spec.aes(key, block(i, 8))),
                             ("Prg::Shake", lambda i: shake128(unwords([i]) + key, 32))):
                p = Struct(**{**vars(params(level, prg)), "n": 16})
                self.same(map(list, spec.generate(p, key)), [[x % 2 ** p.log_q for x in words(row(i))] for i in range(16)])
        self.assertRaises(IndexError, spec.shake_matrix(key, 16), 0, 16)
        two = lambda i, j: spec.rounds(block(i, j), rk, 2)
        self.same(spec.two_rounds(rk, block(1, 2)), xor(two(1, 2), rk[32:48]))
        n = 8
        s = Seq(s[:16 * n])
        st = [words(s[2 * n * k:2 * n * k + 2 * n]) for k in range(8)]
        for by_column in (False, True):
            terms = [xor(two(0, i) if by_column else two(i, 0), two(0, 0)) for i in range(n)]
            mla = [terms[i] + unwords(row[i] for row in st) for i in range(n)] + [[0] * 256]
            low = [flat(terms[i:i + 4]) + [x % 256 for row in st for x in row[i:i + 4]] + [0] * 32 for i in range(0, n, 4)]
            low += [[0] * 240 + unwords(128 * sum(row) for row in st)]
            for layout, table, of_terms, of_operand in (
                    ("Layout::Mla", mla, lambda t: t % 32 < 16, lambda t: t % 32 >= 16 and t < 32 * n),
                    ("Layout::Dot", low, lambda t: t % 128 < 64, lambda t: 64 <= t % 128 < 96 and t < 32 * n or t >= 32 * n + 240)):
                table = Seq(flat(table))
                self.exactly(lambda o: spec.holds_terms(layout, o, rk, by_column, n), table, set(filter(of_terms, range(32 * n))))
                self.exactly(lambda o: spec.holds_operand(layout, o, s, n), table, set(filter(of_operand, range(32 * n + 256))))

    def test_5_counts_are_those_of_lean(self):
        lean = SRC.parents[1] / "lean"
        riding = re.search(r"def riding_blocks .*", (lean / "Spec/Frodo.lean").read_text())[0]
        self.same(map(spec.riding_blocks, (640, 976, 1344)), map(int, re.findall(r"(?:then|else) (\d+)", riding)))
        claims = (lean / "Challenge.lean").read_text()
        count = lambda statement, name: int(re.search(rf"{statement}_correct\s+frodo_{name}_mc\s+(\d+)", claims)[1])
        for form, name in (("Avx2", "avx2"), ("VnniYmm", "vl"), ("Vnni", "vnni")):
            self.assertEqual(spec.rows_per_call("RowsForm::" + form), count("rows_sa", "rows_sa_" + name))
        for form, name in (("Avx2", "4_avx2"), ("Vl", "4_vl"), ("Zmm", "8")):
            self.assertEqual(spec.shake_lanes("ShakeRows::" + form), count("shake_rows", "shake_rows" + name))
        self.same(map(spec.tile_rows, ("Layout::Mla", "Layout::Dot")), [8, 4])
        self.same(map(spec.squeeze_lanes, ("Squeeze::Two", "Squeeze::Three", "Squeeze::Four")), [2, 3, 4])

    def test_6_operations(self):
        use_libraries(spec)
        cases = collections.defaultdict(list)
        for text in (SRC.parent / "tests/vectors/frodo.txt").read_text().split("\n\n")[1:]:
            case = dict(line.split(" = ") for line in text.splitlines())
            cases[case["alg"], case["kind"]].append(case)
        for name in sorted({name for name, _ in cases}, key=lambda name: int(name.split("-")[1])):
            if re.search(os.environ.get("SPEC_SETS", ""), name):
                self.operations(name, cases[name, "kat"][0], cases[name, "changed"])

    def operations(self, name, case, changed):
        family, level, prg = name.split("-")
        alg = Struct(level=LEVELS[level], prg="Prg::" + prg.title())
        of = lambda f, *args: spec[("frodo/mod" if family[0] == "F" else "frodo/ephemeral") + ":spec_" + f](alg, *args)
        p, sec, random_bytes = spec.params(of("set")), of("ss_len"), drbg(unhex(case["seed"]))
        seed = random_bytes(of("seed_len"))
        pk, sk = of("keygen", seed)
        coins = Seq(random_bytes(sec + p.len_salt // 8) + [0xA5])
        ct, ss = of("encaps", pk, coins)
        for field, value in (("pk_shake", pk), ("sk_shake", sk), ("ct_shake", ct)):
            self.same(shake256(value, 16), unhex(case[field]))
        self.same(ss, unhex(case["ss"]))
        self.same(of("decaps", ct, sk), ss)
        for change in changed:
            bad = flipped(ct, int(change["at"]), int(change["xor"], 16))
            self.same(of("decaps", bad, sk), unhex(change["ss"]))
            self.same(of("rejection", sk, bad), unhex(change["ss"]))
        self.same(of("public_part", sk), pk)
        self.assertTrue(of("is_loadable", sk))
        for at in (sec, sec + len(pk) + 1, len(sk) - sec - 1, len(sk) - 1):
            self.assertFalse(of("is_loadable", flipped(sk, at, 0x10)))
        if family[0] == "F":
            form = of("seed_form", seed)
            self.same(form, seed + sk[-sec:])
            for holds in (functools.partial(spec.is_seed_form, p), functools.partial(of, "is_seed_form")):
                self.assertTrue(holds(form) and not holds(flipped(form, len(form) - 1)) and not holds(seed))
        for at in (sec + len(pk), len(sk) - sec - 2):
            for x in (-p.d - 1, -p.d, p.d, p.d + 1):
                self.assertEqual(of("is_loadable", Seq(sk[:at] + unwords([x]) + sk[at + 2:])), abs(x) == p.d)
        self.assertFalse(of("is_loadable", Seq(sk[:-1])) or of("is_loadable", Seq(sk + [0])))
        largest = self.error(p, seed, coins, pk, sk, ct, functools.partial(of, "noise_in_margin"))
        print(f"{name}: noise up to {largest}, margin {2 ** (p.log_q - p.b - 1)}", file=sys.stderr)
        self.lemmas(of("set"), seed, coins, sk, ct, [flipped(ct, int(c["at"]), int(c["xor"], 16)) for c in changed])

    def lemmas(self, set, seed, coins, sk, ct, changed):
        """The lemmas on correctness and rejection: both hypotheses hold, and each branch is taken. A
        decapsulation without its check, or half of it, breaks the second, and one that always rejects
        breaks the first. The search for an encapsulation
        tries u alone, the one message that these ciphertexts can have under noise in the margin."""
        p, (u, salt) = spec.params(set), spec.split_coins(set, coins)
        in_margin, correct = spec.lemma("lemma_correct_for_seed")
        self.assertTrue(in_margin(set, seed, u, salt))
        applies, holds = spec.lemma("lemma_accepts_only_encapsulations")
        self.assertTrue(all(applies(set, sk, c) and holds(set, sk, c) for c in changed) and not holds(set, sk, ct))
        spec.candidates.append(u)
        self.assertTrue(applies(set, sk, ct) and holds(set, sk, ct))
        in_c1, in_c2 = (flipped(ct, spec.packed_len(p) + at - 1) for at in (0, spec.c2_len(p)))
        st, decaps = spec.st_from_bytes(p, spec.sk_parts(p, sk)[2]), spec.decaps
        for c in (in_c1, in_c2):
            c1, rest = spec.cut(c, spec.packed_len(p))
            self.same(spec.decrypt(p, st, spec.unpack(p, c1, 8, p.n), spec.unpack(p, rest.take(spec.c2_len(p)), 8, 8)), u)
        for check, kept in ((CHECK, [1, 1, 1, 1]), ("true", [1, 1, 0, 0]), ("false", [0, 1, 1, 1]),
                            ("big_c == big_c1", [1, 1, 0, 1]), ("b1 == b2", [1, 1, 1, 0])):
            spec.replace("decaps", spec.altered("decaps", CHECK, check))
            found = [correct(set, seed, u, salt)] + [holds(set, sk, c) for c in (ct, in_c1, in_c2)]
            spec.replace("decaps", decaps)
            self.same(found, kept)
        spec.candidates.clear()

    def error(self, p, seed, coins, pk, sk, ct, in_margin):
        """C - B' S is the encoded message plus the error, which noise_in_margin bounds at each entry."""
        sec, packed = p.len_sec // 8, spec.packed_len(p)
        u, salt = Seq(coins[:sec]), Seq(coins[sec:-1])
        key_seed = Seq(seed[sec:sec + p.len_se // 8])
        derived = spec.derive(p, Seq(sk[-sec:]), u, salt)
        seed_se = Seq(derived[:-sec])
        self.same([len(seed_se), len(spec.noise(p, seed_se))], [p.len_se // 8, 32 * p.n + 128])
        b1, c = spec.unpack(p, Seq(ct[:packed]), 8, p.n), spec.unpack(p, Seq(ct[packed:packed + 8 * p.log_q]), 8, 8)
        st, encoded = spec.st_from_bytes(p, spec.sk_parts(p, sk)[2]), spec.encode(p, spec.bits(u))
        self.assertTrue(eq(spec.encrypt(p, pk, u, seed_se), (b1, c)))
        self.same(spec.decrypt(p, st, b1, c), u)
        self.assertTrue(eq(spec.public_matrix(p, key_seed, Seq(seed[-16:])), spec.unpack(p, Seq(pk[16:]), p.n, 8)))
        errors = {(i, j): spec.error(p, key_seed, seed_se, i, j) for i in range(8) for j in range(8)}
        for (i, j), e in errors.items():
            self.assertEqual((c[i][j] - sum(x * y for x, y in zip(b1[i], st[j])) - encoded[i][j] - e) % spec.q(p), 0)
        self.assertTrue(in_margin(seed, coins))
        asked, own = [], spec.in_margin
        spec.replace("in_margin", lambda p, x: not asked.append(x))
        in_margin(Seq(seed), Seq(coins))
        spec.replace("in_margin", own)
        self.same(asked, errors.values())
        return max(map(abs, asked))


def aes256(key, block):
    """The specification's rounds under the key expansion for eight words."""
    w = [Seq(key[i:i + 4]) for i in range(0, 32, 4)]
    for i in range(8, 60):
        t = w[-1] if i % 4 else spec.sub_word(w[-1])
        w.append(spec.xor_word(w[-8], t if i % 8 else spec.xor_word(spec.rot_word(t), spec.rcon(i // 8))))
    return spec.cipher(block, 14, Seq(sum(map(list, w), [])))


def drbg(seed):
    """The AES-256 CTR_DRBG of NIST's generator of known answers."""
    state = Struct(key=Seq([0] * 32), v=0)

    def stream(n):
        out = []
        while len(out) < n:
            state.v = (state.v + 1) % 2 ** 128
            out += aes256(state.key, Seq(state.v.to_bytes(16, "big")))
        return Seq(out[:n])

    def update(data):
        t = xor(stream(48), data)
        state.key, state.v = Seq(t[:32]), int.from_bytes(t[32:], "big")

    def random_bytes(n):
        out = stream(n)
        update([0] * 48)
        return out

    update(seed)
    return random_bytes
