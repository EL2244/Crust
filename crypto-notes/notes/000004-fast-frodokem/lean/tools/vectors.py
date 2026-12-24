#!/usr/bin/env python3
"""Run the definitions under the claims (tools/Vectors.lean) on published answers: vectors.py [--jobs N]

The first known-answer case of the six FrodoKEM sets is computed with SHAKE, the rows of A, the samples
and the products from Spec/, and has to match the published hashes and secret. Gen/Verus.lean must
produce the same samples and products, and the same values at parts of A and of SHAKE. At these values
both sides decide the statements about the routines, which must fail when a byte changes. The seeds,
round keys and tables come from ../tools/spec. Finally, definitions changed in a copy must change an
answer.
"""

import collections
import hashlib
import os
import random
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

from common import LEAN, NOTE, anchor

sys.path.insert(0, str(NOTE / "tools/spec"))
from test_answers import Seq, drbg, params, spec, xor

BOTH, COPY = ("spec", "verus"), LEAN / ".lake/vectors"
FILES = "lakefile.toml lake-manifest.json lean-toolchain tools/Vectors.lean Gen/Verus.lean \
Spec/Basic.lean Spec/Keccak.lean Spec/Frodo.lean Spec/Verus.lean".split()
PLANTED = [  # the calls that are made again, the file and the change
    ("cipher", "Spec/Frodo", "4 * j + k", "4 * j + (3 - k)"), ("cipher", "Spec/Frodo", "nth i b\n\n/-- The first 176", "nth (15 - i) b\n\n/-- The first 176"),
    ("permuted", "Spec/Keccak", "64 * l + z", "64 * l + (63 - z)"), ("sponge", "Spec/Frodo", "Lsb m)", "Lsb m.reverse)"),
    ("squeezed", "Spec/Frodo", "t / rate + 1", "t / rate"), ("holds_terms", "Spec/Frodo", "four w 4", "four w 8"),
    ("aes_entry", "Spec/Frodo", "j - j % 8", "j - j % 16"), ("sample_word", "Spec/Frodo", "r / 2 >", "r / 2 ≥"),
    ("adds_rows", "Spec/Frodo", "8 * k + j % 8", "k + 8 * (j % 8)"),
    ("is_as", "Spec/Frodo", "r < count → k < 8", "r < count → k < 7"),
    ("holds_operand", "Spec/Frodo", "(128 * sum", "(127 * sum"),
    ("holds_terms", "Spec/Frodo", "if by_column", "if !by_column"),
    ("sponge", "Spec/Verus", "s.set i.toNat a", "s.set (i.toNat + 1) a"), ("cipher", "Gen/Verus", "0x1b#8", "0x1d#8"),
    ("permuted", "Gen/Verus", "0x71#8", "0x61#8"), ("samples", "Gen/Verus", "r / 2 >", "r / 2 ≥"),
    ("shake_row", "Gen/Verus", "(i / 256)] seed_a", "(i / 512)] seed_a"),
    ("is_sa_tile", "Gen/Verus", "a i (first + t)", "a i (first + k)"), ("adds_rows", "Gen/Verus", "+ first + r))", "+ r))"),
    ("holds_terms", "Gen/Verus", "+ 16 * (i % 4)", "+ 32 * (i % 4)"),
]
jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else os.cpu_count()
pool, draw, pending, asked, wrong = ThreadPoolExecutor(jobs), random.Random(4), [], [], []
count = collections.Counter()
words = lambda b: [b[i] + 256 * b[i + 1] for i in range(0, len(b), 2)]
unwords = lambda w: b"".join((x % 65536).to_bytes(2, "little") for x in w)
plus = lambda a, b, sign=1: unwords(x + sign * y for x, y in zip(words(a), words(b)))
cut = lambda b, k: [b[i:i + k] for i in range(0, len(b), k)]
turned = lambda m, n: unwords(x for column in zip(*cut(words(m), n)) for x in column)
tiles = lambda m, n: b"".join(row[t:t + 16] for t in range(0, 2 * n, 16) for row in cut(m, 2 * n))
library = lambda rate, m, k: (hashlib.shake_128 if rate == 168 else hashlib.shake_256)(m).digest(k)


def run(side, lines, root=LEAN):
    done = subprocess.run([root / ".lake/build/bin/vectors", side], input="\n".join(lines) + "\n", text=True, capture_output=True)
    return None if done.returncode or done.stderr else list(map(bytes.fromhex, done.stdout.split("\n")[:-1]))


def ask(side, *calls):
    """One side's answers, from a single process. Each call is a name with its numbers and bytes."""
    lines = [" ".join("x" + bytes(a).hex() if isinstance(a, (bytes, list)) else str(a) for a in call) for call in calls]

    def answers():
        start = time.time()
        out = run(side, lines)
        assert out is not None, (side, lines[0][:40])
        asked.append(((time.time() - start) / len(lines), side, lines[-1], out[-1]))
        return out
    return pool.submit(answers)


def expect(answer, *call, sides=BOTH):
    pending.extend((side, call[0], ask(side, call), bytes(answer)) for side in sides)


def exactly(name, numbers, given, out, *changed):
    """The statement holds of out and fails when its first byte or one of the others changes."""
    expect(b"\1", name, *numbers, *given, out)
    for at in changed or (0, len(out) - 1):
        expect(b"\0", name, *numbers, *given, out[:at] + bytes([out[at] ^ 0x10]) + out[at + 1:])


def in_parts(name, n, x, y, size):
    """A map over the pieces of x, in which both sides must agree."""
    calls = [(name, *n, y, part) if name != "dot" else (name, *n, part, y) for part in cut(x, size)]
    ours, theirs = ([ask(side, call) for call in calls] for side in BOTH)
    pending.extend(("verus", name, t, o.result()[0]) for o, t in zip(ours, theirs))
    return b"".join(o.result()[0] for o in ours)


def primitives():
    for key, block, answer in (("2b7e151628aed2a6abf7158809cf4f3c", "3243f6a8885a308d313198a2e0370734", "3925841d02dc09fbdc118597196a0b32"),
                               (bytes(range(16)).hex(), "00112233445566778899aabbccddeeff", "69c4e0d86a7b0430d8cdb78070b4c55a")):
        expect(bytes.fromhex(answer), "cipher", bytes.fromhex(block), spec.schedule_128(Seq(bytes.fromhex(key))))
    block = Seq(bytes.fromhex(block))
    for _ in range(300):
        before, block = block, spec.aes(block, block)
        expect(block, "cipher", before, spec.schedule_128(before))
    assert bytes(block).hex() == "adf298c9b28bba1ac57d9edf4918ec01"
    for rate in (168, 136):
        for size in (0, 1, 7, 8, 9, rate - 2, rate - 1, rate, rate + 1, 2 * rate - 1, 2 * rate, 2 * rate + 9):
            m = draw.randbytes(size)
            for out in (0, 1, rate - 1, rate, rate + 1, 2 * rate, 2 * rate + 1):
                expect(library(rate, m, out), "sponge", rate, out, m)
        start = bytes(m[:20] + b"\x1f").ljust(rate - 1, b"\0") + b"\x80" + bytes(200 - rate)
        expect(library(rate, m[:20], rate + 2), "squeezed", rate, rate + 2, start)
    states = draw.randbytes(600)
    state = lambda s: Seq(int.from_bytes(lane, "little") for lane in cut(s, 8))
    after = b"".join(x.to_bytes(8, "little") for s in cut(states, 200) for x in spec.keccak_p(state(s)))
    exactly("permuted", [], [states], after)


def inputs(case):
    _, level, prg = case["alg"].split("-")
    p, random_bytes = params(level, "Prg::" + prg.title()), drbg(Seq(bytes.fromhex(case["seed"])))
    seed = bytes(random_bytes((p.len_sec + p.len_se + p.len_a) // 8))
    rk = spec.schedule_128(Seq(library(168 if p.shake_is_128 else 136, seed[-16:], 16)))
    terms = [[bytes(spec.index_term(rk, c, i)) for i in range(p.n)] for c in (False, True)] if prg == "AES" else None
    return case, p, seed, bytes(random_bytes((p.len_sec + p.len_salt) // 8)), bytes(rk), terms


def operations(case, p, seed, coins, rk, terms):
    n, sec, se, rate = p.n, p.len_sec // 8, p.len_se // 8, 168 if p.shake_is_128 else 136
    table = unwords((p.t_x + [32767] * 6)[:12])

    def shake(m, k):
        out = ask("spec", ("sponge", rate, k, m)).result()[0]
        assert out == library(rate, m, k)
        if len(m) < rate:
            expect(out[:3 * rate], "sponge", rate, min(k, 3 * rate), m, sides=["verus"])
        return out

    def sampled(m, k):
        noise = shake(m, k)
        return noise, in_parts("sample_word", [], noise, table, k)

    def pack(m):
        return int("".join(f"{x % 2 ** p.log_q:0{p.log_q}b}" for x in words(m)), 2).to_bytes(len(m) * p.log_q // 16, "big")

    product = lambda n, x, y: in_parts("dot", [n], x, y, 256 * n)
    seed_a = shake(seed[-16:], 16)
    row = lambda i: ("aes_row", i, n, rk) if terms else ("shake_row", i, n, seed_a)
    rows = [ask("spec", *map(row, range(i, i + 16))) for i in range(0, n, 16)]
    noise, small = sampled(b"\x5f" + seed[sec:sec + se], 32 * n)
    rows = [r for part in rows for r in part.result()]
    a, st, e = b"".join(rows), small[:16 * n], small[16 * n:]
    a_s = product(n, a, st)
    pk = seed_a + pack(plus(a_s, e))
    pkh = shake(pk, sec)
    u, salt = coins[:sec], coins[sec:]
    derived = shake(pkh + u + salt, se + sec)
    _, primed = sampled(b"\x96" + derived[:se], 32 * n + 128)
    s1, e1, e2 = primed[:16 * n], primed[16 * n:32 * n], primed[32 * n:]
    s_a = turned(product(n, turned(a, n), s1), 8)
    encoded = unwords((int.from_bytes(u, "little") >> p.b * i & 2 ** p.b - 1) << p.log_q - p.b for i in range(64))
    c = pack(plus(s_a, e1)) + pack(plus(plus(product(n, s1, turned(plus(a_s, e), 8)), e2), encoded)) + salt
    found = {"pk_shake": pk, "sk_shake": seed[:sec] + pk + st + pkh, "ct_shake": c}
    found = {k: library(136, v, 16).hex() for k, v in found.items()} | {"ss": shake(c + derived[se:], sec).hex()}
    differ = lambda case: [(case["alg"], k) for k, v in found.items() if v != case[k]]
    wrong.extend(differ(case))
    count["planted"] += sum(bool(differ(case | {k: f"{int(v[0], 16) ^ 1:x}{v[1:]}"})) for k, v in found.items())
    count["blocks" if terms else "rows"] += n * n // 8 if terms else n

    if n == 640:
        exactly("is_sa", [int(bool(terms)), n], [a, s1], tiles(s_a, n) if terms else s_a, 0)
    if terms:
        for i, j in [(0, 0), (n - 1, n - 1)] + [(draw.randrange(n), draw.randrange(n)) for _ in range(30)]:
            expect(rows[i][2 * j:2 * j + 2], "aes_entry", i, j, rk)
            state = Seq(xor(spec.rounds(Seq([0] * 16), Seq(rk), 2), terms[0][i], terms[1][j & ~7]))
            for r in range(3, 11):
                state = spec.shift_rows(spec.sub_bytes(state))
                state = spec.add_round_key(state if r == 10 else spec.mix_columns(state), spec.round_key(Seq(rk), r))
            assert bytes(state) == rows[i][2 * (j & ~7):][:16]
        columns, sums = cut(turned(s1, n), 16), unwords(128 * sum(r) for r in cut(words(s1), n))
        for layout in (0, 1):
            by_column = (layout + n // 16) % 2
            t = terms[by_column]
            low = lambda i: b"".join(t[i:i + 4]) + bytes(c[2 * k] for k in range(8) for c in columns[i:i + 4]) + bytes(32)
            laid = (b"".join(map(low, range(0, n, 4))) + bytes(240) + sums if layout
                    else b"".join(x + y for x, y in zip(t, columns)) + bytes(256))
            exactly("holds_terms", [layout, by_column, n], [rk], laid, 0)
            exactly("holds_operand", [layout, n], [s1], laid, *((64, 32 * n - 33, 32 * n + 255) if layout else (16, 32 * n - 1)))
    else:
        for i in (0, 257, n - 1):
            expect(rows[i], *row(i), sides=["verus"])
    exactly("samples", [], [table, noise], small)
    exactly("all_small", [], [], st)
    stride = 2 * n + 72
    stored = lambda first, k: b"".join(r + draw.randbytes(72) for r in rows[first:first + k])
    for first, k in ((0, 4), (n - 8, 8)):
        exactly("is_as", [n, stride, first, k], [stored(first, k), st], a_s[16 * first:16 * (first + k)])
    exactly("is_sa_tile", [n, n - 8], [b"".join(r[-16:] for r in rows), s1], tiles(s_a, n)[-128:])
    last = b"".join(r[-16:] for r in cut(s1, 2 * n))
    before = plus(s_a, turned(product(8, turned(b"".join(rows[-8:]), n), last), 8), -1)
    for tiled, order in enumerate((lambda m, n: m, tiles)):
        exactly("adds_rows", [tiled, n, stride, n - 8, 8], [stored(n - 8, 8), s1, order(before, n)], order(s_a, n))


def planted(number):
    """Whether the changed definition builds and gives another answer to a call that was made."""
    name, file, old, new = PLANTED[number]
    root = COPY.with_name(f"vectors-{number}")
    shutil.rmtree(root, ignore_errors=True)
    shutil.copytree(COPY, root)
    text = (root / f"{file}.lean").read_text()
    assert text.count(old) == 1, (file, old)
    (root / f"{file}.lean").write_text(text.replace(old, new))
    subprocess.run(["lake", "build", "vectors"], cwd=root, check=True, stdout=subprocess.DEVNULL)
    side = "verus" if "Verus" in file else "spec"
    seen = any(run(side, [line], root) != [out] for _, s, line, out in sorted(asked) if (s, line.split()[0]) == (side, name))
    shutil.rmtree(root)
    return seen


def main():
    subprocess.run(["lake", "build", "vectors"], cwd=LEAN, check=True, stdout=subprocess.DEVNULL)
    blocks = (NOTE / "code/tests/vectors/frodo.txt").read_text().split("\n\n")[1:]
    cases = [dict(line.split(" = ") for line in block.splitlines()) for block in blocks]
    cases = [inputs(c) for c in cases if c["kind"] == "kat" and c["alg"][0] == "F" and c["source"].endswith(" 0")]
    assert len(cases) == 6
    with ThreadPoolExecutor(len(cases)) as sets:
        started = [sets.submit(operations, *case) for case in reversed(cases)]
        primitives()
        [s.result() for s in started]
    wrong.extend((side, name) for side, name, got, answer in pending if got.result() != [answer])
    if wrong:
        sys.exit(f"differ: {wrong}")

    shutil.rmtree(COPY, ignore_errors=True)
    for file in FILES:
        (COPY / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(LEAN / file, COPY / file)
    anchor(COPY)
    subprocess.run(["lake", "build", "vectors"], cwd=COPY, check=True, stdout=subprocess.DEVNULL)
    first = {(side, line.split()[0]): (side, line, out) for _, side, line, out in sorted(asked, reverse=True)}
    assert all(pool.map(lambda call: run(call[0], [call[1]], COPY) == [call[2]], first.values())), "the copy differs"
    seen = list(pool.map(planted, range(len(PLANTED))))
    shutil.rmtree(COPY)
    if not all(seen) or count["planted"] != 4 * len(cases):
        sys.exit(f"not reported: {[p for p, s in zip(PLANTED, seen) if not s]}")
    names = collections.Counter("equal" if len(a) != 1 or n == "sponge" else "hold" if a[0] else "fail" for _, n, _, a in pending)
    print(f"vectors.py: {len(cases)} cases give the published keys, ciphertexts and secrets ({count['blocks']} AES blocks, "
          f"{count['rows']} SHAKE rows); {names['equal']} more values equal; {names['hold']} statements hold and "
          f"{names['fail']} fail when changed; {count['planted']} changed vectors and {len(seen)} changed definitions reported")


main()
