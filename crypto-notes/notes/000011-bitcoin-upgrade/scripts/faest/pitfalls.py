#!/usr/bin/env python3
"""Two changes to FAEST v3 that reveal the key, and the gap in its proof (Chapter 17, Appendix L).

1. If the witness begins with a value that a viewer knows, two signatures give the viewer the key.
2. The key distinguishes games G8 and G9 of Theorem 10.42.
3. Two deterministic signatures on one message, with different counters, give anyone the key.
4. The two repairs of Appendix L: 128 more bits before the witness, random or taken from the pad.

Each runs at full size on the implementation in this folder. The controls are FAEST as specified
and NAEST with k first. Figure and line numbers refer to version 3.0 of FAEST's specification.

Run: python3 pitfalls.py > pitfalls.out
"""

import contextlib
import ctypes
import platform
import random
import re
import shutil
import subprocess
import tempfile
from ctypes import create_string_buffer as buffer
from pathlib import Path

import crt
from params import STANDARD, WITNESS_BYTES, size

WALLETS, MASKS = 10, 10
# Two byte offsets into each witness, with k first: where the values inside k's AES call begin,
# and where X begins. A viewer knows everything but k and the bytes between these offsets.
LAYOUT = {
    "naest2-aes": (16, 120),
    "naest2-em": (16, 80),
    "naest3-aes": (72, 176),
    "naest3-em": (72, 136),
    "variant-aes": (72, 176),
    "variant-em": (32, 136),
}
fresh = random.Random(1).randbytes


def number(b):
    return int.from_bytes(b, "little")


def block(x):
    return (x % 2**128).to_bytes(16, "little")


def join(xs, width):
    return sum(x << width * i for i, x in enumerate(xs))


def mul(a, b, out=buffer(16)):
    """Multiply in GF(2^128)."""
    lib.multiply(out, block(a), block(b))
    return number(out)


def solve(vectors, targets):
    """Write each target as a sum of the bit vectors, or return None if one is outside their span."""
    with contextlib.suppress(AssertionError):
        return crt.solve(vectors, targets)


def setup(relation, parameters, first=0, prefix=0):
    """Select a scheme, with the 16 witness bytes at offset "first" moved to the front."""
    global LENGTH, GATES, F, KERNEL
    rows = buffer(16 * 400)
    ctypes.c_int.in_dll(lib, "prefix").value = prefix
    LENGTH = WITNESS_BYTES[relation] + 16 * bool(prefix)
    GATES = lib.setup(relation.encode(), *parameters, first, rows)
    # Row e of the matrix F is the linear function that gate e applies to each mask. We store its columns.
    F = [join([number(rows[16 * e : 16 * e + 16]) >> i & 1 for e in range(GATES)], 1) for i in range(128)]
    KERNEL = [x ^ 1 << i for i, x in enumerate(solve(F, F)) if x != 1 << i]


class Wallet:
    def __init__(self):
        secret, X = buffer(48), buffer(16)
        lib.make_wallet(number(fresh(3)), secret, X)
        self.k, self.salt, self.X = secret[:16], secret[32:], X.raw
        self.new_address()

    def new_address(self):
        self.J, self.key = block(number(fresh(16)) & ~3), buffer(fresh(96))

    def sign(self, msg=None, rho=None, skip=0):
        """Sign with randomness rho, passing over the first "skip" valid counters."""
        sig, msg = buffer(32768), msg or fresh(32)
        lib.make_signature(sig, self.k + self.J + self.salt, self.key, msg, rho or fresh(16), skip)
        return sig.raw, self.key.raw, msg


# ---- The attacker. A "spend" is a signature with its public key and message. ----


def observe(spend):
    """What any verifier sees: the first challenge, the hash of the pad u, d = w + u, and Q."""
    chall1, u_hash, d, Q = buffer(136), buffer(64), buffer(LENGTH), buffer(128 * LENGTH)
    assert lib.observe(*spend, chall1, u_hash, d, Q), "the signature must be valid"
    return chall1.raw, number(u_hash), number(d), Q.raw


def masks(spend, guess, other_d=None):
    """The masks, up to the kernel of F, if the witness begins with "guess". Otherwise None.

    Then d + guess is the offset between each gate's labels (Figure 6.2, line 22; Figure 8.2,
    line 16). Hashing both labels turns c_mult into F times each mask (Figure 6.2, line 26).
    """
    d, gates = observe(spend)[2], (ctypes.c_uint32 * 400)()
    lib.open_gates(spend[0], block((other_d or d) ^ number(guess)), gates)
    return solve(F, [join([g >> m & 1 for g in gates[:GATES]], 1) for m in range(MASKS)])


def vole_hash(chall1):
    """The four coefficients of each input to VOLEHash (Figure 4.4): the bits of u, then the masks."""
    seed = [number(chall1[i : i + 16]) for i in range(0, 136, 16)]
    columns, y = [], [1] * 5
    for _ in range(8 * LENGTH + MASKS - 4):
        columns.append([mul(seed[j], y[0]) ^ y[j + 1] for j in range(4)])
        y = list(map(mul, y, seed[4:]))
    return columns[::-1] + [[int(i == j) for j in range(4)] for i in range(4)]


def key_from_order(relation, first, X, payments):
    """Solve for k from X and a list of (spend, J). With the masks known, each signature's
    hash of u (Figure 8.2, line 12) gives 512 linear equations in the witness, u + d."""
    inner, x_at = LAYOUT[relation]
    # The positions of the unknown bits, k's first. Their values are the same at every address.
    hidden = [*range(8 * first, 8 * first + 128), *range(8 * inner, 8 * x_at)]
    unknowns, target = [0] * len(hidden), 0
    for n, (spend, J) in enumerate(payments):
        found = masks(spend, X) or masks(spend, J)
        if not found:
            return None
        w = buffer(LENGTH)
        lib.viewer_witness(w, X, J, spend[1], x_at)
        w[:16], w[first : first + 16] = w[first : first + 16], w[:16]
        chall1, u_hash, d, _ = observe(spend)
        columns = vole_hash(chall1)
        of_bit = [join(c, 128) << 512 * n for c in columns[:-MASKS]]
        of_mask = lambda m, x: join([mul(c, x) for c in columns[m - MASKS]], 128) << 512 * n
        # Move all that is known to the right-hand side. Each mask leaves one more unknown bit.
        target ^= (
            u_hash << 512 * n
            ^ crt.select(of_bit, d ^ number(w))
            ^ crt.total(map(of_mask, range(MASKS), found))
        )
        for i, position in enumerate(hidden):
            unknowns[i] ^= of_bit[position]
        unknowns += [of_mask(m, x) for m in range(MASKS) for x in KERNEL]
    return block(crt.solve(unknowns, [target])[0])


def key_from_counters(one, two):
    """Q[i] = V[i] + u[i] * Delta (Proposition 6.1), so it changes with Delta exactly if u[i] = 1."""
    (*_, d, Q1), (*_, Q2) = observe(one), observe(two)
    return block(d ^ join([Q1[16 * i : 16 * i + 16] != Q2[16 * i : 16 * i + 16] for i in range(128)], 1))


# ---- Experiments ----


def row(label, cells):
    print(f"  {label:30}" + "".join(f"{c:>16}" for c in cells))


def count(label, trial):
    row(label, map(sum, zip(*(map(bool, trial(Wallet())) for _ in range(WALLETS)))))


def witness_order():
    def trial(w):
        payments = []
        for _ in range(2):
            w.new_address()
            payments.append((w.sign(), w.J))
        return [
            key_from_order(relation, first, w.X, payments) == w.k,
            *(masks(payments[0][0], guess) for guess in (w.X, w.k, Wallet().X)),
        ]

    print(
        "\n1. Witness order, with randomized signing. A viewer knows X and any J, and sees one signature at each\n"
        "   of two addresses. The last three columns test one signature's gates against one 128-bit value."
    )
    row("", ["k recovered", "matches X", "matches k", "another's X"])
    for relation, (_, x_at) in LAYOUT.items():
        orders = {"k": 0, "X": x_at} | ({} if "naest2" in relation else {"J": 16})
        for name, (cipher, *parameters) in STANDARD.items():
            for value, first in orders.items() if relation.endswith(cipher) else ():
                setup(relation, parameters, first)
                count(f"{relation}, {name[-4:]}, {value} first", trial)


def games():
    def trial(w):
        spend = w.sign()
        return masks(spend, w.k), masks(spend, w.k, number(fresh(16))), masks(spend, Wallet().k)

    print(
        "\n2. The same test on FAEST itself, given k. Up to game G8, d = w + u. In G9, d is independent of u,\n"
        "   which we model by replacing d in a real signature."
    )
    row("", ["d = w + u", "independent d", "another's k"])
    for name, (relation, *parameters) in STANDARD.items():
        setup(relation, parameters)
        assert (GATES, 128 - len(KERNEL)) == (312, 127)
        count(name, trial)
    print("  In each set, F has 312 rows and rank 127.")


def counters():
    def trial(w):
        msg, zero = fresh(32), bytes(16)
        return [
            key_from_counters(w.sign(msg, rho), w.sign(msg, rho, skip)) == w.k
            for rho, skip in ((zero, 1), (None, 1), (zero, 0))
        ]

    print(
        "\n3. Keys recovered from two valid signatures on one message, with the first and the second valid counter.\n"
        "   In the last column, both are deterministic and take the first, as specified."
    )
    row("", ["deterministic", "randomized", "as specified"])
    for name, (relation, *parameters) in STANDARD.items():
        setup(relation, parameters)
        count(name, trial)


def repairs():
    def trial(w):
        spend = w.sign()
        start = bytes((ctypes.c_ubyte * 16).in_dll(lib, "last_prefix"))
        return [observe(spend)[2] % 2**128 == 0, *(masks(spend, guess) for guess in (w.X, w.k, start))]

    print(
        "\n4. X first, after 128 more bits. These are random, or equal to the start of the pad. In the second case d\n"
        "   begins with 16 zero bytes, which need not be sent. The last column gives the test those 128 bits."
    )
    row("", ["d starts with 0", "matches X", "matches k", "the 128 bits"])
    for relation, (_, x_at) in LAYOUT.items():
        for name, (cipher, *parameters) in STANDARD.items():
            for prefix, label in ((1, "random"), (2, "pad")) if relation.endswith(cipher) else ():
                setup(relation, parameters, x_at, prefix)
                extra = lib.signature_size() - size(relation, *parameters) - 16 * (prefix == 2)
                assert extra == 16 * (parameters[0] - (prefix == 2))
                count(f"{relation}, {name[-4:]}, {label}, +{extra}", trial)


source = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp, contextlib.chdir(tmp):
    shutil.copy(source / "pitfalls.c", tmp)
    # Two changes to the signer: it can pass over valid counters, and copy the start of the pad into the witness.
    before, middle, after = re.split(r"\) return ctr \+ l;|, mu, NULL, com\);", (source / "voleith.h").read_text())
    middle = " && !skip--) return ctr + l;" + middle + ", mu, NULL, com);"
    Path("voleith.h").write_text(before + middle + " if (prefix == 2) memcpy((u8 *)w->w, u, 16);" + after)
    Path("relations.h").write_text((source / "relations.h").read_text().replace("WITNESS 320", "WITNESS 336"))
    flags = "-maes -mpclmul -mavx2" if platform.machine() == "x86_64" else "-DPORTABLE"
    subprocess.run([*f"gcc -O2 {flags} -shared -fPIC pitfalls.c -o pitfalls.so -I".split(), source], check=True)
    lib = ctypes.CDLL("./pitfalls.so")
    crt.write(11, 7), crt.write(17, 8)
    print(f"Each entry counts successes among {WALLETS} wallets.")
    witness_order(), games(), counters(), repairs()
