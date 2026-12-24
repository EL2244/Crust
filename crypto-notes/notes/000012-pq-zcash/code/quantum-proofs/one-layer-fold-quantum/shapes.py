#!/usr/bin/env python3
"""The proof shapes of Sections 8 and 9, and what it takes to verify, hold and make each one."""
import re
from math import log2
from pathlib import Path

CODE = Path(__file__).resolve().parents[2]


def up(a, b):
    return -(-a // b)


class Format:
    """The widths of a proof system. A word has 64 bits."""

    def __init__(s, name, digest, e, w, first, step, block, salt, zone, lanes, dot, public=8, packed=False):
        s.name = name
        s.digest = digest  # bytes of a digest
        s.e = e            # words of a field element, so that q = 2^(64 e)
        s.w = w            # a block of the trace has 2^w words
        s.first, s.step = first, step  # words absorbed by the first call of a leaf, and by any other chain call
        s.block = block    # words of a block that one hash call and its selector and adder use
        s.salt, s.zone = salt, zone    # words of a leaf's salt; log2 of the positions of the zone
        s.lanes, s.dot = lanes, dot    # ordinary lanes, and 1 if there is a dot-product lane
        s.public = public  # public words
        s.packed = packed  # whether roots may straddle two calls of their chain
        s.slot = up(digest, 8)         # words that hold a digest
        s.squeeze = digest // 8        # whole words of output per call


class Shape:
    """Code levels are (k, d, t, g). With nfin = 0 the last vector has its full length."""

    def __init__(s, fmt, name, nb, rows, nfin, levels):
        s.f, s.name, s.nb, s.rows, s.levels = fmt, name, nb, rows, levels
        s.hiding, s.binary = name.startswith("wallet"), name.endswith("final")
        s.m = [nb + fmt.w - sum(v[0] for v in levels[:l + 1]) for l in range(len(levels))]
        s.nfin = nfin or 2**s.m[-1]

    def with_levels(s, levels, fmt=None):
        return Shape(fmt or s.f, s.name, s.nb, s.rows, s.nfin, levels)

    def leaf_words(s, l):
        f = s.f
        return f.e << s.levels[l][0] if l else s.rows + s.hiding * (f.e + f.salt)

    def leaf_calls(s, l):
        return 1 + up(max(0, s.leaf_words(l) - s.f.first), s.f.step)

    def root_calls(s, t):
        return up((t - 1) * s.f.slot, s.f.step) if s.f.packed else up(t - 1, 2)

    def stages(s, d):
        """Steps of a path that resolve three index bits in two calls, and one bit in one call."""
        return (0, d) if s.binary else divmod(d, 3)

    def messages(s):
        """Words sent before each challenge, apart from the last vector."""
        f, z, e = s.f, s.hiding, s.f.e
        out = [f.slot + z * (s.leaf_words(0) - 1), 63 * e] + [2 * e] * (s.nb + f.w)      # steps 0 to 2
        out += [2 * e] * z + [2 * e * (1 + f.lanes + f.dot)] + [2 * e] * (f.w + 6)      # steps 3 to 5
        out += [e] * z + [64 * e] + [2 * e] * (s.levels[0][0] + z)                       # steps 6 to 9
        for k, _, _, _ in s.levels[1:]:                                                  # step 10
            out += [f.slot, e + 1] + [2 * e] * k
        return out + [2 * e] * s.m[-1]                                                   # step 11

    def transcript_calls(s):
        """Calls of the chain, which are positions, and further squeezes, which are not."""
        f = s.f
        chain = up(f.public, f.step) + sum(up(w, f.step) for w in s.messages()) + up(f.e * s.nfin + 1, f.step)
        return chain, 1 + sum(up(up(g + t * d, 64) + f.e, f.squeeze) - 1 for _, d, t, g in s.levels)

    def calls(s):
        """Hash calls of the verifier."""
        total = sum(s.transcript_calls())
        for l, (_, d, t, _) in enumerate(s.levels):
            three, one = s.stages(d)
            total += t * (s.leaf_calls(l) + 2 * three + one) + s.root_calls(t)
        return total

    def size(s):
        """Mean bytes. One index in four skips a sibling in each three-bit step."""
        f = s.f
        total = 8 * (sum(s.messages()) + f.e * s.nfin + 1) - len(s.levels) * (8 * f.slot - f.digest)
        for l, (_, d, t, _) in enumerate(s.levels):
            three, one = s.stages(d)
            total += t * (8 * s.leaf_words(l) + f.digest * (3.75 * three + one))
        return total

    def positions(s):
        """N, the classes h_t of trees and roots, and all the classes h."""
        chain, N, ht = s.transcript_calls()[0], 0, 0
        for l, (_, d, t, _) in enumerate(s.levels):
            three, one = s.stages(d)
            nodes = sum(4 * 2**(d - 3 * i - 3) for i in range(three)) + 2**one - 1
            N += t * (2**d * s.leaf_calls(l) + nodes) + s.root_calls(t)
            ht = max(ht, s.leaf_calls(l) + 2 * three + one + s.root_calls(t))
        return N + chain, ht, ht + chain

    def prover_calls(s):
        """Mean calls of the prover: every position once, the squeezes, and the search for each nonce."""
        return s.positions()[0] + s.transcript_calls()[1] + sum(2**g - 1 for _, _, _, g in s.levels)

    def room(s):
        """Hash calls that the circuit can hold, besides the block of public words."""
        lo = s.f.w - s.levels[0][0]
        return (s.nfin << s.m[0] - s.m[-1] >> lo) - (2**(s.f.zone - lo) if s.hiding else 0) - 1

    def arithmetic(s):
        """Constraints a*b = c and spare words of the verifier, as the crate hashes has them."""
        f, z, ln, k0, w, nb = s.f, s.hiding, s.f.lanes, s.levels[0][0], s.f.w, s.nb
        pb, lb, ng = f.public.bit_length() - 1, w + 6, nb + w - 6
        table = lambda n, size: sum(up(size, 2**(b + 1)) for b in range(n - 1))  # products in a table of eq
        mul = ng + ln - 1 + 6 + 62 + 1 + 3 * (6 + ng) + 3 * z           # steps 0 to 3
        mul += 2 + 3 * ln + (3 * ln + 2) + 2 * z * (ln + 1) + f.public  # step 4
        mul += (2 + z) * (lb + k0) + 2 * z + 64 + 127                    # steps 5 to 8
        mul += table(k0, s.rows) + 2 * z + z * f.salt * (s.rows + f.e)   # step 9, and the coset matrix
        bits, rounds = 0, 0
        for l, (k, d, t, g) in enumerate(s.levels):
            last = l + 1 == len(s.levels)
            bits += 64 * up(g + t * d, 64) - g + 2 * t * s.stages(d)[0]
            mul += t * (z * f.salt + s.rows + z if l == 0 else 2**k - 1)  # folding the opened symbols
            after = s.m[l] if last else s.levels[l + 1][0]
            points = t + (not last)
            mul += (not last) * (s.m[l] - 1) + points + 2 * after        # the point zeta, batching, rounds
            mul += points * (s.m[l] - 1) + points + after                # the weights of these points
            rounds += after
        nv = w + nb
        mul += pb - 1 + nv - pb - 1 + 2 + lb - 1 + 1                     # public words
        mul += 63 * (nv + 1 + 2 * z) + 31 + 64 * (nv + 2 * z)            # ring switch
        if z:
            hi = nv - f.zone - k0
            mul += 2 * (hi - 1) + 3 + table(f.zone, 2**f.zone) + 3
            pads = 2 * (6 + ng) + 2 + 2 * (ln + 1) + 2 * (lb + k0) + 1
            mul += pads + lb + k0 + 63 + 2
        mul += rounds + s.nfin - 1                                       # quotients, and the last vector
        return mul + bits + 1, f.e * (mul + 2) + bits

    def spare_words(s):
        """Words of the circuit that no hash call uses, three of them in each idle adder."""
        return (s.room() + 1) * ((s.rows << s.f.w - s.levels[0][0]) - s.f.block + 3)


def merge_cost(children, nu):
    """Calls, constraints and spare words of a merge circuit: its children, their accumulators, the fold."""
    f, k = children[0].f, len(children)
    statement = up(2 + 2 * f.slot + f.e * (nu + 1), f.step)  # one agg chain
    calls = statement + k + up(f.e * k, f.step) + nu + k - 1
    mul, words = 3 * nu, 3 * nu * f.e
    for c in children:
        claims = 2 if c.hiding else 3
        extra = claims * (nu + 2) + 64 + 63 + 31  # weights, the Lagrange table, the selectors
        calls += c.calls() + (not c.hiding) * statement
        mul += c.arithmetic()[0] + extra
        words += c.arithmetic()[1] + f.e * extra
    return calls, mul, words


def fits(parent, children, nu):
    """The largest fraction used of the parent's calls, constraints and spare words."""
    calls, mul, words = merge_cost(children, nu)
    rows = parent.f.lanes * (parent.room() + 1) << parent.f.w - 6
    return calls / parent.room(), mul / rows, words / parent.spare_words()


# Keyed BLAKE3: three slots of four words.
F1 = Format("P1", 32, 3, 8, 12, 8, 193, 8, 8, 1, 1)


def wide(name, digest, e, **more):
    """BLAKE2b with 20 words of input. A digest of 49 bytes has its last byte in a word of its own.
    The salt is at least 256 bits longer than the digest."""
    long = digest > 48
    return Format(name, digest, e, 10, 20, 14 - long, 616 + 2 * long, up(digest + 32, 8), 9, 1, 0, **more)


def parse(fmt, name, text, nfin=True):
    """A prover's string for a shape: nb, rows, lanes, hiding, salt, binary, [nfin,] levels."""
    a = [int(x) for x in text.split("@")[0].split(",")]
    rest = a[6 + nfin:]
    s = Shape(fmt, name, a[0], a[1], a[6] if nfin else 0, [tuple(rest[i:i + 4]) for i in range(0, len(rest), 4)])
    s.hiding, s.binary = a[3] == 1, a[5] > 0
    return s


def registry():
    """All the shapes of the registry design's prototype, read from its source."""
    text = (CODE / "shared/blake3-proof/stamp/src/lib.rs").read_text()
    shapes = [parse(F1, f"wallet, {int(n):,}", t) for n, t in re.findall(r'LEAF_(\d+): &str = "([\d,@]+)"', text)]
    merges = re.findall(r'"([\d,@]+)"', text[text.index("_ => Config"):])[:5]
    return shapes + [parse(F1, n, t) for n, t in zip(("pair", "large merge", "final", "deep wrap", "deep final"), merges)]


REGISTRY = registry()
P1 = [s for s in REGISTRY if s.name[-5:] in ("1,983", "2,303", "2,943", "4,031") or not s.hiding]
P2 = [Shape(wide("P2", 49, 5), *a) for a in [
    ("wallet, nb 12", 12, 156, 0, [(8, 12, 104, 20), (4, 12, 62, 18)]),
    ("wallet, nb 13", 13, 156, 0, [(8, 13, 104, 20), (5, 12, 62, 18)]),
    ("pair", 13, 82, 0, [(7, 14, 104, 20), (3, 15, 63, 13), (4, 13, 51, 18)]),
    ("merge of 8", 16, 82, 0, [(7, 15, 151, 20), (4, 13, 105, 17), (5, 12, 62, 18)]),
    ("merge of 16", 16, 82, 0, [(7, 15, 151, 20), (4, 13, 105, 17), (5, 12, 62, 18)]),
    ("final", 12, 80, 0, [(7, 17, 62, 18), (4, 15, 51, 18), (3, 16, 38, 13)]),
    ("deep final", 12, 80, 0, [(7, 19, 50, 24), (4, 20, 35, 18), (3, 18, 33, 17)])]]
PD = [Shape(wide("PD", 42, 4), *a) for a in [
    ("wallet, nb 12", 12, 78, 0, [(7, 13, 81, 17), (5, 13, 42, 17)]),
    ("wallet, nb 13", 13, 78, 0, [(7, 14, 80, 20), (3, 15, 46, 20), (4, 13, 38, 18)]),
    ("pair", 13, 81, 0, [(7, 15, 69, 17), (3, 15, 46, 20), (4, 13, 38, 18)]),
    ("merge of 8", 15, 81, 0, [(7, 15, 97, 18), (4, 13, 69, 17), (5, 12, 43, 12)]),
    ("merge of 16", 16, 81, 0, [(7, 15, 119, 21), (5, 15, 52, 19), (5, 14, 35, 16)]),
    ("final", 12, 40, 0, [(6, 18, 46, 20), (4, 16, 38, 18), (4, 17, 26, 16)]),
    ("deep final", 12, 40, 0, [(6, 20, 37, 23), (4, 21, 25, 24), (4, 18, 24, 20)])]]


def table(shapes):
    print("  shape           room  calls      kB   h_t     h  log2 N  log2 prover's calls")
    for s in shapes:
        N, ht, h = s.positions()
        print(f"  {s.name:14}{s.room():6} {s.calls():6} {s.size() / 1e3:7.1f} {ht:5} {h:5} {log2(N):7.2f}"
              f" {log2(s.prover_calls()):7.2f}")


if __name__ == "__main__":
    print("The count against the BLAKE3 prover (blake3-leaf-proof/counts.out): calls")
    runs = (CODE / "short-proofs/blake3-leaf-proof/counts.out").read_text()
    for text, calls in re.findall(r"leaf ([\d,]+)\n.*hash: (\d+)", runs):
        s = parse(F1, "", text)
        if text.split(",")[5] != "2":  # the fixed-key variant hashes its chains differently
            print(f"  {text:56} {s.calls():5}   run: {calls:>5}")
    print("The count against the registry design's wallet proofs (leaf_bench.out): calls, kB")
    runs = (CODE / "systems/registry-specification/leaf_bench.out").read_text()
    found = re.findall(r"shape ([\d,]+)@.*verifier calls (\d+).*\n  proof (\d+) to (\d+) B", runs)
    for text, calls, low, high in {run[0]: run for run in found}.values():
        s = parse(F1, "", text)
        print(f"  {text:56} {s.calls():5} {s.size() / 1e3:6.1f}   run: {calls:>5}"
              f" {int(low) / 1e3:.1f} to {int(high) / 1e3:.1f}")
    print("The count against the BLAKE2b-384 prover (wide_runs.out): calls, bytes, constraints, spare words")
    runs = Path(__file__).with_name("wide_runs.out").read_text()
    for text, *run in re.findall(r"([\d,]+): bytes (\d+) .*hash: (\d+), mul: (\d+).*aux: (\d+)", runs):
        s = parse(wide("", 48, 5, public=16, packed=True), "", text, nfin=False)
        print(f"  {text:44} {s.calls():5} {s.size():7.0f} {s.arithmetic()[0]:6} {s.arithmetic()[1]:6}"
              f"   run: {run[1]:>5} {run[0]:>7} {run[2]:>6} {run[3]:>6}")
    for shapes in (P1, P2, PD):
        print(shapes[0].f.name)
        table(shapes)
    top = lambda f: max(REGISTRY, key=f)
    print(f"All {len(REGISTRY)} shapes of the prototype: largest log2 N"
          f" {log2(top(lambda s: s.hiding * s.positions()[0]).positions()[0]):.2f} (wallet),"
          f" {log2(top(lambda s: s.positions()[0]).positions()[0]):.2f} (any);"
          f" largest h {top(lambda s: s.positions()[2]).positions()[2]}, calls {top(Shape.calls).calls()}")
    print("Strata at P1:", ", ".join(f"{s.name} {sum(v[2] for v in s.levels)}" for s in P1))
    print(f"2^48 wallet proofs for 1,983 calls make 2^{48 + log2(P1[0].prover_calls() + P1[0].calls()):.1f} calls")
