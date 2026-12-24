#!/usr/bin/env python3
"""shapes.py BLOCKS WORDS [grind=15] [margin=4] [id=8] [instances=0] [wide=0] [rounds=0] : the shortest wallet proof for a circuit of BLOCKS blocks of WORDS words.

Sizes are those of shape.h, and round errors those of ../../short-proofs/tower-inner-protocols/rounds.py. The points take at most
"grind" ground bits, and the glue takes 2^instances places if that exceeds the blocks. The line ends with the shape's text.
The search keeps to the shapes that Lean's verifier covers. With wide=1 it takes the whole range of shape.h: up to 32 blocks a coefficient,
84 points, 4,096 seeds and any dimension. With rounds=1 it also lists the other rounds by degree, with their ground bits and largest error.
"""
import collections
import math
import sys


def log_binomial(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def calls_for(lanes):
    return max(1, -(-lanes // 16))


class Format:
    def __init__(self, blocks, words, instances, cb, t, depth, cf):
        self.cb, self.t, self.depth, self.cf = cb, t, depth, cf
        self.ni = max(cb + 7, instances, (blocks - 1).bit_length())
        cells = 22 + words // 2
        self.second = 4 + (8 * cells + 4 > 320)
        radix = 13 + self.second
        self.pads = 2 + 4 * (8 * (self.ni // 2) + 2 * (self.ni % 2) + 55) + 4 * (radix - 4) + 2 * (2**cb - 1)
        masks = max(32, (t + 17) // 16 * 16)
        self.k = (max(masks - (-blocks >> cb), masks + 1 + self.pads) + 15) // 16 * 16
        self.rows, self.n = 8 * (cells << cb) + 20, t << depth + cf
        column = (cells << cb) + 3
        self.column_words, self.key = 2 * column + 10, (2 * column + 11) // 4 * 4

    def seeds(self, r, a):
        return (r + 1) * (64 - math.log2(self.rows)) - log_binomial(self.n, self.k + 2 * r + 1) + log_binomial(a - r - 1, self.k + r)

    def points(self, r, a, g):
        return g - math.log2(((max(a, self.k + 127 + r) - 1) / self.n) ** self.t + self.t * 2.0**-128)

    def rounds(self, r):
        """lanes of each message, in order, and the degree for which its round is ground; the round of the points has none"""
        ni, blocks = self.ni, 2 * (2**self.cb - 1)
        layer = [(16, 4)] * (ni // 2) + [(4, 2)] * (ni % 2) + [(18, 9)] * 6 + [(2, 4)]
        fold = [(16, 8), (4 * self.second - 4, 2 * self.second - 2), (12, 6), (12, 6)]
        return ([(self.k + r, 8)] + [(0, 8)] * ((ni + 6) // 8) + [(4, 4)] + layer * 4 + fold + [(32, 2)] + fold + [(2 * blocks, blocks)] * (self.cb > 0)
                + [(6, 3), (12, 6), (12, 6), (self.k // 8, self.k // 16 + r), ((self.k + 130) // 4, None)] + [(12, 6)] * 5)

    def messages(self, r):
        return [lanes for lanes, _ in self.rounds(r)]

    def ground(self, r, g, margin):
        """ground bits of each round"""
        first = 1 + (self.ni + 6) // 8  # these rounds draw eight challenges and are ground as for degree 10
        return [g if d is None else min(max(margin, 4), 12) + ((10 if i < first else d) - 1).bit_length() for i, (_, d) in enumerate(self.rounds(r))]

    def bytes(self, r):
        clear = 4 + 16 + 3 + 12 + self.k // 16 + 30
        query = 8 * self.column_words + 96 * (self.depth // 2) + 32 * self.cf
        return 8 * (4 + self.key) + 32 + 8 * (self.k + r) + 16 * (self.pads - 4 + clear) + 2 * (self.k + 127) + 4 * len(self.messages(r)) + self.t * query

    def calls(self, r):
        head = calls_for(4 + self.key + 4 * (self.t << self.cf))
        query = 1 + (self.column_words - 5) // 16 + self.depth // 2
        return head + sum(map(calls_for, self.messages(r))) + 4 + (2 * r + 21) // 20 + self.t * query

    def least(self, grind, bits):
        """the least r for the largest agreement that the points allow, then the least agreement and grinding for that r"""
        top = min(self.n, int(self.n * 2 ** ((grind - bits) / self.t)) + 1)
        while top > self.k and self.points(0, top, grind) < bits:
            top -= 1
        for r in range(1, (top - self.k) // 3 + 1):
            if self.seeds(r, top) >= bits and self.points(r, top, grind) >= bits:
                a = next(a for a in range(self.k + 3 * r, top + 1) if self.seeds(r, a) >= bits)
                return r, a, next(g for g in range(grind + 1) if self.points(r, a, g) >= bits)
        return None


def search(blocks, words, grind=15, margin=4, instances=0, wide=0):
    best = None
    for cb in range(6 if wide else 2):
        for depth in range(6, 15, 2):
            for cf in 0, 1:
                for t in range(12, 85 if wide else 33):
                    f = Format(blocks, words, instances, cb, t, depth, cf)
                    x = f.least(grind, 128 + margin) if f.n <= 65536 else None
                    sent = x and 2 ** (f.k + max(x[0], 127) - 1).bit_length()
                    if x and (sent <= -(-f.n // 4096) * 4096 if wide else x[0] < 256 and sent <= 2048) and (not best or f.bytes(x[0]) < best[0].bytes(best[1])):
                        best = (f, *x)
    return best


if __name__ == "__main__":
    o = dict(grind=15, margin=4, id=8, instances=0, wide=0, rounds=0)
    o.update((k, int(v)) for k, v in (a.split("=") for a in sys.argv[3:]))
    f, r, a, g = search(int(sys.argv[1]), int(sys.argv[2]), o["grind"], o["margin"], o["instances"], o["wide"])
    tail = f",15,0,0,0,0,{o['margin']}" if o["margin"] != 4 else ""
    print(f"k {f.k} rows {f.rows} points {f.n} bytes {f.bytes(r)} calls {f.calls(r)} seeds {f.seeds(r, a):.2f} points {f.points(r, a, g):.2f} "
          f"shape {f.cb},{f.t},{f.depth},{f.cf},{r + 1},{a},{g},{o['id']}{tail}")
    if o["rounds"]:
        ground = f.ground(r, g, o["margin"])
        kinds = collections.Counter((d, b) for (_, d), b in zip(f.rounds(r), ground) if d)
        print(f"rounds {len(ground)}, largest error of those with a degree 2^-{min(128 + b - math.log2(d) for d, b in kinds):.2f};",
              "degree, ground bits, count:", " ".join(f"{d},{b},{n}" for (d, b), n in sorted(kinds.items())))
        print("ground bits in order:", *ground)
