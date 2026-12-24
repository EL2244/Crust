"""The price of a key generation of ML-KEM-1024 beside the cap that the counted rows of majority and helped Moulin put on it.

Run: python3 mlkem_price.py   (a second)
The library charges kappa steps for each bit of input, and the rows cap kappa at g / 2 (Priced in Counted/ForgeryNumbers.lean). Key generation
has the shortest input for its work, 514 bits, so it may take 257 permutations. A permutation is 592,662 gates, or g steps.
The counts of operations are those of FIPS 203, Algorithms 7 to 9, 11 to 13 and 16. Their prices are estimates from above:
  Circuit. Classical gates with two inputs, since own steps are classical: schoolbook products, 13 conditional subtractions for a remainder, one
  sponge that starts anew once an entry is full, and a network of 13 layers that packs the accepted samples of all entries.
  Machine. The prices of lean/Cost/Statement/Machine.lean, with 64 steps more for each operation and 160 for each pass of a loop.
"""
import re
from fractions import Fraction
from math import ceil, comb, log2
from pathlib import Path

LEAN = Path(__file__).resolve().parents[3] / "lean"
PERMUTATION, BITS, Q, BLOCKS = 592662, 514, 3329, 68
verdict = lambda b: "pass" if b else "WRONG"
control = lambda b: "DID NOT FAIL" if b else "fails, as it must"
up = lambda x, d=1: "%.*f" % (d, -(-x * 10**d // 1) / 10**d)

# 1. Permutations: G, the blocks of SHAKE128 for 16 entries, 8 calls of the PRF, and H on 1,568 bytes.
calls = lambda blocks: 1 + blocks + 8 + 1568 // 136 + 1
short = lambda n: Fraction(sum(comb(112 * n, j) * Q**j * (4096 - Q) ** (112 * n - j) for j in range(256)), 4096 ** (112 * n))
more = [1] + [short(n) for n in range(3, 13)]  # an entry needs more than 2, 3, ... 12 blocks of 112 samples
law = {n + 3: a - b for n, (a, b) in enumerate(zip(more, more[1:]))}
t = 2**90  # Markov's inequality on t^N for the sum N of blocks, beside an entry with more than 12
chance = sum(p * t**n for n, p in law.items()) ** 16 / t ** (BLOCKS + 1) + 16 * more[-1]
tail = log2(chance.numerator) - log2(chance.denominator)
print("1. Permutations: %d at three blocks an entry, %d at %d blocks in all, which a random seed passes with chance under 2^%d" % (calls(48), calls(BLOCKS), BLOCKS, ceil(tail)))

# 2. The rest: 8 transforms, 16 products of transforms, 4 sums, sampling and encoding.
butterflies, pairs, samples = 8 * 7 * 128, 16 * 128, 112 * BLOCKS
cond = 13 * (5 + 3)
mul, add = 144 + 132 * 5 + 13 * cond, 13 * 5 + cond
gates = butterflies * (mul + 2 * add) + pairs * (5 * mul + 4 * add) + 1024 * add + BLOCKS * 1600 * 3 + samples * (65 + 65 + 13 * 4 * 26) + 2048 * (30 + add)
op = lambda *steps: sum(steps) + 64 * len(steps)
read, write, loop = op(18), op(18), 160
steps = (butterflies * (op(169, 325, 25, 182, 25, 26, 182, 13, 13, 13, 13, 20, 20) + 3 * read + 2 * write + loop)
         + pairs * (op(*[169] * 5, 325, 50, 50, 50, 50, 351, 351, 13, 13, 13, 20, 20) + 7 * read + 2 * write + loop)
         + 1024 * (op(25, 182, 13) + 2 * read + write + loop) + samples * (op(26, 13, 2, 20) + write + loop)
         + 2048 * (op(*[8] * 10, 25, 182) + write + loop)
         + (BLOCKS * 7 * 2 * 1344 + samples * 2 * op(12)) + (8 * 8 * 2 * 1024 + 2048 * 2 * op(12))  # strings cut in halves down to a sample
         + (2 * 10 * 3 * 12288 + 2048 * (op(12, 12) + read + loop)) + 8 * 25344)  # samples joined in halves, and the two keys
as_circuit = calls(BLOCKS) + gates / PERMUTATION
print("2. The rest: 2^%s gates as a circuit, so %d permutations in all; 2^%s steps as code of the machine, so %d at g = 2^18"
      % (up(log2(gates)), ceil(as_circuit), up(log2(steps)), ceil(calls(BLOCKS) + steps / 2**18)))

# 3. The cap, read from the Lean files, and the rows at the machine's own prices.
def table(name):
    text = (LEAN / name).read_text()
    return text, {int(j): eval(row.replace("^", "**")) for j, row in re.findall(r"\| (\d+) => (\[[^\[\]]*\])\n", text)}


def spent(c, i, g, kappa, bits, m=72, n=2**40):
    at = lambda j: c.get(j, [0] * 3)[i]
    priced = lambda j: sum(at(j + d) * y for d, y in enumerate((1, 2**20, kappa, 2**24, g, 2**24)))
    return (priced(8) + n * priced(16) + (2**m + 1) * (priced(32) + at(43) * n + at(44) * 2**24)
            + (n + 2**m + 1) * (at(40) * bits + at(41) * g * (bits // 1088 + 1)))


for design in ("MoulinMajority", "MoulinHelped"):
    text = table(design + "/Counted/ForgeryNumbers.lean")[0]
    cap = lambda e: eval(re.search(r"y\.κ ≤ (.*?) ∧", text)[1].replace("^", "**").replace("/", "//"))
    code = lambda e: -(-(calls(BLOCKS) * 2**e + steps) // BITS)
    print("3. %s: the cap covers the circuit at g = 2^13 and 2^18: %s; the code at 2^18: %s; the code at 2^13 needs kappa up to 2^%s, against 2^%d"
          % (design, verdict(all(as_circuit * 2**e <= BITS * cap(e) for e in (13, 18))), verdict(code(18) <= cap(18)), up(log2(code(13))), log2(cap(13))))
    for name, bits in (("Forgery", 2**30), ("Combined", 2**33)):
        c = table("%s/Counted/%sNumbers.lean" % (design, name))[1]
        row = lambda e, kappa: ", ".join(up(log2(spent(c, i, 2**e, kappa, bits)), 2) for i in (0, 1))
        print("   %s, log2 of steps at 2^72 messages (ML-KEM, lattices): %s at g = 2^13; %s there with the code's price; %s at g = 2^18"
              % (name, row(13, cap(13)), row(13, code(13)), row(18, cap(18))))
print("control, a cap of 2^12 at g = 2^18 covers the %d permutations: %s" % (calls(48), control(calls(48) * 2**18 <= BITS * 2**12)))
