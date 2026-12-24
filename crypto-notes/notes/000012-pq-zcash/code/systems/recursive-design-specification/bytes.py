"""Bytes of the recursive design: per payment, per day and per year.

Bodies and memos follow the wire format. Proof sizes are read from the outputs of the programs that
compute or make the proofs, and Tachyon's come from ../../shared/tachyon-sizes.
With the argument svg, the program prints the figure of Appendix F instead.
"""

import math
import os
import re
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(HERE, "../../shared/tachyon-sizes"))
import tachyon_sizes as tachyon

WORD, BLOCK_SECONDS, DAY, YEAR = 32, 75, 86400, 365.25 * 86400
# a stamp's count, flag, anchor and length (section 17), the proof's hash and first byte
FRAMING = 13 + 32 + 1
KEM = {1024: (1568, 1568), 768: (1184, 1088), 512: (800, 768)}  # key, ciphertext (FIPS 203)
LOADS = (1, 10, 75, 500, 910)


def saved(path):
    return open(os.path.join(HERE, "../..", path)).read()


def read(path, pattern):
    return int(re.search(pattern, saved(path), re.M).group(1))


def seals():
    """Mean size of the seals that were made, by the number of slots, up to the cap of 1,024."""
    made = {}
    for name in ("formats.out", "times.out"):
        for slots, size in re.findall(
            r"^slots (\d+) .*?bytes (\d+)", saved("recursion/masked-wallet-aggregation/prototype/" + name), re.M
        ):
            made.setdefault(int(slots), []).append(int(size))
    return {slots: sum(sizes) / len(sizes) for slots, sizes in made.items() if slots <= 1024}


FORMAT, CODING = (
    "recursion/self-verifying-proof-format/levels.out",
    "short-proofs/self-verifying-proof-coding/search.out",
)
PROOF = {
    "81 kB variant": read(FORMAT, r"^Seal m .* acc 55 (\d+)"),
    "104 kB variant": read(CODING, r"^Johnson 12,.* accumulator (\d+)"),
    "128 kB variant": read(CODING, r"^cube root 12,.* accumulator (\d+)"),
    "270 kB variant": read(CODING, r"^unique 13,.* accumulator (\d+)"),
    "commit-first proof": read("short-proofs/commit-first-block-proof/demo.out", r"^middle.* block string (\d+)"),
    "three-layer terminal": read(
        "short-proofs/recursive-backend-block-proof/recursive-design/run.out", r"^three-layers-shorter.* mean (\d+)"
    ),
}
SEAL = seals()
FIRST, POST = 0.2, 129 * WORD / 30  # share of first contacts; a post of 129 words for every 30 payments


def bare(actions=4):
    """A body without memo, with an expiry (section 17)."""
    return 60 + WORD * -(-actions // 4) + 2 * WORD * actions + 4


def entry(kem, text=2):
    return (6 + text) * WORD + KEM[kem][1]


def body(kem=1024, text=2, groups=1):
    return bare(4 * groups) + 3 * WORD + groups * entry(kem, text)


def stamp(name):
    return PROOF[name] + FRAMING


CHANNEL_MEMO = (2 + 3 * 5) * WORD  # two words, then three entries of five words
MEAN_MEMO = CHANNEL_MEMO + FIRST * KEM[1024][1]
BLOCK = {  # bytes of a block of n payments
    "scanning": lambda n: n * body() + stamp("81 kB variant"),
    "bounded-depth": lambda n: n * body() + SEAL[min(s for s in SEAL if s >= n)],
    "channel": lambda n: n * (bare() + MEAN_MEMO) + stamp("81 kB variant"),
    "Tachyon, channel memo": lambda n: tachyon.block(n, 4, MEAN_MEMO),
}


def tables():
    print("Bodies, in bytes")
    print(f"  without memo {bare()}; channel wallet {bare() + CHANNEL_MEMO}, and its posts per payment {POST:.0f}")
    for kem, (key, ct) in KEM.items():
        print(
            f"  ML-KEM-{kem}: address {3 * WORD + key}, body {body(kem)}, with long text {body(kem, 16)},"
            f" further group {body(kem, groups=2) - body(kem)}, bodies in 2^21 bytes {2**21 // body(kem)},"
            f" channel wallet's first contact {bare() + CHANNEL_MEMO + ct}"
        )
    print(f"  most groups under the memo's cap of 2^15 words: {(2**15 - 3) // (entry(1024) // WORD)}")

    print("On-chain kB per payment, at", LOADS, "per block")
    for name, size in BLOCK.items():
        print(f"  {name:22}", *(f"{size(n) / n / 1e3:6.1f}" for n in LOADS))
    print(f"  {'channel, with posts':22}", *(f"{(BLOCK['channel'](n) / n + POST) / 1e3:6.1f}" for n in LOADS))

    print("Payments per block at which we draw level with Tachyon, with equal memos")
    for inputs in (2, 1):  # three new notes on both sides; we pad to a full group
        print(
            f"  {inputs} in, saving {tachyon.merged(inputs + 2) - bare()} bytes:",
            ", ".join(f"{name} {tachyon.draws_level(stamp(name), bare(), inputs + 2)}" for name in PROOF),
        )
    print(
        "  our channel memo against a memo of 96 bytes:",
        ", ".join(
            f"{name} {tachyon.draws_level(stamp(name), bare() + CHANNEL_MEMO, 4, 96)}"
            for name in ("81 kB variant", "128 kB variant")
        ),
    )
    print(
        f"Scanning body {body()}, against a merged Tachyon payment with the channel memo {tachyon.merged(4) + MEAN_MEMO:.0f}"
    )

    print("At 0.1, 1 and 12 payments per second")
    for name, size in [*list(BLOCK.items())[:3], ("default bodies alone", lambda n: n * body())]:
        rates = [size(n) / BLOCK_SECONDS for n in (7.5, 75, 900)]
        print(
            f"  {name:22} MB per day",
            *(f"{r * DAY / 1e6:5.0f}" for r in rates),
            " GB per year",
            *(f"{r * YEAR / 1e9:4.0f}" for r in rates),
        )
    print(f"Scanning at the relay's cap of 500: {BLOCK['scanning'](500) * DAY / BLOCK_SECONDS / 1e6:.0f} MB per day")
    print(f"Bodies at 100 per second: {100 * body() * DAY / 1e9:.0f} GB per day")
    print(f"Blocks of 8.7 MB: {8.7e6 * DAY / BLOCK_SECONDS / 1e9:.0f} GB per day")

    print("Payments per second, at one group each")
    print(
        f"  relay {500 / BLOCK_SECONDS:.1f}; blocks {2**21 // body() / BLOCK_SECONDS:.1f}, or with channel wallets"
        f" {2**21 / (bare() + MEAN_MEMO + POST) / BLOCK_SECONDS:.0f};"
        f" epoch trees of depth 13: {3 * 4**14 / (4 * 4096 * BLOCK_SECONDS):.0f}"
    )
    for rate in (12, 100):
        print(
            f"Words stored for two epochs at {rate} per second: {rate * 4 * WORD * 2 * 4096 * BLOCK_SECONDS / 1e9:.2f} GB"
        )

    print("Mean number of addresses that shows all g keys")
    for g in (8, 256):
        print(f"  g = {g}: {sum(g / i for i in range(1, g + 1)):.0f}")

    n, p = 4 * 168 * 2 // 3, Fraction(3329, 4096)  # 12-bit candidates in four blocks of SHAKE128
    short = sum(math.comb(n, k) * p**k * (1 - p) ** (n - k) for k in range(256))
    print(f"Four blocks of SHAKE128 keep fewer than 256 coefficients: 2^{math.log2(short):.1f} per polynomial")


def svg():
    x = lambda n: 74 + 489.2 * math.log(n) / math.log(910)
    y = lambda b: 400 - 156.8 * math.log10(b / 1000)
    grey, out = 'fill="#5b6573"', []
    text = lambda a, b, s, o=grey: out.append(f'<text {o} x="{a:.1f}" y="{b:.1f}">{s}</text>')
    line = lambda pts, o: out.append(
        f'<polyline fill="none" points="{" ".join(f"{a:.1f},{b:.1f}" for a, b in pts)}" {o}/>'
    )
    text(
        8,
        20,
        "On-chain bytes per payment, by the number of payments in a block",
        'fill="#111" font-size="15" font-weight="700"',
    )
    text(
        8,
        40,
        "A body with its memo, plus its share of the block proof. Tachyon's blocks of one or two are left unmerged.",
    )
    text(8, 57, "With channels, one payment in five is a first contact, and posts are left out.")
    for n in LOADS:
        line([(x(n), 74), (x(n), 400)], 'stroke="#dde1e6"')
        text(x(n), 418, n, grey + ' text-anchor="middle"')
    for b in (1000, 3000, 10000, 30000, 100000):
        line([(74, y(b)), (570, y(b))], 'stroke="#dde1e6"')
        text(67, y(b) + 4.5, f"{b:,}", grey + ' text-anchor="end"')
    text(
        322,
        440,
        "payments per block (log scale; 75 is one per second; our relay stops at 500)",
        grey + ' text-anchor="middle"',
    )
    text(14, 237, "bytes per payment (log scale)", grey + ' text-anchor="middle" transform="rotate(-90 14 237)"')
    short = stamp("commit-first proof") - stamp("81 kB variant")
    every = sorted({round(910 ** (i / 60)) for i in range(61)})
    curves = [
        ("Bounded-depth variant", "2.3 kB body, 85 to 152 kB proof", "#0072B2", "", BLOCK["bounded-depth"], every),
        ("Scanning wallet", "2.3 kB body, 60 kB proof", "#009E73", "", BLOCK["scanning"], every),
        ("Scanning wallet, 29 kB proof", "", "#009E73", "6 3", lambda n: BLOCK["scanning"](n) + short, every),
        ("Channel wallet", "1.2 kB body, 60 kB proof", "#000000", "", BLOCK["channel"], every),
        ("Channel wallet, 29 kB proof", "", "#000000", "6 3", lambda n: BLOCK["channel"](n) + short, every),
        (
            "Tachyon, with our channel memo",
            "1.8 kB body and txid, 17.7 kB proof",
            "#D55E00",
            "",
            BLOCK["Tachyon, channel memo"],
            every,
        ),
    ]
    top = 82
    for name, note, color, dash, size, points in curves:
        style = f'stroke="{color}" stroke-width="{1.8 if dash else 2.5}"' + (
            f' stroke-dasharray="{dash}"' if dash else ""
        )
        line([(x(n), y(size(n) / n)) for n in points], style)
        line([(582, top), (608, top)], style)
        text(614, top + 4, name, 'fill="#111" font-weight="700"')
        if note:
            text(614, top + 20, note, grey + ' font-size="12"')
        top += 45 if note else 29
    print(
        '<svg font-family="-apple-system,Segoe UI,Helvetica,Arial,sans-serif" font-size="13" viewBox="0 0 860 456"'
        ' xmlns="http://www.w3.org/2000/svg"><rect fill="#fff" height="456" width="860"/>' + "".join(out) + "</svg>"
    )


svg() if sys.argv[1:] == ["svg"] else tables()
