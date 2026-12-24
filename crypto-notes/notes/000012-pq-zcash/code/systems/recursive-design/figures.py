"""Figures that the short account of the recursive design derives from its parameters, sizes and times."""

import math, os, re, sys

sys.dont_write_bytecode = True
CODE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
sys.path.insert(0, os.path.join(CODE, "shared", "tachyon-sizes"))
import tachyon_sizes as tachyon

WORD, EPOCH, BLOCK_SECONDS, YEAR = 32, 4096, 75, 365.25 * 86400
ROWS, RELAY_CAP, STAMP_CAP, PROOF_ROOM, FRAMING = 16384, 500, 32, 2**21, 46
BODY, SCANNING_BODY, CHANNEL_BODY, BODY_ROOM = 60 + 32 + 4 * 64 + 4, 2272, 896, 2**21

# For the 81 kB and the 128 kB variant: bytes as in levels.out and search.out, and seconds from the timed runs.
MERGEABLE, BLOCK_PROOF = (80864, 127880), (59840, 107480)
timed = [open(os.path.join(CODE, "systems", "build-timings", v + ".out")).read() for v in ("seeded", "cube-root")]
seconds = lambda pattern: [[float(x) for x in re.findall(pattern, t, re.M)] for t in timed]
BEFORE, AFTER = seconds(r"^before approval: (.*)"), seconds(r"^after approval: (.*)")
TEN_YEARS, FULL_BLOCK = seconds(r"^2054 lookups: before approval ([\d.]+)"), seconds(r"^500 payments: ([\d.]+)")
mean = lambda xs: sum(xs) / len(xs)
# The device: mean cycles on the emulator and the factor for flash with wait states, then an assumed clock and margin.
run = open(os.path.join(CODE, "signing", "recursive-hash-signer", "device_wallet.out")).read()
CYCLES, SLOW_FLASH = map(float, re.search(r"^2 passes: .*? mean ([\d.]+) .* or ([\d.]+), so", run).groups())
CYCLES, CLOCK, MARGIN = CYCLES * 1e6, 64e6, 1.12

pair = lambda f, xs: f"{f(xs[0])} ({f(xs[1])})"
print("Body without a memo:", BODY, "bytes; Tachyon's:", tachyon.body(4))
print("Mergeable proof over a Tachyon wallet's proof:", pair(lambda x: f"{x / tachyon.WALLET_PROOF:.0f}", MERGEABLE))
print("Block proof less Tachyon's, kB:", pair(lambda x: f"{(x - tachyon.BLOCK_PROOF) / 1e3:.0f}", BLOCK_PROOF))
print("Saved per payment, bytes:", tachyon.merged(4) - BODY)
print(
    "Unmerged payments without memos in 2 MB:",
    pair(lambda x: int(2e6 / (BODY + FRAMING + x)), BLOCK_PROOF),
    "; Tachyon:",
    int(2e6 / tachyon.alone(4)),
)
print("Stamps in the room for proofs:", pair(lambda x: min(STAMP_CAP, PROOF_ROOM // x), BLOCK_PROOF))
print(
    f"Bodies with memos over Tachyon's without: channel {CHANNEL_BODY / tachyon.body(4):.1f},"
    f" scanning {SCANNING_BODY / tachyon.body(4):.1f}"
)

per_year = YEAR / (EPOCH * BLOCK_SECONDS)
print(
    f"An epoch: {EPOCH * BLOCK_SECONDS / 86400:.1f} days; {per_year:.1f} a year; the lag: {511 * BLOCK_SECONDS / 3600:.1f} hours"
)
for rows in (4096, ROWS):
    print(f"{rows} rows: {rows / per_year:.0f} note-years, or four notes of {(rows - 1) // 4 / per_year:.1f} years")
for words in (4, 9):
    print(
        f"Two epochs of {words} words per payment, at 12 per second: {12 * words * WORD * 2 * EPOCH * BLOCK_SECONDS / 1e9:.2f} GB"
    )
# Full blocks: a body takes 60 bytes, 32 for each group of four actions and 64 for each action, and stores one word per
# action. A bundle has at most 4,095 actions.
body = lambda n: 60 + WORD * -(-n // 4) + 2 * WORD * n
whole, left = divmod(BODY_ROOM, body(4095))
actions = whole * 4095 + max(n for n in range(4096) if n == 0 or body(n) <= left)
for name, words in (
    (f"{BODY_ROOM // CHANNEL_BODY} channel bodies", 4 * (BODY_ROOM // CHANNEL_BODY)),
    (f"{actions} actions without memos, {BODY_ROOM / actions:.0f} bytes each", actions),
):
    print(f"Two epochs of blocks with {name}: {words * WORD * 2 * EPOCH / 1e9:.1f} GB")
print(
    f"Scanning bodies: {SCANNING_BODY * YEAR / 1e9:.0f} GB a year at 1 per second, {10 * SCANNING_BODY * YEAR / 1e9:.0f} at 10,"
    f" {100 * SCANNING_BODY * YEAR / 1e12:.1f} TB for ten years at 10"
)
for inputs in (1, 2, 3):
    actions = inputs + 2
    print(
        f"{inputs} inputs, payee and change: stored {4 * -(-actions // 4)} words if padded, published {2 * actions + 1} if not"
    )

fast = CYCLES * MARGIN / CLOCK
print(f"Device: {fast:.1f} s, or {fast * SLOW_FLASH:.1f} s with slow flash")
print(
    "Approval to finished proof:", pair(lambda t: f"{fast + min(t):.1f} to {fast * SLOW_FLASH + max(t):.1f} s", AFTER)
)
print("Proving after approval, s:", pair(lambda t: f"{mean(t):.2f}", AFTER))
print("A payment from new notes, s:", pair(lambda i: f"{mean(BEFORE[i]) + mean(AFTER[i]):.2f}", (0, 1)))
print("A payment from ten-year-old notes, s:", pair(lambda i: f"{TEN_YEARS[i][0] + mean(AFTER[i]):.2f}", (0, 1)))
print(
    f"Relay cap: {RELAY_CAP / BLOCK_SECONDS:.1f} payments per second; cores to prove them:",
    pair(lambda t: f"{t[0] / BLOCK_SECONDS:.2f}", FULL_BLOCK),
)
print(
    f"Generic queries, classical and quantum: a lucky challenge 2^132 and 2^{132 // 2},"
    f" a collision of words 2^{8 * WORD // 2} and 2^{8 * WORD / 3:.0f}"
)

# Result 1 at the sizes of the test's running example.
n, k, field = 230685, 414, 64
bound = lambda r: math.log2(math.comb(n, k + 2 * r + 1)) - field * (r + 1)
print("Result 1, log2 of the bound:", ", ".join(f"{bound(r):.1f} at r = {r}" for r in range(93, 97)))
print(f"Result 1: above 1 for every r up to {max(r for r in range(200) if all(bound(s) > 0 for s in range(r + 1)))}")
print(f"The response at r = 105 is longer by {105 / k:.2f}")
