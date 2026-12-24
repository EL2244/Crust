# The prices of Section 3, from figures on other pages. Pairs are (128 kB variant, 81 kB variant); ranges are (low, high).
import os, re
from dated_stock import run

BATCH = 32
read = lambda path: open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..", path)).read()
find = lambda name, text: [float(x) for x in re.findall(rf"^{name}: ([\d.]+)", text, re.M)]

# Seconds on the host, as measured in two series; hash calls to verify a child, from self-verifying-proof-coding.md.
TIMES = [read(f"systems/build-timings/{v}.out") for v in ("cube-root", "seeded")]
span = lambda name: [(min(find(name, t)), max(find(name, t))) for t in TIMES]
BEFORE, MERGE, CLOSE = span("before approval"), span("merge"), span("rerandomize and seal")
STEP = span("after approval")  # the step that checks a hash signature
WIDE = [find("75 payments", t)[0] / 75 for t in TIMES]  # a payment's share of a block proof for 75
CHILD = (3094 + 24, 1800 + 24)
ROOM = (2 * CHILD[0], 3903)  # calls in a step; the first is a lower bound, since a merge holds two children
HASH_CHECK = 1663  # calls to verify the hash signer, from recursive-hash-signer.md

# The shorter hash signer, from stateless-hash-signer.md.
SHORT_CHECK = 1348 + 3  # with the calls that open D_0 and kd and hash the txid

# ML-DSA-87 in form X on the 81 kB variant. Each list has the hash signer (if it applies), form Y and form X.
ML = read("signing/stock-mldsa-proof/cycle/times.out").split("variant cube-root")[0]
ML_PROOF, ML_STEP = find("ml alone", ML)[-1], find("after approval", ML)[-1]  # the proof of ml alone, and with the step that verifies it
slower = lambda *names: sum(find(n, ML)[-1] for n in names) / sum(find(n, ML)[0] for n in names)
ML_MERGE, ML_CLOSE, ML_WIDE = slower("merge of two"), slower("rerandomize", "seal"), slower("75 payments to a block proof")

# Millions of cycles on an emulated Cortex-M4, in two passes unless said otherwise, from outputs under code/signing and code/shared.
HASH_ALL, HASH_SIGN, HASH_KEY = 317.2, 300.8, 7.3  # recursive-hash-signer/device_wallet.out, device.out; the key in one pass
SLOW_FLASH = 1.59
SHORT_SIGN, SHORT_KEY = 222.5, 2 * 2.7  # stateless-hash-signer/device.out
ML_ALL = (65.5, 69.8)  # stock-mldsa-proof/device/run.out, form X with the hash signer's checks and with all
ML_KEY = 260.0 / BATCH  # mldsa-signer/totals.out
CALL = 1025e-6  # device-kit/calls.out
# Seconds at 64 MHz for FN-DSA-1024, from Pornin's cycle counts.
FN_SIGN, FN_KEY = 0.75, 4.43


def seconds(cycles):
    return cycles * 1.12 / 64


def show(name, *cells):
    text = lambda c: "-".join(f"{x:.3g}" for x in c) if isinstance(c, tuple) else f"{c:.3g}"
    print(f"{name}:", ", ".join(text(c) for c in cells))


add = lambda *ranges: tuple(map(sum, zip(*ranges)))
times = lambda k, r: tuple(k * x for x in r)

print("Bytes added: opening of D_0, key, signature")
for name, vk, sig in (("shorter hash", 32, 16736), ("ML-DSA-87", 2592, 4627), ("FN-DSA-1024", 1793, 1280)):
    print(f"{name}: {64 + vk + sig}")

print("\nDevice, seconds: shorter hash signer, ML-DSA-87, FN-DSA-1024")
show("unchanged reply", seconds(HASH_ALL))
show("outer key, two passes", seconds(SHORT_KEY), seconds(ML_KEY), 2 * FN_KEY)
show(
    "reply",
    seconds(HASH_ALL - HASH_SIGN + SHORT_KEY + SHORT_SIGN),
    tuple(seconds(c + HASH_KEY) for c in ML_ALL),
    (2 * FN_SIGN + FN_KEY, 2 * FN_SIGN + 2 * FN_KEY),
)
certify = seconds(HASH_ALL)
refill = (
    certify + seconds(BATCH * SHORT_KEY),
    certify + seconds(BATCH * ML_KEY),
    (certify + BATCH * FN_KEY, certify + BATCH * 2 * FN_KEY),
)
show("one refill", *refill)
rates = (run(365, 0, 60)[1], run(1, 0, 400)[1])
show("refills a payment, daily and yearly", rates)
show(
    "refill time a payment",
    times(refill[0], rates),
    times(refill[1], rates),
    (rates[0] * refill[2][0], rates[1] * refill[2][1]),
)

print("\nHost, seconds: unchanged, shorter hash signer, ML-DSA-87 (81 kB only)")
for v, name in enumerate(("128 kB", "81 kB")):
    per_step = (ROOM[v] - CHILD[v]) // SHORT_CHECK  # outer signatures beside one child
    steps = -(-2 // per_step)
    ml = lambda cell: (cell,) if v else ()
    print(name, "- outer signatures of the shorter signer in one step:", per_step)
    show("  proving before approval", BEFORE[v], add(BEFORE[v], STEP[v]))
    show("  proving after approval", STEP[v])
    merge_ml = tuple(m * ML_MERGE + 2 * ML_STEP for m in MERGE[v])
    show("  first merge of two", MERGE[v], add(MERGE[v], times(steps, STEP[v])), *ml(merge_ml))
    close_ml = tuple(m * ML_CLOSE + ML_STEP for m in CLOSE[v])
    show("  block proof for one", CLOSE[v], add(CLOSE[v], STEP[v]), *ml(close_ml))
    wide_ml = WIDE[v] * ML_WIDE * (1 + HASH_CHECK / CHILD[v]) + ML_PROOF
    show("  block proof for 75, a payment", WIDE[v], WIDE[v] * (1 + SHORT_CHECK / CHILD[v]), *ml(wide_ml))
show("the proof of ml alone, forms Y and X", *find("ml alone", ML))

print("\nA token: bytes, millions of cycles in one pass, seconds for two, the same with slow flash")
calls = 3 * 4096 + 4095
show("token", 32 + 12 * 32, calls * CALL, seconds(2 * calls * CALL), SLOW_FLASH * seconds(2 * calls * CALL))
