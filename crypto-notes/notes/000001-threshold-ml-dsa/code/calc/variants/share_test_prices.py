"""What an opened value adds to an attempt, beside nonce and commitment: section 5 and Table 3 of proofs/lower-bounds/share-tests.md.

Run: python3 share_test_prices.py
Each attempt is cut in two by the message formats. The first part makes the nonce and opens the commitment. The second serves the test alone:
noise, mask, cells, the product with the key, the rounds that hold nothing else, and the openings of value and verdict. A signer with local tests
pays the first part for each attempt and one response. The count favours it: its verdicts are free, and it deals to no more holders than the rival.
Under encryption its shares cost no message, and it pays the coin, the commitment, the share of w and the opener. The gate and the digest of the
batch go to the test, and a second line gives them to the nonce. Bytes are those of moulin/_majority_model.py and graupel/costs.py, and the least
counts of attempts are read from share_contrast.out.
Controls: the two parts return the printed signatures, each cut meets a second count (the round tables for Moulin, the stored rows of bytes before the
message for Graupel), and the same tests refuse a cut that moves w or the 764 bits to the other part.
"""
import contextlib
import importlib
import io
import json
import re
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "moulin"))
hm, counts = importlib.import_module("_majority_model"), importlib.import_module("counts")
with contextlib.redirect_stdout(io.StringIO()):
    graupel = runpy.run_path(str(HERE.parent / "graupel" / "costs.py"))
bound = (HERE / "share_contrast.out").read_text()
least = float(re.search(r"^25 8 8 \|.*?\| (\S+)", bound, re.M)[1])
CAPS = [(int(cap), float(a), float(b)) for cap, a, b in re.findall(r"^  cap 2\^(\d+): (\S+) (\S+)$", bound, re.M)]
K, D = 32, 2816

own = counts.NOISE_SIGNS + counts.MASK_SIGNS + D + counts.BIT_PRODUCTS
print(f"products of the test's own parts: {own:,} of {hm.PRODUCTS:,}, one in {hm.PRODUCTS / own:.1f}")


@contextlib.contextmanager
def changed(**names):
    old = {k: getattr(hm, k) for k in names}
    vars(hm).update(names)
    yield
    vars(hm).update(old)


def plain(f, m):
    """Bytes of a batch at a dealer, whole and with the nonce alone. Rounds 6 to 10, 18 and 19 of its table then hold nothing."""
    with changed(SIGNS=counts.NONCE_SIGNS, MASKS=D, PRODUCTS=hm.PRODUCTS - own, OPENED=[counts.NONCE_SIGNS, D, D]):
        bare = hm.total(hm.plain_batch(f, m, K, more=(-(256 + 242) * K - D, 0)))
    return hm.total(hm.plain_batch(f, m, K)), bare - sum(hm.key_entry(f, m)) - hm.seal(m, 7)


def packed(f, kappa, m, holders):
    """The same in a packed batch, where rounds 8 to 11, 19 and 20 hold nothing."""
    def no_groups(kappa, attempts):
        c, _, audited, units, *_ = sizes(kappa, attempts)
        return c, 0, audited, units, 22 * units, 3 * units, 82 * units + c + 1
    sizes = hm.packed_sizes
    with changed(packed_sizes=no_groups):
        bare = hm.total(hm.packed_batch(f, kappa, m, holders, K, "rounder", (-256 * K - D, 0)))
    gone = hm.vp(256 * K) + sum(hm.key_entry(f, holders)) + hm.seal(m, 4) + hm.seal(holders, 2)
    return hm.total(hm.packed_batch(f, kappa, m, holders, K, "rounder")), bare - gone


print("one attempt of a batch of 32, kB: whole, the test's own parts, their share")
batches = {"three parties": plain(1, 3), "17 parties": plain(8, 17), "packed on 25": packed(8, 5, 25, 17)}
for name, (whole, bare) in batches.items():
    print(f"  {name}: {whole / K / 1e3:.1f}, {(whole - bare) / K / 1e3:.1f}, one in {whole / (whole - bare):.0f}")

# Each row: nonce and commitment, what the test adds, attempts, the response of a signature, the printed signature, and the gate with the digest.
online, response = hm.six_rounds(8, 17, 1)
verdict = 2 * (hm.TAG * 16 + hm.vp(1))  # rounds 4 and 5
whole, bare = batches["packed on 25"]
rows = {"fresh signs, packed": (bare / K + online - verdict, (whole - bare) / K + verdict, 1 / hm.STANDARD, response, 363e3, 0)}
coin, tries = graupel["COIN"] / 7, graupel["STOCK"][17]
rows["Graupel"] = (coin + graupel["FIX"] + 48, graupel["online"](17, 1, 1) + 64 / 7 - 48 - 4960 / tries, tries, 4960, 20.5e3, 64 / 7 + 32 * 16)  # a response with each attempt
print(f"17 of 25, kB: nonce and commitment | the test adds | attempts | signature | {least:.0f} attempts, and with the response | attempts that tie | least cap, and at the best width")
ok = True
for name, (n, a, tries, z, printed, gate) in rows.items():
    signature = tries * (n + a) + z
    ok &= abs(signature / printed - 1) < 0.005
    for label, m in [(name, n)] + [("  with the gate in the nonce", n + gate)] * (gate > 0):
        tie = (signature - z) / m
        caps = ", ".join(f"2^{min(row[0] for row in CAPS if row[i] > tie)}" for i in (1, 2))
        print(f"  {label}: {m / 1e3:.1f} | {(n + a - m) / 1e3:.1f} | {tries:.2f} | {signature / 1e3:.1f} | {least * m / 1e3:,.1f}, {(least * m + z) / 1e3:,.1f} | {tie:.2f} | {caps}")
n, a, tries = rows["fresh signs, packed"][:3]
print(f"packed: the test adds {a / n:.1%}, and {least:.0f} attempts tie if nonce and commitment take {tries * a / (least - tries) / 1e3:.1f} kB")

# Second counts of the test's parts. A value takes 5.5 bytes. Rounds 4 to 10 open 320, 352, 256 + 373, 75, 30, 15 and 244 of them, 1,665 in all.
opened = lambda bits, f, m: 5.5 * (bits + 1665 + (f - 1) / (f + 1) * (bits + 1165 + 498 + D / K)) + (sum(hm.key_entry(f, m)) + hm.seal(m, 7)) / K
slots = lambda bits, share: 5.5 * (share * ((1 + 4 / 17) * (bits + 764 + 1409) + 11 / 17 * (bits + 764 + 1165)) + 7 / 17 * 498 + 256)
stored = {r["what"]: r["value"] for r in map(json.loads, (HERE.parents[2] / "benchmarks/rows/graupel.jsonl").open())
          if r["setting"].get("t") == 17 and r["setting"].get("block") == 7}
ahead = stored["bytes-offline"] * stored["accept"] - 64 / 7 + 48
second = {"three parties": lambda w, bits: ((batches["three parties"][0] - batches["three parties"][1]) / K, opened(bits, 1, 3)),
          "17 parties": lambda w, bits: ((batches["17 parties"][0] - batches["17 parties"][1]) / K, opened(bits, 8, 17)),
          "packed": lambda w, bits: ((whole - bare) / K, slots(bits, 7 / 32) + (5.5 * 7 / 17 * D + sum(hm.key_entry(8, 17)) + hm.seal(25, 4) + hm.seal(17, 2)) / K),
          "opening of w": lambda w, bits: (online - verdict, 3 * hm.TAG * 16 + w * (hm.vq(1536) + hm.vq(171))),
          "Graupel": lambda w, bits: (rows["Graupel"][0], ahead - (1 - w) * 2688)}
met = lambda w, bits: [abs(x / y - 1) < (0.02 if i < 3 else 0.001) for i, (x, y) in enumerate(f(w, bits) for f in second.values())]  # the first three leave the check out
print("control, the cut and its second count in kB:", "; ".join("%s %.2f, %.2f" % (name, *(x / 1e3 for x in f(1, 764))) for name, f in second.items()))
print(f"control, second counts with w and the 764 bits left out meet {sum(met(0, 0))} of {len(second)} cuts")
ok &= all(met(1, 764)) and not any(met(0, 0))
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
