#!/usr/bin/env python3
"""What a whole network would spend (Appendix H, Section 3), from the sizes and times measured
on the default build. The evidence builder's share is computed in ../models."""
from math import ceil

from measured import Times, validate_us

BLOCK_S, EPOCH, LIFE = 75, 4096, 128      # seconds a block; blocks in an epoch; lifetime G
YEAR_S, DAY_S = 365.25 * 86400, 86400
BODY, LISTED, STREAM = 2454, 32, 1805     # bytes a payment with L34: body, entry in a stamp, stream
MUTABLE = 6 * 32 + 8 + 32 + 4             # tachygrams, fee, change commitment, expiry
FINAL_PROOF, PER_STAMP = 84_000, 1638     # bytes; payments under one stamp
VALUES, CHUNK, COMMITMENT = 4, 3712, 8192  # values a payment records; bucket size; its commitment

scenario = Times("scenario_cap")
chain = Times("chain_cap")
scan = [Times(n).lowest_median("scan, foreign cell") for n in ("device_l34", "device_l34_noifma")]


def size(x):
    for unit, name in ((1e15, "PB"), (1e12, "TB"), (1e9, "GB"), (1e6, "MB")):
        if x >= unit:
            return "%.3g %s" % (x / unit, name)
    return "%.3g MB" % (x / 1e6)


def plain(x):
    return "{:,.0f}".format(x) if x >= 100 else ("%.5f" % float("%.2g" % x)).rstrip("0").rstrip(".")


def totals(proof, receive_ms, merge_ms):
    rows = {}
    for rate in (1, 100, 50_000):
        n = rate * BLOCK_S
        stamps = ceil(n / PER_STAMP)
        block = n * (BODY + LISTED) + stamps * FINAL_PROOF
        check = scenario["validator: seal check 7,685 roots"] * 1e-3
        per_payment = validate_us(scenario) * 1e-6 - check / 1537
        closing = 1e-3 * (scenario["miner: release before the seal"] + scenario["miner: seal"])
        files = n * EPOCH * VALUES * (32 + COMMITMENT / CHUNK)   # bytes an epoch
        files_s = files / (EPOCH * BLOCK_S)
        join = (2 * EPOCH + LIFE) * n
        cells = [
            ("A block", size(block)),
            ("The chain, per year", size(block * YEAR_S / BLOCK_S)),
            ("Validator: cores", "%.2g" % (rate * per_payment + stamps * check / BLOCK_S)),
            ("Validator: the window Fwd", size(2 * EPOCH * n * VALUES * 32)),
            ("Relay: input per second", size(rate * proof)),
            ("Relay: cores", plain(rate * receive_ms * 1e-3)),
            ("Relay: pool, per block held", size(n * proof)),
            ("Merging every payment once: cores",
             plain(rate * (receive_ms + merge_ms) * 1e-3 + stamps * closing / BLOCK_S)),
            ("Evidence files, per epoch", size(files)),
            ("Evidence files, per year", size(files_s * YEAR_S)),
            ("Wallet: stream and evidence files, per day", size((rate * STREAM + files_s) * DAY_S)),
            ("Wallet: bodies and evidence files, per day", size((rate * BODY + files_s) * DAY_S)),
            ("Wallet: scanning a year, core-hours",
             "%s-%s" % tuple(plain(x) for x in (rate * YEAR_S * s * 1e-3 / 3600 for s in scan))),
            ("Wallet: cores to keep up", "%s-%s" % tuple(plain(rate * s * 1e-3) for s in scan)),
            ("A new validator's download", size(join * MUTABLE + LIFE * block)),
            ("The same from the whole stream", size(join * STREAM + LIFE * block)),
        ]
        for name, cell in cells:
            rows.setdefault(name, []).append(cell)
    print("  %-46s%16s%16s%16s" % ("Transactions per second", "1", "100", "50,000"))
    for name, cells in rows.items():
        print("  %-46s%16s%16s%16s" % (name, *cells))


print(scenario.machine)
print("Scanning a cell takes %.2f ms, or %.2f ms without IFMA" % tuple(scan))
upload = max(scenario.find(r"(\d+) B in the mempool"))
check = chain["unslim"] + chain["decide"] + chain["admit"]
both = chain["aggregator: pool test + Merge, a payment"]
print("A payment with its proof has %d B; checking it takes %.0f ms, and %.0f ms with the merge\n"
      % (upload, check, both))
totals(upload, check, both - check)
