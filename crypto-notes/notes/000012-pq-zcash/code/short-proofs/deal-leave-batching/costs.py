#!/usr/bin/env python3
# Servers' time with a wrap, against separate proofs merged by the wide prover, and the uplink at which a deal pays for
# the wallet. Reads bench.out here and in ../wide-aggregation-level.
import os, re, statistics

here = os.path.dirname(os.path.abspath(__file__))
text = open(here + '/bench.out').read()
wide = open(here + '/../wide-aggregation-level/bench.out').read().split('== narrow')[0]
calls = int(re.search(r'wallet proof:.*?its verifier: calls (\d+)', wide)[1])
ms = statistics.median(map(float, re.findall(r'payments merged \| mean ([\d.]+) ms per payment', wide)))
unit = ms / calls
print(f'wide prover: {ms} ms for a verifier of {calls} calls, {1e3 * unit:.1f} us per call')
deals = [
    dict(zip('m B k one bytes calls up witness wallet answer direct tcp verify'.split(), x))
    for x in re.findall(
        r'm (\d+) B (\d+) k (\d+)( one-trip)?: proof \d+ bytes \((\d+).*?calls \(([\d.]+)\), upload (\d+).*\n.*witness ([\d.]+) wallet ([\d.]+) .*answer ([\d.]+)\) servers ([\d.]+).*TCP ([\d.]+) verify ([\d.]+)',
        text,
    )
]
sep = [
    tuple(map(float, x))
    for x in re.findall(r' n (\d+) ok true prove mean (\d+) .*verify ([\d.]+) ms bytes (\d+) .*hash: (\d+)', text)
]
print('separate proofs: calls, wallet ms, kB, check ms, verifier calls, merge ms')
for n, t, v, b, c in sep:
    print(f'  {n:.0f} {t:.0f} {b / 1e3:.0f} {v:.1f} {c:.0f} {c * unit:.1f}')
print(
    'deals: m B k, wallet ms with its witness, upload kB, servers ms in one process and over TCP, wrap ms at one and two times the unit, total ms, and the verifier calls of a separate proof that costs as much to merge'
)
for d in deals:
    d = {k: float(v) if k != 'one' else v for k, v in d.items()}
    w = d['calls'] * unit
    wal = d['witness'] + d['wallet'] + d['answer']
    print(
        f"  {d['m']:.0f} {d['B']:.0f} {d['k']:.0f}{d['one']}: {wal:.1f} {d['up'] / 1e3:.0f} | {d['direct']:.1f} {d['tcp']:.1f} | {w:.1f} {2 * w:.1f} | {d['tcp'] + w:.1f} {d['tcp'] + 2 * w:.1f} | {(d['tcp'] + w) / unit:.0f} {(d['tcp'] + 2 * w) / unit:.0f}"
    )
    near = []
    for n, t, v, b, c in sep:
        if d['m'] <= n < 1.2 * d['m']:
            near.append(c * unit)
            print(
                f"    against {n:.0f} calls in {t:.0f} ms, {b / 1e3:.0f} kB: wallet {t / wal:.0f} times faster, even at {8 * (d['up'] - b) / (t - wal) / 1e3:.0f} Mbit/s; at 20 Mbit/s uploads take {8 * d['up'] / 2e7:.2f} and {8 * b / 2e7:.2f} s"
            )
    print(
        f"    servers' time over the aggregator's, low ends and high ends: {(d['tcp'] + w) / min(near):.2f} {(d['tcp'] + 2 * w) / max(near):.2f}"
    )
print(
    "two servers, full batches: lanes m, calls of the separate proof, and the servers' time over the aggregator's at low ends, high ends, low price against fast proofs, and high price against short proofs"
)
for m, B, n in ((64, 1024, 75), (128, 512, 75), (128, 512, 135), (256, 512, 135), (256, 512, 263)):
    d = next(d for d in deals if (d['m'], d['B'], d['k'], d['one']) == (str(m), str(B), '2', ''))
    lo, hi = (float(d['tcp']) + j * float(d['calls']) * unit for j in (1, 2))
    short, fast = sorted(c * unit for x, t, v, b, c in sep if x == n)
    print(f'  {m} {n}: {lo / short:.2f} {hi / fast:.2f} {lo / fast:.2f} {hi / short:.2f}')
merged = int(re.search(r'upper merge:.*?(\d+) B;', wide)[1])
print(f'an aggregate of 512 separate proofs: {merged} bytes, {merged / 512:.0f} per statement')
