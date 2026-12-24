#!/usr/bin/env python3
# Derived figures of notes/systems/recursive-lattice-authority.md, from the saved outputs of other folders.
import re
from pathlib import Path

CODE = Path(__file__).resolve().parent / '../..'


def read(path):
    return (CODE / path).read_text(encoding='utf8')


def seconds(million_cycles):
    "Device time at 64 MHz with a margin of 12%."
    return million_cycles * 1.12 / 64


print('device time in seconds: mean with fast flash, with slow flash, 99th percentile with fast flash')
hash_signer = read('signing/recursive-hash-signer/device_wallet.out')
mean = float(re.search(r'mean ([\d.]+)', hash_signer)[1])
slow = float(re.search(r'slow flash times [\d.]+ or ([\d.]+)', hash_signer)[1])
print(f'  hash signer: {seconds(mean):.1f} {seconds(mean * slow):.1f}')
device = read('signing/stock-mldsa-proof/device/run.out')
for checks in ["the hash signer's checks", 'all checks']:
    m = re.search(r'form X ML-DSA-87 ' + checks + r'.*?\| +([\d.]+) \(([\d.]+)\).*slow flash x([\d.]+)', device)
    mean, tail, slow = map(float, m.groups())
    print(f'  ML-DSA-87, form X, {checks}: {seconds(mean):.1f} {seconds(mean * slow):.1f} {seconds(tail):.1f}')

start = int(re.search(r'form X ML-DSA-87 serving a host that has just started: (\d+)', device)[1])
firmware = read('systems/recursive-design-specification/firmware.out')
base = int(re.search(r'serving a host that holds nothing (\d+)', firmware)[1])
print(f'serving a host that has just started, form X over the hash signer: {start / base:.2f}')

times = read('signing/stock-mldsa-proof/cycle/times.out').split('variant cube-root')[0]
for step in ['after approval', 'check mergeable', 'check block']:
    plain, _, x = map(float, re.findall(step + r': ([\d.]+)', times))
    print(f'{step}, form X over the hash signer: {x / plain:.2f}')

pairs = re.findall(r'([\d.]+) with \([\d.]+ times\), ([\d.]+) split', read('shared/ring-proofs/times.out'))
change = max(abs(float(split) / float(shared) - 1) for shared, split in pairs)
print(f'split fold against shared fold, largest change in time over {len(pairs)} steps: {100 * change:.1f}%')

for d in (40, 60):
    print(f'repeated indices, log2 of D^2 2^-120 at D = 2^{d}: {2 * d - 120}')
