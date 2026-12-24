#!/usr/bin/env python3
# Reads bench.out: ranges over the runs, verifiers that fit in one proof, what upper merges add to the number of first merges, memory traffic.
import re
from statistics import median
runs = {}
for run in open('bench.out').read().split('\n== ')[1:]: runs.setdefault(run.split()[0], []).append(run)
def col(name, pattern): return [float(m[1]) for run in runs[name] for m in re.finditer(pattern, run, re.M)]
def span(v, f='.0f'): return f'{min(v):{f}} to {max(v):{f}}'
first, tree = {}, {}
for name in runs:
    k = 64 if name == 'wide' else int(name[6:])
    first[name] = median(col(name, r'^first merge: .*prove median (\d+)')) / k
    line = f'{name}: first merge {first[name]:.1f} ms per wallet proof, fastest {min(col(name, r"^first merge: .*least (\d+)")):.0f} ms, memory {max(col(name, r"memory ([\d.]+)")):.2f} GB'
    if 'upper merge' in runs[name][0]:
        mean = col(name, r'merged \| mean ([\d.]+)'); tree[name] = median(mean)
        line += f'; fastest upper merge {min(col(name, r"^upper merge: .*least (\d+)")):.0f} ms; tree {span(mean, ".1f")} ms per payment, with the final proof {span(col(name, r"in all ([\d.]+)"), ".1f")}'
    print(line + f'; checking a merge proof {span(col(name, r"^(?:first|upper) merge: .*check ([\d.]+)"))} ms; closing steps {span(col(name, r"final proof \| ([\d.]+) s"), ".2f")} s')
print('wide first merge, fastest parts: ' + ', '.join(f'{p} {min(col("wide", re.escape(p) + r" median \d+ ms, least (\d+)")):.0f} ms' for p in ('witness', 'level-0 commitment', 'skip round (W2, W3)')))
for name, t in ('first merge', first), ('tree', tree): print(f'{name}, against wide: ' + ', '.join(f'{k} {v / t["wide"]:.1f} times' for k, v in t.items() if k != 'wide'))
print(f'wide tree: {1e3 * tree["wide"] / col("wide", r"^wallet proof: .*verifier: calls (\d+)")[0]:.1f} microseconds per call of the wallet verifier')

def fit(name, room, calls):
    k = room // calls
    print(f'{name}: {room} calls, {calls} per verifier, room for {k}' + ''.join(f'; arity {a} adds 1/{a - 1}' for a in sorted({1 << (k.bit_length() - 1), k}) if a > 2))
for name in tree:  # a verifier with its header and its share of the fold
    m = re.search(r'^upper merge: .* calls (\d+) of (\d+)', runs[name][0], re.M); fit(name, int(m[2]), -(-int(m[1]) // 8))
for name, calls in re.findall(r'^([^\n]*): nu 17 .*?calls (\d+) bytes', open('../../recursion/verifier-trace-batch-prover/certificates.out').read(), re.M | re.S): fit('batch prover, ' + name, 2 ** 17, int(calls))

# the trace has 100 rows of two words a block
trace, code, wit = 100352 * 200 * 8, (323 << 10) * 100 * 8, 100352 * 34 * 8
commit = trace + code + 2 * code  # read the trace, write the top layers, then read and rewrite each stratum
rest = 2 * wit + trace + 3 * trace + trace * 36 // 100  # witness out and in, trace written, read by W2, W4 and the row fold, and its glue rows once more
print(f'wide merge: trace {trace / 1e9:.2f} GB, codeword {code / 1e9:.2f} GB; traffic {commit / 1e9:.1f} GB for the commitment, {(commit + rest) / 1e9:.1f} GB with the other passes over the trace')
