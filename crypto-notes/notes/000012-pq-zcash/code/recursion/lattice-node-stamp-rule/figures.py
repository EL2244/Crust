"""Figures of the stamp rule: canonical ranks, the bound of Theorem 1, the floor of Proposition 5(iii), and the rule's cost in the prototype."""
import re
from math import log2
from pathlib import Path

PROTOTYPE = Path(__file__).resolve().parent / '../../systems/lattice-node-design'
can = lambda slot, size: 16 * (2**13 * slot + size)
top = lambda s_max: (s_max + 1) * 2**17 + 48

print('five roots in slot 1:', can(1, 5), '; ten roots:', can(1, 10), '; five roots in slot 2:', can(2, 5))

# (m, c) for each stratum below STAMP, and the four chains under it
strata = dict(ACTS=(0, 64), NOTE=(2**20, 4), SEG=(2**20, 4), PAIR=(0, 4), TREE=(32, 4), PCL=(32, 2**13), STRETCH=(2**16, 4),
              closed_PART=(255, 64), open_PART=(86, 4), OK=(68, 4), new_OK=(0, 4), KEC=(0, 4), other=(0, 4))
chains = ['ACTS NOTE SEG PAIR TREE PCL', 'ACTS NOTE SEG PAIR TREE other', 'ACTS STRETCH other', 'closed_PART open_PART OK new_OK KEC other']
weight = lambda chain: sum((strata[s][0] + 1) * (strata[s][1] + 1) for s in chain.split())
for chain in chains:
    print('chain below STAMP:', chain, weight(chain))
for name, step in ('eighths', 8), ('blocks', 1):
    for G in 128, 144:
        t = top(G // step)
        D = 2 * (t + 2 + max(map(weight, chains)))
        assert D == 2 * (t + 67 + 10 * (2**20 + 1) + 170 + 33 * (2**13 + 1)) and t - can(G // step, 8191) == 64
        print(f'slots count {name}, G = {G}: TOP = {t:,}, D = {D:,} = 2^{log2(D):.2f}')
for anchors in 16, 128:
    print(f'floor of Proposition 5(iii) at n = 8,191 with {anchors} anchors: 2^{log2(anchors * (8191 // 5 - 1)):.1f}')


def sizes(name):
    text = (PROTOTYPE / name).read_text()
    steps = re.findall(r'step +(\d+) perms +(\d+) wires +(\d+) rows +(\d+) groups \d+ bits (\d+)', text)
    return int(re.search(r'caps: wires \d+ rows (\d+)', text)[1]), [list(map(int, s[1:])) for s in steps]


(_, off), (room, on) = sizes('end_to_end.out'), sizes('end_to_end_stamp.out')
assert len(off) == len(on) > 0
perms, wires, rows, bits = zip(*[[b - a for a, b in zip(x, y)] for x, y in zip(off, on)])
print(f'added: {sum(rows)} constraints and {sum(wires)} wires in {sum(r > 0 for r in rows)} of {len(rows)} steps, {sum(perms)} hash calls')
print(f'most in one step: {max(rows)} constraints of {room:,}')
n64, n16 = map(int, re.search(r'NR64 = (\d+),\s+NR16 = (\d+)', (PROTOTYPE / 'node/step_table.h').read_text()).groups())
print(f'most in one step: {max(bits)} range-checked bits of {n64} x 64 + {n16} x 16 = {64 * n64 + 16 * n16:,}')
