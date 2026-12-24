"""Draws schedules from code/c/plans.h as a grid, a column for each call of Keccak and a row for each state: python3 plans.py"""
import os
import re

os.chdir(os.path.dirname(os.path.abspath(__file__)))
text = open('../code/c/plans.h').read()
COLOUR = {'G': 'g', 'H': 'h', 'J': 'j', 'A': 'a', 'N': 'n'}


def calls(name):
    """For each call what each state computes, or None if it is idle."""
    body = re.search(rf'#define {name} \\\n((?:.*\\\n)*.*)', text)[1]
    slots, out = {}, []
    for op, args in re.findall(r'\b(SEED|CLEAR|RUN|CHAIN1)\(((?:[^()]|\([^()]*\))*)\)', body):
        a = [x.strip() for x in re.split(r',(?![^(]*\))', args)]
        if op == 'SEED':
            job, blocks = {'RHO': ('A', 3), 'SIGMA': ('N', 1)}.get(a[2], ('G', 1))
            slots.update({i: [job, blocks] for i in range(8) if int(a[1], 0) >> i & 1})
        elif op != 'CLEAR':
            width, count, inputs = (int(a[0]), int(a[2]), a[4:6]) if op == 'RUN' else (1, int(a[1]), a[2:3])
            for _ in range(count):
                column = [None] * width
                for i in range(width):
                    if i < len(inputs) and inputs[i] != 'ZEROS':
                        column[i] = inputs[i][0]
                    elif slots.get(i, [0, 0])[1]:
                        column[i], slots[i][1] = slots[i][0], slots[i][1] - 1
                out.append(column)
    return out


def grid(x, y, title, columns):
    s = [f'<text x="{x}" y="{y}" class="t">{title}</text>']
    for c, column in enumerate(columns):
        for r, job in enumerate(column):
            s.append(f'<rect x="{x + 20 * c}" y="{y + 10 + 16 * r}" width="18" height="14" rx="2" class="{COLOUR.get(job, "o")}"/>')
    return s


STYLE = """text{font:12px sans-serif;fill:#333}.t{font-weight:600}.o{fill:none;stroke:#bbb;stroke-dasharray:2 2}
.a{fill:#56b4e9}.n{fill:#009e73}.h{fill:#d55e00}.j{fill:#cc79a7}.g{fill:#e69f00}
@media(prefers-color-scheme:dark){text{fill:#ddd}.o{stroke:#666}}"""
parts, x = [], 10
for name, title in (('keygen', 'key generation'), ('encaps', 'encapsulation'), ('decaps', 'decapsulation')):
    columns = calls(f'PLAN_avx512_kem3_{name}')
    work = sum(job is not None for c in columns for job in c)
    parts += grid(x, 18, f'{title}: {work} in {len(columns)}', columns)
    x += 20 * len(columns) + 26
for i, (c, word) in enumerate((('a', 'matrix'), ('n', 'noise'), ('h', 'H(ek)'), ('j', 'J(z, c)'), ('g', 'G'), ('o', 'idle'))):
    parts += [f'<rect x="{10 + 90 * i}" y="172" width="18" height="14" rx="2" class="{c}"/>', f'<text x="{34 + 90 * i}" y="183">{word}</text>']
open('plans.svg', 'w').write(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {x - 16} 196" width="{x - 16}" height="196">'
                             f'<style>{STYLE}</style>' + ''.join(parts) + '</svg>\n')
