#!/usr/bin/env python3
"""lean_data.py NAME FILE [signature]: prints an exported circuit as the Lean data that KernelRun/Lookup.lean reads, in the namespace KernelRun.NAME.

The rows, columns and parameters are the file's. The lookup table is advice. It is for tableK, or for the table of the signature check's own checker."""
import collections, struct, sys

name, path = sys.argv[1:3]
data = open(path, 'rb').read()
words = iter(struct.unpack(f'<{len(data) // 8}Q', data))
word = lambda: next(words)
counted = lambda f: [f() for _ in range(word())]
form = lambda: counted(lambda: (word(), word() | word() << 64 | word() << 128))
o, zb, cap, params = word(), word(), word(), counted(word)
mul, lin, dot = counted(lambda: [form(), form(), form()]), counted(form), counted(lambda: [form() for _ in range(17)])
order, fresh, marks = counted(word), counted(word), counted(word)

# the table
part = lambda l, k: [(c, a >> 64 * k & (1 << 64) - 1) for c, a in l]
def norm(l):
    s = collections.defaultdict(int)
    for c, a in l: s[c] ^= a
    return tuple((c, a) for c, a in sorted(s.items()) if a)
def norm_row(r): return tuple(p for p in ((norm(a), norm(b)) for a, b in r[0]) if p[0] and p[1]), norm(r[1])
splits = lambda r: all(part(a, 0) == a for a, _ in r[0])
split = lambda r: [([(a, part(b, k)) for a, b in r[0]], part(r[1], k)) for k in range(3)] if splits(r) else [r]
products = [(list(zip(r[:-1:2], r[1::2])), r[-1]) for r in mul + dot]
table = [s for r in [([], [])] + products + [([], l) for l in lin] for s in split(r)]
if sys.argv[3:]:
    nh, na = order[:2]
    tau = lambda l: [(c if 256 <= c and c // 256 <= nh and c % 256 < 188 else c + 256 * nh if 256 <= c and c // 256 <= na and c % 256 >= 188 else c + 2**24, a) for c, a in l]
    table = [([(tau(a), tau(b)) for a, b in r[0]], tau(r[1])) for r in [([], [])] + products + [([], l) for l in lin]]
place = {}
for i, r in enumerate(table): place.setdefault(norm_row(r), i)

# a perfect hash: each bucket, the largest first, gets the least displacement that finds free slots
def mix(l, s):
    for c, a in reversed(l): s = (s * 1000003 + c + 2**20 * sum(m * (a >> 64 * k & (1 << 64) - 1) for k, m in enumerate((1, 3, 7)))) % (2**61 - 1)
    return s
def tag(r):
    s = mix(r[1], 1)
    for a, b in reversed(r[0]): s = mix(a, mix(b, s) + 1)
    return s
n, m = len(place) // 4 + 1, len(place) * 9 // 8 | 1
buckets = collections.defaultdict(list)
for r, i in place.items(): h = tag(r); buckets[h % n].append((h, i))
def fill():
    D, I = [0] * n, [None] * m
    for b, l in sorted(buckets.items(), key=lambda x: (-len(x[1]), x[0])):
        slots = lambda d: [(h // n + d * (h // 2**31 + 1)) % m for h, _ in l]
        D[b] = next((d for d in range(2**14) if len(set(s := slots(d))) == len(l) and all(I[x] is None for x in s)), None)
        if D[b] is None: return None
        for x, (_, i) in zip(slots(D[b]), l): I[x] = i
    return D, I
while not (filled := fill()): m += 2
D, I = filled

forms = [l for r in mul + dot for l in r] + lin
coefs = [a for a, _ in sorted(collections.Counter(a for l in forms for _, a in l).items(), key=lambda x: (-x[1], x[0]))]
index = {a: i for i, a in enumerate(coefs)}
assert len(coefs) < 2**12 and all(c < 2**28 for l in forms for c, _ in l) and len(table) < 2**20
pack = lambda l, bits: sum(x << bits * i for i, x in enumerate(l))
code = lambda l: hex(pack([c | index[a] << 28 for c, a in l] + [1], 40))
def runs(l):
    r, least = [], min(l)
    for c in l:
        if r and sum(r[-1]) == c - least: r[-1][1] += 1
        else: r.append([c - least, 1])
    return tuple(map(tuple, r))
# the columns, cut where copies of the signature check begin and end, so that equal copies are written once
cuts = sorted({0, len(fresh)} | {i + k for i in order[3::11] for k in (0, order[2])} if path.endswith('.kept') else {0, len(fresh)})
pieces = [(min(fresh[a:b]), runs(fresh[a:b])) for a, b in zip(cuts, cuts[1:])]
shapes = list(dict.fromkeys(r for _, r in pieces))

def table_of(what, kind, items, size=200):
    "A list in parts, which Lean elaborates one at a time."
    parts = [items[i:i + size] for i in range(0, len(items), size)]
    for i, p in enumerate(parts): print(f'def {what}{i} : List ({kind}) := [' + ',\n  '.join(p) + ']')
    print(f'def {what} : List ({kind}) := ' + ' ++ ('.join(f'{what}{i}' for i in range(len(parts))) + ')' * (len(parts) - 1) + '[]' * (not parts))
print(f'import KernelRun.Lookup\n/-! Written by code/systems/cell-design/circuit-checks/lean_data.py from an exported circuit. -/\nnamespace KernelRun.{name}')
print(f'def one := {o}\ndef first := {zb}\ndef blocks := {cap}\ndef params : List Nat := {params[:200]}\ndef marks : List Nat := {marks}')
if path.endswith('.kept'): print(f'def order : List Nat := {order}')
table_of('coefs', 'Nat', [hex(a) for a in coefs])
table_of('mul', 'Nat × Nat × Nat', ['(' + ', '.join(map(code, r)) + ')' for r in mul])
table_of('lin', 'Nat', [code(l) for l in lin])
table_of('dot', 'List Nat', ['[' + ', '.join(map(code, r)) + ']' for r in dot], 50)
for i, r in enumerate(shapes): table_of(f'runs{i}_', 'Nat × Nat', [f'({a}, {k})' for a, k in r])
print('def rows := glue coefs mul lin dot\ndef fresh := columns [' + ', '.join(f'({a}, runs{shapes.index(r)}_)' for a, r in pieces) + ']')
print(f'noncomputable def place := find {n} {m}\n  {hex(pack(D, 20))}\n  {hex(pack([i or 0 for i in I], 20))}\nend KernelRun.{name}')
