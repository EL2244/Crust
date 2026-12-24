# the two-leaf proof of a repeat (an item and an earlier stored item with its value), over the blocks of block_rules.py:
# as defined, with the range left out of the item, and with probe-only items left out of the item tree
import itertools
from block_rules import blocks

forms = {
    'as defined': lambda x, z: x[1] <= z <= x[2],
    'no range in the item': lambda x, z: True,
    'stored items only': lambda x, z: x[3] < 3 and x[1] <= z <= x[2],
}
one = [((x0, y0), (x1, 0), u) for x0 in range(2) for y0 in range(2) for x1 in range(2) for u in range(2)]
tri = list(itertools.combinations_with_replacement(one, 3))[::170]
conv = dict.fromkeys(forms, 0)
miss = dict.fromkeys(forms, 0)
n = nv = nr = 0
for ids in tri:
    for tb in (0, 1):
        seen = set()
        fr = [((), 0)]
        while fr:
            s = fr.pop()
            if s in seen:
                continue
            seen.add(s)
            st, e = s
            if e < 1:
                fr.append((st, e + 1))
            if len(st) >= 4:
                continue
            for valid, _, rep, B, ns in blocks(ids, st, e, None, tb, 3 if (not st and e == 0) else 2, 1):
                n += 1
                nv += valid
                nr += rep
                for k, f in forms.items():
                    p = any(j == x[0] and f(x, z) for x in B for (z, j, _) in st)
                    conv[k] += valid and p
                    miss[k] += rep and not p
                if valid:
                    fr.append((ns, e))
print('configurations', 2 * len(tri), 'blocks', n, 'valid', nv, 'with a repeat', nr)
for k in forms:
    print(k, ': valid blocks convicted', conv[k], '; repeats missed', miss[k])
