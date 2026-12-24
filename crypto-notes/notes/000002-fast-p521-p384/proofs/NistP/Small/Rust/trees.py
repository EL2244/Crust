"""The atoms and expected trees for a call: those of ../Text, or for calls that only the crate's theorems have a module here, in the form that Text/gen.py writes.  Not trusted."""
import os, re
here = os.path.dirname(os.path.realpath(__file__))
def home(put, kind, c, a, n):
    """The namespace below Text, and the module."""
    name = kind + c + f'x{n}' * (a in (3, 4)); part = name + str(n // 12) * (kind == 'Apart' and a == 2)
    if f'theorem trees{a}_{n} ' in open(f'{here}/../Text/{part}.lean').read(): return name, 'Text.' + part
    t, new = open(f'{here}/../Text/{kind}{c}x32.lean').read(), f'{kind}{c}y{a}x{n}'
    K = re.search(r'treeFor atoms (\(.*?\))', t)[1]
    t = t[:t.index('found late')].replace(f'{kind}{c}x32', new).replace('[(3, 32), (4, 32)]', f'[({a}, {n})]') + f'found late{a}_{n} : BT := treeFor atoms {K} {a} {n} false\n' + (
        f'theorem trees{a}_{n} : Trees {K} atoms {a} {n} fine late{a}_{n} late{a}_{n} := .public (by decide) fine_eq (by kernel_decide)\n' if a in (3, 4) else
        f'found early{a}_{n} : BT := treeFor atoms {K} {a} {n} true\ntheorem trees{a}_{n} : Trees {K} atoms {a} {n} fine early{a}_{n} late{a}_{n} := ⟨fine_eq, by kernel_decide, by kernel_decide⟩\n')
    put(f'{here}/{new}.lean', t + f'\nend NistP.Small.Text.{new}\n')
    return new, 'Rust.' + new
