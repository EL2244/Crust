"""Prints the 19 formats, with the least advice L and u, as the Lean file FormatTable.lean."""
import contextlib
import io
import re

from formats import FORMATS, Z
from shape import levels

with contextlib.redirect_stdout(io.StringIO()):
    from advice import sampled

print('/-! The 19 formats of the seal. Printed by code/recursion/masked-wallet-aggregation/lean_table.py. -/')
print('namespace MaskedSeal')
print("/-- folds R, variables ν, samples, k, points t, N, grinding bits g' and g, r₀; then the advice a (or A), j, D, L, u -/")
print('structure Level where')
print('  (R nv np k t N gq gf r a j D L u : Nat)')
print("/-- slots; bits of p' less 5; level 0, level 1, further sampled levels, last level -/")
print('structure Format where')
print('  (n hb : Nat) (top next : Level) (mid : List Level) (last : Level)')
print('/-- committed positions of a slot -/')
print('def positions : Nat := %d' % Z)
rows = []
for n, low_bits, _ in FORMATS:
    out = []
    for l, v in enumerate(levels(n)):
        L, u = (0, 0) if v['last'] else map(int, re.match(r'L (\d+) u (\d+)', sampled(v, l == 0)[1]).groups())
        fields = [v[x] for x in 'R nu samples k t N g_points g'.split()] + [max(v['r0'], 0), v['a'], v['j'], v['D'], L, u]
        out.append('⟨%s⟩' % ', '.join(map(str, fields)))
    rows.append('  ⟨%d, %d, %s,\n    %s,\n    [%s],\n    %s⟩' % (n, low_bits, out[0], out[1], ', '.join(out[2:-1]), out[-1]))
print('def formats : List Format := [\n%s]' % ',\n'.join(rows))
print('end MaskedSeal')
