#!/usr/bin/env python3
"""As shadow.py, and also writes NistP/Small/Aeneas/Extra/Shadow.lean for the writers of public.rs.  Not trusted."""
import os
whole = open(os.path.dirname(__file__) + '/shadow.py').read()
exec(whole)
old, head = list(order), open('NistP/Small/Aeneas/Writers/Shadow.lean').read().split('\nunseal ')[0].replace('Writers.Tactic', 'Writers.Shadow').replace('shadow.py', 'shadow_extra.py')
visit('curve.public.Program.write_extra')
order, before = order[len(old):], pure
bound['curve.public.Program.all_zero_loop'] = 'n + 1'
exec(whole[whole.index('out, pure = '):whole.index("open('NistP/Small/Aeneas/Writers/Shadow.lean'")].replace("n.endswith('ONCE_PLACE')", "n.endswith(('PLACE', 'LIFTED', 'SHARED'))"))
open('NistP/Small/Aeneas/Extra/Shadow.lean', 'w').write(head + '\nunseal ' + ' '.join('fastp.' + n for n in before + pure) + '''
attribute [local irreducible] M
macro_rules | `(tactic| same) => `(tactic| (simp only [fastp.curve.public.LIFTED, fastp.curve.public.SHARED, fastp.curve.public.Program.write_heads.PLACE, abs_make, List.map_cons, List.map_nil]; rfl))

''' + '\n\n'.join(out) + '\n\nend NistP.Small.Aeneas.Shadow\n')
