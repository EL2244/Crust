"""Writes row_entries.h: the level lists of protocol R, with p and the bits at zeta from rounds.py, which also certifies each entry's error."""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here + '/../../short-proofs/flat-block-proof')
import levels, rounds
out = ['// row_entries.h: written by make_row_entries.py.', '#pragma once', '#include "opening.h"', 'namespace block {',
       '/// An entry for this many places and slots, at this coding time in seconds; mean is the computed size of the opening in bytes.',
       'struct RowEntry { u32 places, slots; double seconds; u32 mean; Entry entry; };', 'inline const std::vector<RowEntry> ROW_ENTRIES = {']
for lam, places, slots, seconds, k0, S, _ in levels.shapes():
    B, T, bits, _ = levels.count(lam, k0, S)
    assert bits >= lam
    x = rounds.last(lam, *S[-1])
    lv = [list(s) for s in S[:-1]] + [list(S[-1]) + [x['p'], x['gz']]]
    out.append('  {%d, %d, %g, %d, {ONE_ROW, %d, 4, 10, %d, 1, {%s}}},' % (places, slots, seconds, B, lam, k0 >> 9, ', '.join('{%s}' % ', '.join(map(str, s)) for s in lv)))
out += ['};', '/// The smallest entry for these places that holds the slots, at the given coding time if it is not 0.',
        'inline const RowEntry* rowEntry(u32 places, u32 slots, double seconds = 0) {',
        '  const RowEntry* r = nullptr;',
        '  for (auto& e : ROW_ENTRIES) if (e.places == places && e.slots >= slots && (!seconds || e.seconds == seconds) && (!r || e.slots < r->slots)) r = &e;',
        '  return r;', '}', '}']
open(here + '/row_entries.h', 'w').write('\n'.join(out) + '\n')
