#!/usr/bin/env python3
"""elements.py PACKAGE (relative to this directory), after driver.py: writes calls_elements.go, elements.jobs and ElementsScans.lean for the sizes of the secret tables.  Not trusted."""
import os, re, sys
os.chdir(os.path.dirname(os.path.realpath(__file__)))
L = {'384': 6, '521': 9}
sizes = lambda kind: sorted({(c, 2 ** ((m + 1) * int(t) // int(n) - m * int(t) // int(n) - 1))
    for c, t, n in re.findall(r'^var %s(\d\d\d)\w+ = shape{columns: \d+, teeth: (\d+), count: (\d+)' % kind, open('driver.go').read(), re.M) for m in range(int(n))})
go = '// Written by elements.py. Do not edit.\n\npackage fastp\n\n'
jobs = open('elements.jobs.txt').read()
lean = ('-- Written by elements.py. Do not edit.\nimport NistP.GoSmall.Words.ElementsMain\nimport NistP.GoSmall.Words.PlanesSound\nset_option Elab.async false\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
        'namespace NistP.GoSmall.Words.Elements\nopen Isa\nvariable {arm : Bool}\n')
for c, l in L.items():
    for s in 1, 4:
        go += f'func put{c}_{s}(x *element{c}, t *[{s * (l - 1) + 1}]uint64) {{ x.put(t[:], {s}) }}\n'
        jobs += f'put{c}_{s} put{c}_{s} i x\n'
for c, n in sizes('secret'):
    k = (n + 3) // 4 * 4 * L[c]
    go += f'func scan{c}_{n}(z *element{c}, t *[{k}]uint64, index uint64) {{ z.scan(t[:], index) }}\n'
    jobs += f'scan{c}_{n} scan{c}_{n} o i w\n'
    lean += (f'\n/-- STATUS: `element{c}.scan` gives the entry out of {n}. -/\ntheorem scan{c}_{n}_acts : Acts (textOn arm) job.scan{c}_{n}.sum (Scans {L[c]} {n}) :=\n'
             f'  Acts.of checkedOn job.scan{c}_{n}.mem fun F hF _ _ _ e ht hi => by\n    rw [hF _ code.scan{c}_{n} rfl, e]\n    exact scans_sound (g := code.scan{c}_{n}) (place := fun i j => i / 4 * 4 * {L[c]} + 4 * j + i % 4) (column := fun a => a % {4 * L[c]} / 4) (by kernel_decide) F ht hi fun _ _ => by omega\n')
for c, n in [(c, 4) for c in L] + sizes('public'):      # 4: the head of a comb
    go += f'func pick{c}_{n}(x, n *element{c}, t *[{2 * L[c] * n}]uint64, digit uint64) {{ x.pick(n, t[:], uint16(digit)) }}\n'
    jobs += f'pick{c}_{n} pick{c}_{n} fault o o i w\n'
    lean += (f'\n/-- STATUS: `element{c}.pick` gives the entry out of {n}, with the sign of the digit. -/\n'
             f'theorem pick{c}_{n}_acts : ActsOn (textOn arm) job.pick{c}_{n}.sum (Digit {L[c]} {n}) (Picks {L[c]} {n} Negates{c}) :=\n'
             f'  ActsOn.of checkedOn job.pick{c}_{n}.mem fun F hF x hx => by\n'
             f'    have := picks_sound (g := code.pick{c}_{n}) (id := code.negate{c}.id) (t := .nil) (by kernel_decide) F hx\n      fun y => by rw [hF _ code.negate{c} rfl]; exact List.length_map ..\n'
             f'    refine ⟨fun g e => by cases e; rw [hF _ code.pick{c}_{n}_fault rfl]; exact noFault_sound (first := 2 * {L[c]} * {n}) (k := 1) (most := 2 * {n} - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,\n      fun _ => ⟨_, (hF _ code.pick{c}_{n} rfl x).trans this, ?_⟩⟩\n'
             f'    simp only [decide_eq_true_eq]; rw [hF _ code.negate{c} rfl]; exact negate{c}_eval F _\n')
open('calls_elements.go', 'w').write(go)
open('elements.jobs', 'w').write(jobs)
for kind, more in ('secret', []), ('public', [4]): lean += f'\ndef {kind}Sizes : String → List Nat' + ''.join(f' | "{c}" => {more + [n for b, n in sizes(kind) if b == c]}' for c in L) + ' | _ => []\n'
open('ElementsScans.lean', 'w').write(lean + '\nend NistP.GoSmall.Words.Elements\n')
