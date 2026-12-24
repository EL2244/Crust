# sets.py (run by calls.py): the modules on the calls of a curve that has routines, for each word CHOICE and each value of the bits of PACE that the routines read.
import re, subprocess, tempfile
code = os.path.abspath(os.environ.get('CODE', '../../../../code/small'))
rows = {i: (n, k, form, int(s)) for i, (n, k, form, s) in enumerate(re.findall(r'R\((\d\w+), \d+, (\w+), (\w+), (\d+)\)', open(code + '/c/routines.h').read()), 1)}
t = tempfile.mkdtemp()
open(t + '/s.c', 'w').write('#include "curve.c"\n#include <stdio.h>\nint main(void) { for (unsigned u = 65536; u < 131072; u++) for (int b = 384; b < 600; b += 137) if (!(u & ~0x127e3u & ~256u) && u & 2) {\n'
    '  int f = choose(b, u); printf("%d %u %llu\\n", f, u, (unsigned long long)choice(choose_set(f, u), b)); } }\n')
sets, names = {}, {2: 'mulx384', 3: 'mulx521', 4: 'ifma384', 5: 'ifma521', 6: 'avx2384', 7: 'avx2521'}
cores = dict(l.split(None, 1) for l in open('cores.txt') if l[0] != '#')      # routine (:K0) module program sig layer bridge
mask = {c: int(re.search(r'(?s)Lifma%sroutine:.*?kmovw %%k0, %%eax\n\tandl \$(\d+)' % c, open(code + '/asm/machine_x86_64.S').read())[1]) for c in ('384', '521')}      # the bits of PACE that routines see
reads = lambda n: n.endswith('gnr') or n + ':0' in cores
for l in subprocess.run(f'cc -O1 -std=c99 -D_DEFAULT_SOURCE -Ic -Iasm -o {t}/s {t}/s.c $(ls c/*.c | grep -v curve.c) asm/*_x86_64.S && {t}/s', shell=True, cwd=code, check=True, capture_output=True, text=True).stdout.splitlines():
    f, u, w = map(int, l.split())
    if w >> 16 & 65535 or w >> 48 & 255: sets[names[f], w] = any(reads(rows[w >> k & 255][0]) for k in (16, 24) if w >> k & 255)
sets = [(f, w, v) for (f, w), paced in sorted(sets.items()) for v in ([v for v in (0, 1, 256, 257) if v & mask[f[-3:]] == v] if paced else [None])]
nest = lambda l, a, b: ''.join(a.format(x) for x in l[:-1]) + l[-1] + b * (len(l) - 1)
every = lambda one: '(Routine.each_all (by simp only [List.forall_mem_cons]; exact ⟨' + ''.join(x[1] + ', ' for x in one) + 'nofun⟩))' if one else 'rfl'
for f in sorted({x[0] for x in sets}):      # the runs that no set changes, where routines bring other values of PACE
    c, cap, X = f[-3:], f.capitalize(), fields[f]; R, F, D = {'384': 384, '521': 576}[c], f'(field "{f}")', 'Dumps.' + f
    says = f'{{env : Env}} (hl : Loaded env machine) : (∀ i ∈ {D}.numbers, ∀ v ∈ Routine.above i, Serves env machine sysV (call machine {F}) P{c} ({D}.paced v) (2 ^ {R} : ℕ) {X} i) ∧\n    ∀ v, v ∈ pacesOf 99 ∨ {D}.divides ∧ v ∈ Routine.higher 99 → Cleans env machine sysV (call machine {F} (wipeRun ({D}.paced v))) {str(f[0] == "i").lower()}'
    low = f'cleans_{f} hl v h'
    if f[0] != 'i': put('Higher' + cap, ['Routine.Serves', 'Served.Fields', 'Served.Wiped' + cap], f'theorem higher_{f} {says} :=\n  ⟨fun i hi v _ => Routine.unpaced rfl (serves_{f} hl 0 (by decide) i hi) v, fun v h => h.elim (fun h => {low}) fun h => absurd h.1 (by decide +kernel)⟩\n'); continue
    one = [planned(f'Higher{cap}n{n}', [f'X86.Parts.Found{cap}wide', 'Check.Routine'], '', f'(Routine.each [] Routine.higher 0 [{n}]).all (settledOk machine {F} {f}_le {f}_wide {D}) = true') for n in (3, 7, 8, 11)]
    lengths = list(range({'384': 49, '521': 67}[c]))
    many = [planned(f'Higher{cap}digest{n}', [f'X86.Parts.Found{cap}secret', 'Check.Routine'], '', f'(Routine.each [] Routine.higher 100 [{n}]).all (digestOk machine {F} {f}_le {f}_secret {D}) = true') for n in lengths]
    m1, digests = [m for x in many for m in x[0]], f'(show List.range ({D}.form.size + 1) = {lengths} by decide +kernel) ▸ {every(many)}'
    m3, idle = planned(f'Higher{cap}n15', [f'X86.Parts.Found{cap}wide', 'Routine.Serves'], '', f'(Routine.each [] Routine.above 0 [15]).all (settledOk machine {F} {f}_le {f}_wide {D}) = true')
    m2, clean = planned(f'Higher{cap}clean', ['Routine.Serves'], '', f'Routine.cleanAt machine {F} {D} true (Routine.higher 99) = true')
    put('Higher' + cap, [m for x in one for m in x[0]] + m1 + m2 + m3 + ['X86.Settled' + cap, 'Served.Wiped' + cap], f'/-- STATUS: what these runs leave depends only on what they are given, also at the values of PACE that routines bring. -/\ntheorem higher_left_{f} {{env : Env}} (hl : Loaded env machine) : ∀ i ∈ [3, 7, 8, 11], ∀ v ∈ Routine.higher i, Leaves env machine P{c} (2 ^ {R} : ℕ) {X} {F} ({D}.paced v) i :=\n'
        f'  Routine.leaves_at hl (wide_units_{f} hl) {D}_ok (by decide) {every(one)}\nomit [Routines] in\n'
        f'theorem higher_digests_{f} : (Routine.each [] Routine.higher 100 (List.range ({D}.form.size + 1))).all (digestOk machine {F} {f}_le {f}_secret {D}) = true := {digests}\n'
        f'/-- STATUS: and the runs for digests read them as numbers, in constant time. -/\ntheorem higher_read_{f} {{env : Env}} (hl : Loaded env machine) : ∀ n ∈ List.range ({D}.form.size + 1), ∀ v ∈ Routine.higher (100 + n), Digests env machine P{c} {X} {F} ({D}.paced v) n := fun _ hn _ hv =>\n'
        f'  let ⟨_, m, k⟩ := Routine.each_elim higher_digests_{f} hn hv; digestOk_sound hl (secret_units_{f} hl) k m\n'
        f'theorem higher_idle_{f} {{env : Env}} (hl : Loaded env machine) : ∀ i ∈ [15], ∀ v ∈ Routine.above i, Leaves env machine P{c} (2 ^ {R} : ℕ) {X} {F} ({D}.paced v) i :=\n  Routine.leaves_at hl (wide_units_{f} hl) {D}_ok (by decide) ({idle})\n'
        f'theorem higher_{f} {says} :=\n  ⟨Routine.above_at (Routine.higher_at hl (secret_units_{f} hl) (higher_left_{f} hl) higher_digests_{f}) fun v hv => (higher_idle_{f} hl 15 (.head _) v hv).serves (by decide),\n    fun v h => h.elim (fun h => {low}) fun h => Routine.cleanAt_sound hl ({clean}) v h.2⟩\n')
lemmas = []
def held(name, imports, before, statement, *whole):      # planned% looks in the namespace of its theorem
    mods, proof = planned(name, imports, before, statement, *whole); lemmas.append(f'theorem {name}Holds : {statement} := {proof}\n'); return mods, name + 'Holds'
joined, stubs, listed, rooms = [], [], '', {}
for f, w, v in sets:
    c, cap, X = f[-3:], f.capitalize(), fields[f]; R, F, i, words = {'384': 384, '521': 576}[c], f'(field "{f}")', group(f), {'384': 6, '521': 9}[c]
    have = {k: w >> s & 255 for k, s in (('base', 16), ('times', 24), ('openBase', 48)) if w >> s & 255}
    if 'openBase' in have: have['openTimes'] = have['openBase'] + 1
    S = cap + 'By' + 'n'.join(map(str, have.values())) + f'a{w >> 56}' * bool(w >> 56) + (f'k{v}' if v is not None else ''); D, s, parts = f'{S}.dump', S + '.', f'Routine.parts{c}'
    secret, public = [0, 2] * ('base' in have) + [1] * ('times' in have), [16, 18] * ('times' in have or 'openBase' in have) + [15] * ('base' in have and 'times' in have or 'openBase' in have)
    text = f'namespace {S}\ndef dump : Dump := Dumps.{f}.chosen {w}\ndef paces : ℕ → List ℕ := Routine.pacesAt dump {mask[c] if v is not None else 0} {v or 0}\ndef one : List ℕ := {[0, 1, 2, 15, 18] if v is not None else [2] * (f[0] == 'i')}\n'
    for k, n in have.items():
        name, _, form, stack = rows[n]
        text += f'def {k} : Routine := {{ name := "Lfastp{name}", index := {n}, w := {words}, stack := {stack}, used := {(cores.get(name + f':{v}' * reads(name), '').split() + [stack] * 6)[5]}, point := {str(k.lower()[-5:] == "times").lower()}, pub := {str(k[0] == "o").lower()}, form := .{form.lower()}' + (f', paced := some {v}' if reads(name) else '') + \
            f', choice := some {w}' * (f[0] == 'i') + (', mx := none' if name == '521_times_adx' else ', lost := [3, 5, 13]') + ", kept := List.range' 21 11 ++ List.range' 160 128" * (f[0] != 'i' and k[0] != 'o') + ' }\n'
    runs = lambda l: f'({l}.flatMap fun i => (paces i).map fun v => (dump.paced v).run i)'
    text += ''.join(f'found {k}Handlers : List (ℕ × Contract) := {k}.handlers machine {F} {runs(secret)}\nfound {k}Wides : List (ℕ × List Place × Contract) := {k}.wides machine {F} {runs(public)}\n' for k in have) + \
        f'found belows : List (ℕ × Contract) := Routine.belowFound machine {F} {runs(secret)}\nfound bounds : List (ℕ × Contract) := Routine.boundFound machine {runs(public)}\nend {S}\n'
    put('Parts.Rows' + S, ['X86.Parts.Le' + cap, 'Routine.Parts'], text)
    lemmas.clear(); mods, proofs, tried = [], {}, f'#control below : {s}belows.all (Routine.belowOk machine {F})\n'
    for k in have:
        for kind, check in (('', f'{s}{k}Handlers.all ({s}{k}.handlerOk machine {F} {parts}) = true'), ('Wide', f'{s}{k}Wides.all ({s}{k}.wideOk machine {F} {parts}) = true')):
            more, proofs[k + kind] = held(f'Handlers{S}{k}{kind}', ['X86.Parts.Rows' + S], '', check); mods += more; tried += f'#control {k}{kind} : {check}\n'
    rs = nest([f'({f}_asks.map askReady ++ {ready[i]})', f'{s}belows.map (askReady ·.2)'] + [f'{s}{k}Handlers.map ({s}{k}.ready ·.2)' for k in have], '({} ++ ', ')')
    ws = nest([f'{f}_asks.map askReady', f'{s}bounds.map (Routine.boundReady ·.2)'] + [f'{s}{k}Wides.map {s}{k}.wideReady' for k in have], '({} ++ ', ')')
    first = lambda l: f'[(Routine.each [] {s}paces 0 {l}).map fun x => ({D}.paced (x.1.headD 0)).run x.2]'
    units, wide = f'unitsOf machine {F} params{c}.p params{c}.n {f} {rs} {s}units', f'wideUnits machine {F} params{c}.p params{c}.n {f} {ws} {s}wideList'
    put('Parts.Found' + S, ['X86.Parts.Rows' + S], f'found {s}units : Units := findUnits machine {F} {rs} {first(secret)}\nfound {s}done : Done := ({units}).getD (.start [])\n')
    put('Parts.Wide' + S, ['X86.Parts.Rows' + S, '..Kernel.For.Settle'], f'found {s}wideList : Wide Judge := widenAll machine (findUnits machine {F} {ws} {first(public)})\nfound {s}wide : Done := ({wide}).getD (.start [])\n')
    more, pu = held('Units' + S, ['X86.Parts.Found' + S], '', f'{units} = some {s}done', 5000000); mods += more
    more, pw = held(f'Units{S}wide', ['X86.Parts.Wide' + S], '', f'{wide} = some {s}wide', 5000000); mods += more
    checks = {}
    for kind, l, test, d, found in (('Secret', secret, 'caseOk', 'done', 'Found'), ('Leaves', public, 'settledOk', 'wide', 'Wide')):
        check = lambda n: f'(Routine.each {s}one {s}paces 0 [{n}]).all ({test} machine {F} {f}_le {s}{d} {D}) = true'
        one = [held(f'{kind}{S}n{n}', [f'X86.Parts.{found}{S}'], '', check(n)) for n in l]
        mods += [m for x in one for m in x[0]]; checks[kind] = every(one); tried += ''.join(f'#control {kind}{n} : {check(n)}\n' for n in l)
    if os.environ.get('TRY'): put('Parts.Try' + S, ['X86.Parts.Found' + S, 'X86.Parts.Wide' + S], tried)
    given = ' '.join(f'(h{k} : {s}{k}.Provided limbs{c} env machine)' for k in have)
    sound = f'({cap}.sound (by rw [Int.cast_pow, Nat.cast_pow]; rfl) (radix _).2)' if f[0] == 'a' else f'({cap}Arith.sound (radix _).2)'
    stands = ''.join(f'  have s{k} := st {s}{k} (by simp)\n' for k in have)
    gives = lambda k: f'fun _ => (s{k}.gives conv{c} (by decide +kernel)).whole (by decide +kernel)' if k in have else 'fun h => absurd h (by decide +kernel)'
    hr = nest([f'ready_{f} hl', f'below_ready hl (show {s}belows.all (belowOk machine {F}) by kernel_decide)'] + [f's{k}.ready hl conv{c} (by decide +kernel) ({proofs[k]})' for k in have], 'List.forall_mem_append.2 ⟨{}, ', '⟩')
    hw = nest([f'fun r h => ready_{f} hl r (List.mem_append_left _ h)', f'bound_ready hl (show {s}bounds.all (boundOk machine) by kernel_decide)'] + [f's{k}.wide hl conv{c} (by decide +kernel) ({proofs[k + "Wide"]})' for k in have], 'List.forall_mem_append.2 ⟨{}, ', '⟩')
    put('Parts.By' + S, mods + ['X86.Units' + cap, 'Routine.Serves'], ''.join(lemmas) + f"""open Routine in
theorem {s}good {{env : Env}} (hl : Loaded env machine) {given} : ∃ _ : Routines, {D}.Ok P{c} (2 ^ {R}) ∧
    Planned env machine P{c} (2 ^ {R} : ℕ) {X} {F} {s}done ∧ Planned env machine P{c} (2 ^ {R} : ℕ) {X} {F} {s}wide := by
  obtain ⟨T, st⟩ := standing (l := parts{c}) (rs := [{', '.join(s + k for k in have)}]) (by simp only [List.forall_mem_cons]; exact ⟨{''.join(f'h{k}, ' for k in have)}nofun⟩) (by decide +kernel)
{stands}  exact ⟨T, ⟨by decide +kernel, {gives("base")}, {gives("times")}, {f'fun _ => opens (sopenBase.gives conv{c} (by decide +kernel)) (sopenTimes.gives conv{c} (by decide +kernel)) (by decide)' if 'openBase' in have else 'fun h => absurd h (by decide +kernel)'}⟩, .of hl ({pu}) (by kernel_decide) (by kernel_decide) {sound} ({hr}),
    .wide hl ({pw}) (by kernel_decide) (by kernel_decide) {sound} ({hw})⟩
theorem {s}secrets : (Routine.each {s}one {s}paces 0 {secret}).all (caseOk machine {F} {f}_le {s}done {D}) = true := {checks['Secret']}
theorem {s}publics : (Routine.each {s}one {s}paces 0 {public}).all (settledOk machine {F} {f}_le {s}wide {D}) = true := {checks['Leaves']}
theorem {s}kept {{env : Env}} [Routines] (hl : Loaded env machine) (ok : {D}.Ok P{c} (2 ^ {R})) (P : Planned env machine P{c} (2 ^ {R} : ℕ) {X} {F} {s}done) (W : Planned env machine P{c} (2 ^ {R} : ℕ) {X} {F} {s}wide) :
    (∀ i ∈ {secret}, ∀ v ∈ {s}paces i, Keeps env machine P{c} {X} {F} ({D}.paced v) i ∧
    Serves env machine sysV (call machine {F}) P{c} ({D}.paced v) (2 ^ {R} : ℕ) {X} i) ∧ ∀ i ∈ ({public} : List ℕ), ∀ v ∈ {s}paces i, Leaves env machine P{c} (2 ^ {R} : ℕ) {X} {F} ({D}.paced v) i :=
  ⟨fun i hi v hv => ⟨Routine.keeps_at hl P ok {s}secrets i hi v hv, Routine.serves_at hl P (by decide) {s}secrets i hi v hv⟩, Routine.leaves_at hl W ok (by decide) {s}publics⟩
theorem {s}own {{env : Env}} (hl : Loaded env machine) {given} : ∃ _ : Routines, {D}.Ok P{c} (2 ^ {R}) ∧ (∀ i ∈ {secret}, ∀ v ∈ {s}paces i, Keeps env machine P{c} {X} {F} ({D}.paced v) i ∧
    Serves env machine sysV (call machine {F}) P{c} ({D}.paced v) (2 ^ {R} : ℕ) {X} i) ∧ ∀ i ∈ ({public} : List ℕ), ∀ v ∈ {s}paces i, Leaves env machine P{c} (2 ^ {R} : ℕ) {X} {F} ({D}.paced v) i :=
  let ⟨T, ok, P, W⟩ := {s}good hl {' '.join('h' + k for k in have)}
  ⟨T, ok, {s}kept hl ok P W⟩
""")
    key = {k: rows[n][0] + (f':{v}' if reads(rows[n][0]) else '') for k, n in have.items()}
    for k in have:      # the theorems on the routines take the place of the premises
        if k[0] == 'o':
            put(f'Parts.Linked{S}{k}', ['X86.Parts.Rows' + S, 'Routine.Linked', '..Kernel.All', '..Routines.Doubles.Main'], f'found {s}{k}At : Reloc := placing Routines.Doubles.prog machine\n'
                f'/-- STATUS: the routine meets its contract. -/\ntheorem {s}{k}_provided {{env : Env}} (hl : Loaded env machine) : {s}{k}.Provided limbs{c} env machine :=\n'
                f'  let ⟨_, f, q, v⟩ := Routines.Doubles.routines.{1 + (k == "openTimes")}\n  Routine.placed (at\' := {s}{k}At) v hl (Routine.{"affine" if k == "openTimes" else "jac"}384 (by decide) f q) (by kernel_decide)\n')
        if key[k] not in cores: continue
        m, q, g, layer, bridge = cores[key[k]].split()[:5]
        put(f'Parts.Linked{S}{k}', ['X86.Parts.Rows' + S, 'Routine.Linked', '..Kernel.All', '..' + m], f'found {s}{k}At : Reloc := placing {q} machine\n'
            f'/-- STATUS: the routine meets its contract. -/\ntheorem {s}{k}_provided {{env : Env}} (hl : Loaded env machine) : {s}{k}.Provided limbs{c} env machine :=\n'
            f'  Routine.provided {layer} (show linked {q} machine {g} {s}{k}At ({s}{k}.use machine) by kernel_decide) hl ({bridge} (by decide))\n')
    linked = [k for k in have if k[0] == 'o' or key[k] in cores]
    given, links = ' '.join(f'(h{k} : {s}{k}.Provided limbs{c} env machine)' for k in have if k not in linked), [f'X86.Parts.Linked{S}{k}' for k in linked]
    met = lambda hl: ' '.join(f'({s}{k}_provided {hl})' if k in linked else 'h' + k for k in have)
    wide_ = str(f[0] == 'i').lower()
    put('Parts.Joined' + S, ['X86.Parts.By' + S, 'X86.Higher' + cap, 'Served.Fields'] + links, f"""theorem {s}all {{env : Env}} (hl : Loaded env machine) {given} : ∃ _ : Routines, {D}.Ok P{c} (2 ^ {R}) ∧
    Planned env machine P{c} (2 ^ {R} : ℕ) {X} {F} {s}done ∧ Planned env machine P{c} (2 ^ {R} : ℕ) {X} {F} {s}wide ∧ (∀ u ∈ {s}paces 99, Cleans env machine sysV (call machine {F} (wipeRun ({D}.paced u))) {wide_}) ∧
    ∀ i ∈ {D}.numbers, ∀ u ∈ {s}paces i, Serves env machine sysV (call machine {F}) P{c} ({D}.paced u) (2 ^ {R} : ℕ) {X} i :=
  let ⟨T, ok, P, W⟩ := {s}good hl {met('hl')}
  let ⟨a, b⟩ := {s}kept hl ok P W
  have m : ∀ i ∈ {D}.own, i ∈ {secret} ∨ i ∈ ({public} : List ℕ) ∧ i < 100 := by decide +kernel
  ⟨T, ok, P, W, Routine.served (by decide +kernel) (Routine.lower (serves_{f} hl) (signs_{f} hl) (digested_{f} hl)) (higher_{f} hl).1 (higher_{f} hl).2
    (fun i hi v hv => (m i hi).elim (fun h => (a i h v hv).2) fun h => (b i h.1 v hv).serves h.2) (by kernel_decide)⟩
/-- STATUS: the runs that call routines on fastp_run_{f} keep their promises, those on secrets in constant time and with all cleared, and the C text is joined to all runs under this word CHOICE. -/
theorem {s}joined {{env : Env}} (hl : Loaded env machine) {given} : ∃ _ : Routines, {D}.Ok P{c} (2 ^ {R}) ∧ (∀ i ∈ {D}.own, ∀ v ∈ {s}paces i, Keeps env machine P{c} {X} {F} ({D}.paced v) i) ∧
    Text.JoinedAt env machine sysV (call machine {F}) P{c} {D} (2 ^ {R} : ℕ) {X} {wide_} {s}paces ∧
    Text.JoinedAny env machine sysV (call machine {F}) P{c} {D} {D} (2 ^ {R} : ℕ) {X} {wide_} {s}paces :=
  let ⟨T, ok, P, W, k⟩ := {s}all hl {' '.join('h' + k for k in have if k not in linked)}
  let ⟨a, b⟩ := {s}kept hl ok P W
  have m : ∀ i ∈ {D}.own, i ∈ {secret} ∨ i ∈ ({public} : List ℕ) := by decide +kernel
  ⟨T, ok, fun i hi v hv => (m i hi).elim (fun h => (a i h v hv).1) fun h => (b i h v hv).keeps, Routine.joined Routine.some_pace k (by kernel_decide)⟩
/-- STATUS: what the runs on public data leave depends only on what they are given. -/
theorem {s}leaves {{env : Env}} (hl : Loaded env machine) {given} : ∃ _ : Routines, ∀ i ∈ ({public} : List ℕ), ∀ v ∈ {s}paces i, Leaves env machine P{c} (2 ^ {R} : ℕ) {X} {F} ({D}.paced v) i :=
  let ⟨T, ok, P, W, _⟩ := {s}all hl {' '.join('h' + k for k in have if k not in linked)}
  ⟨T, ({s}kept hl ok P W).2⟩
/-- STATUS: the other runs are the calls that they are without routines. -/
theorem {s}others : ∀ i ∈ Dumps.{f}.numbers, i ∉ {D}.own → ∀ u, call machine {F} (({D}.paced u).runOf i) = call machine {F} ((Dumps.{f}.paced u).runOf i) :=
  Routine.others (by decide +kernel) (by kernel_decide)
""" + bool(secret) * f"""/-- STATUS: END clears 16,384 bytes below all that a routine and its handler use, for the frame of a signal. -/
theorem {s}room : ∀ x ∈ ([{', '.join(f'({n}, {s}{"times" if n == 1 else "base"})' for n in secret)}] : List (ℕ × Routine)), x.2.used + 16 + 16384 ≤ depth ({D}.run x.1) := by kernel_decide
""")
    all_values = [16 * h + u for h in ((6, 22, 14, 30) if f[0] == 'i' else (0,)) for u in range(16) if v is None or (16 * h + u) & mask[c] == v] if f[0] == 'i' else [*range(16), *range(128, 144)]
    text, mods = '', []
    for n in secret:      # Strict and Ordered, on stubs
        values = [u for u in all_values if n == 2 or not u & 128]
        k = 100 + len(stubs); stubs.append(f'({k}, "{f}", {D}, {n}, {values})'); g = lambda u: f'(stub flatProg "{f}" {1000 * k + u} (({D}.paced {u}).run {n}))'
        put(f'Parts.Tables{k}', ['X86.Parts.Stubs'], f'open Routine\nset_option kernel.piece 100\ntables tables{k} flatProg {g(values[-1])}\n')
        for u in values:
            put(f'Parts.Joins{k}x{u}', ['X86.Parts.StubsClosed', 'X86.Parts.Found' + S], f'open Routine\nset_option kernel.piece 100\ntheorem joins{k}x{u} : Stub.joins flatProg {s}done {g(u)} = true ∧ named flatProg (Stub.name "{f}" {1000 * k + u}) {g(u)} = true := ⟨by kernel_decide, named_of flatProg.trie_eq closed (by kernel_decide)⟩\n')
            mods.append(f'X86.Parts.Joins{k}x{u}')
            for l in [[8], [24], [40], [56]] if n == 1 else [[8, 24, 40, 56]]:
                put(f'Parts.Orders{k}x{u}x{l[0]}', [f'X86.Parts.Tables{k}'], 'open Routine\nset_option kernel.piece 100\n' + ''.join(f'theorem orders{k}x{u}x{r} : ordered flatProg {g(u)} {r} = true := by ordered_by tables{k}\n' for r in l))
                mods.append(f'X86.Parts.Orders{k}x{u}x{l[0]}')
        text += f'/-- STATUS: signals, pages, fences around MXCSR and after loads, single reads and cleared registers, stack and memory, for program {n} with these routines. -/\n' \
            f'theorem {s}strict{n} {{env : Env}} (hl : Loaded env prog) {given} : ∀ v ∈ {values}, Routine.Kept env prog "{f}" ({1000 * k} + v) (({D}.paced v).run {n}) :=\n' \
            f'  let ⟨_, _, ⟨⟨_, hp, g⟩, _⟩, _⟩ := {s}good (Stub.more_loaded hl) {met("(Stub.more_loaded hl)")}\n  ' + nest([f'Routine.kept_at flat_eq hl hp g.uses joins{k}x{u}.1 joins{k}x{u}.2 ' +
                nest([f'orders{k}x{u}x{r}' for r in (8, 24, 40, 56)] + ['nofun'], '(List.forall_mem_cons.2 ⟨{}, ', '⟩)') for u in values] + ['nofun'], 'List.forall_mem_cons.2 ⟨{},\n    ', '⟩') + '\n'
        tried = f'#control j{n} : Stub.joins flatProg {s}done {g(values[-1])}\n#control o{n} : [8, 24, 40, 56].all (ordered flatProg {g(values[-1])})\n' + (tried if n != secret[0] else '')
    put('Parts.Strict' + S, mods + ['X86.Parts.By' + S] + links, text)
    if os.environ.get('TRY'): put('Parts.TryStrict' + S, ['X86.Parts.Stubs', 'X86.Parts.Found' + S], 'open Routine\n' + tried)
    rooms[S] = secret and '[' + ', '.join(f'({n}, {s}{"times" if n == 1 else "base"})' for n in secret) + ']'
    joined.append(S); listed += f'{S} {f} {w} {mask[c] if v is not None else 0} {v or 0} {" ".join(have)}\n'
put('Parts.Stubs', ['X86.Parts.Rows' + S for S in joined] + ['Routine.StrictSound', 'X86.StubWords', '..Kernel.Made'], f'x86_more routineStubs machine [include_str "../machine.S", Routine.file [{", ".join(stubs)}]]\n'
    'def prog : Program := Stub.more machine routineStubs.code routineStubs.labels\n/-- The same in a form that counts as written out, so that its tables are made once. -/\n'
    'def flatProg : Program := ⟨List.append machine.code routineStubs.code, machine.data, List.append machine.labels routineStubs.labels⟩\ntheorem flat_eq : prog = flatProg := rfl\nprogram_more flatProg machine routineStubs.code\n'
    'found seen : ℕ := Kernel.reachedFrom flatProg (routineStubs.labels.map (·.2))\nfound size : ℕ := flatProg.code.length\n')
put('Parts.StubsClosed', ['X86.Parts.Stubs'], 'theorem closed : Isa.Kernel.iter (Kernel.closedStep flatProg.trie seen) size 0 = some size ∧ (flatProg.trie.get size).isNone = true := ⟨by kernel_decide, by decide +kernel⟩\n')
put('Parts.StubsSize', ['X86.Parts.Stubs', 'X86.StubShape'], 'found before : ℕ := machine.code.length\ntheorem before_eq : machine.code.length = before := by kernel_decide\n'
    'theorem drop_any {p : Program} {n} (h : p.code.length = n) (code names e) : (Stub.more p code names).code.drop e = if n ≤ e then code.drop (e - n) else (p.code ++ code).drop e := by\n'
    '  subst h; split\n  · rw [Stub.more, List.drop_append, List.drop_of_length_le ‹_›]; rfl\n  · rfl\n'
    'theorem drop_stubs (e) : prog.code.drop e = if before ≤ e then routineStubs.code.drop (e - before) else (machine.code ++ routineStubs.code).drop e := drop_any (p := machine) before_eq _ _ e\n'
    'open StubCalls in\ndef stubCalls (x : ℕ × String × Dump × ℕ × List ℕ) : Bool := let (k, f, D, i, vs) := x\n  callsOn prog routineStubs.labels f k (D.run i) && vs.all fun v => entersAt prog routineStubs.labels f (1000 * k + v) v k\n')
for k, x in enumerate(stubs): put(f'Parts.StubsCall{k}', ['X86.Parts.StubsSize'], f'theorem stub_calls{k} : stubCalls {x} = true := by\n  simp only [stubCalls, StubCalls.callsOn, StubCalls.entersAt, drop_stubs]; decide +kernel\n')
put('Parts.StubsCall', [f'X86.Parts.StubsCall{k}' for k in range(len(stubs))], '/-- STATUS: each stub writes the program and the constants of its run, with its value of PACE, and then calls the entry of its field on them. -/\n'
    f'theorem routine_stubs_call : ∀ x ∈ [{", ".join(stubs)}], stubCalls x = true :=\n  ' + nest([f'stub_calls{k}' for k in range(len(stubs))] + ['nofun'], 'List.forall_mem_cons.2 ⟨{}, ', '⟩') + '\n')
put('Parts.Rooms', ['X86.Parts.Rows' + S for S in joined if rooms[S]], ''.join(f'/-- STATUS: as `room`, for the stack that routines.h gives the routine. -/\ntheorem {S}.room_given : ∀ x ∈ ({rooms[S]} : List (ℕ × Routine)), x.2.stack + 16384 ≤ depth ({S}.dump.run x.1) := by kernel_decide\n' for S in joined if rooms[S]))
put('Sets', ['X86.Parts.StubsCall'] + [f'X86.Parts.{k}{S}' for S in joined for k in ('Joined', 'Strict')], '')
open('sets.txt', 'w').write(listed)
