# alone.py (run by calls.py after sets.py): Strict and Ordered for the programs on secrets that a set leaves alone, with its word CHOICE in the memory.
stubs, tops, seen = [], [], set()
for S, f, w, *_ in map(str.split, listed.splitlines()):
    if (f, w) in seen: continue
    seen.add((f, w)); cap, D, w, text, mods, back = f.capitalize(), S + '.dump', int(w), '', [], ''
    for n in [0, 2] * (not w >> 16 & 255) + [1] * (not w >> 24 & 255) + [12]:
        values = [*range(32), *range(128, 160)] if n == 2 else list(range(16))
        k = 200 + len(stubs); stubs.append(f'({k}, "{f}", {D}, {n}, {values})'); g = lambda u: f'(stub aloneFlat "{f}" {1000 * k + u} (({D}.paced {u}).run {n}))'
        for u in values:
            put(f'Parts.AloneJoins{k}x{u}', ['X86.Parts.AloneClosed', f'X86.Parts.Found{cap}secret'], f'open Routine\nset_option kernel.piece 100\ntheorem joins{k}x{u} : Stub.joins aloneFlat {f}_secret {g(u)} = true ∧ '
                f'named aloneFlat (Stub.name "{f}" {1000 * k + u}) {g(u)} = true := ⟨by kernel_decide, named_of aloneFlat.trie_eq alone_closed (by kernel_decide)⟩\n')
            put(f'Parts.AloneOrders{k}x{u}', ['X86.Parts.Alone'], f'open Routine\nset_option kernel.piece 100\ntheorem orders{k}x{u} : Stub.ordered aloneFlat {g(u)} = true := by kernel_decide\n')
            mods += [f'X86.Parts.AloneJoins{k}x{u}', f'X86.Parts.AloneOrders{k}x{u}']
        text += f'/-- STATUS: signals, pages, fences around MXCSR and after loads, single reads and cleared registers, stack and memory, for program {n}, which these routines leave alone. -/\n' \
            f'theorem {S}.alone{n} {{env : Env}} (hl : Loaded env aloneProg) : ∀ v ∈ {values}, Routine.Kept env aloneProg "{f}" ({1000 * k} + v) (({D}.paced v).run {n}) :=\n' \
            f'  let ⟨⟨_, hp, g⟩, _⟩ := secret_units_{f} (Stub.more_loaded hl)\n  ' + nest([f'Routine.kept_at alone_eq hl hp g.uses joins{k}x{u}.1 joins{k}x{u}.2 (List.all_eq_true.1 orders{k}x{u})' for u in values] + ['nofun'], 'List.forall_mem_cons.2 ⟨{},\n    ', '⟩') + '\n'
        back += f'''/-- STATUS: witness: an environment and a state meet the premises of {S}.alone{n}, and from there, whatever others write, a watched run returns. -/
theorem {S}.alone_returns{n} : ∀ v ∈ {values}, ∀ a, let r := ({D}.paced v).run {n}; ReturnsWatched aloneProg (Stub.name "{f}" ({1000 * k} + v)) (Stub.args r) (Routine.room r) a :=
  have m : {values}.all (fun v => let r := ({D}.paced v).run {n}; Isa.Witness.moderate aloneFlat {{ entry := 0, args := Stub.args r, stack := Routine.room r, «alias» := true }}) = true := by kernel_decide
  fun v hv a => strict_runs (fun _ l => ({S}.alone{n} l v hv).1) (alone_eq ▸ List.all_eq_true.1 m v hv) a
'''
    put('Parts.Alone' + S, mods + ['X86.Units' + cap], text); put('Parts.AloneReturns' + S, ['X86.Parts.Alone' + S, 'X86.StubWitness'], 'open StubWitness\n' + back); tops.append(S)
put('Parts.Alone', ['X86.Parts.Rows' + S for S in tops] + ['Routine.StrictSound', 'X86.StubWords', 'X86.StubShape', '..Kernel.Made'], f'x86_more aloneStubs machine [include_str "../machine.S", Routine.file [{", ".join(stubs)}]]\n'
    'def aloneProg : Program := Stub.more machine aloneStubs.code aloneStubs.labels\n'
    'def aloneFlat : Program := ⟨List.append machine.code aloneStubs.code, machine.data, List.append machine.labels aloneStubs.labels⟩\ntheorem alone_eq : aloneProg = aloneFlat := rfl\nprogram_more aloneFlat machine aloneStubs.code\n'
    'found aloneSeen : ℕ := Kernel.reachedFrom aloneFlat (aloneStubs.labels.map (·.2))\nfound aloneSize : ℕ := aloneFlat.code.length\n')
put('Parts.AloneClosed', ['X86.Parts.Alone'], 'set_option kernel.piece 1\ntheorem alone_closed : Isa.Kernel.iter (Kernel.closedStep aloneFlat.trie aloneSeen) aloneSize 0 = some aloneSize ∧ (aloneFlat.trie.get aloneSize).isNone = true := ⟨by kernel_decide, by decide +kernel⟩\n')
put('Parts.AloneSize', ['X86.Parts.Alone', 'X86.Parts.StubsSize'], 'theorem drop_alone (e) : aloneProg.code.drop e = if before ≤ e then aloneStubs.code.drop (e - before) else (machine.code ++ aloneStubs.code).drop e := drop_any (p := machine) before_eq _ _ e\n'
    'open StubCalls in\ndef aloneCalls (x : ℕ × String × Dump × ℕ × List ℕ) : Bool := let (k, f, D, i, vs) := x\n  callsOn aloneProg aloneStubs.labels f k (D.run i) && vs.all fun v => entersAt aloneProg aloneStubs.labels f (1000 * k + v) v k\n')
for k, x in enumerate(stubs): put(f'Parts.AloneCall{k}', ['X86.Parts.AloneSize'], f'theorem alone_calls{k} : aloneCalls {x} = true := by\n  simp only [aloneCalls, StubCalls.callsOn, StubCalls.entersAt, drop_alone]; decide +kernel\n')
stub_text('Alone', 'alone', 'aloneStubs', stubs)
put('SetsAlone', ['X86.Parts.AloneText'] + [f'X86.Parts.AloneReturns{S}' for S in tops] + [f'X86.Parts.AloneCall{k}' for k in range(len(stubs))], 'omit [Routines] in\n/-- STATUS: each stub writes the program and the constants of its run, with its value of PACE, and then calls the entry of its field on them. -/\n'
    f'theorem alone_stubs_call : ∀ x ∈ [{", ".join(stubs)}], aloneCalls x = true :=\n  ' + nest([f'alone_calls{k}' for k in range(len(stubs))] + ['nofun'], 'List.forall_mem_cons.2 ⟨{}, ', '⟩') + '\n')
