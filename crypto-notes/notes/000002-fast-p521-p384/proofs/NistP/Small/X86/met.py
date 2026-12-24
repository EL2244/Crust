# met.py (run by calls.py after sets.py): for each set of routines, witnesses for the premises; and the text of the stubs, read in parts.
watched = []
for S, f, w, _, _, *have in map(str.split, listed.splitlines()):
    c, X, F, D, s = f[-3:], fields[f], f'(field "{f}")', S + '.dump', S + '.'
    secret = [0, 2] * ('base' in have) + [1] * ('times' in have)
    put('Parts.Met' + S, ['X86.Parts.Joined' + S, 'Routine.Met'], f"""/-- STATUS: witness: the runs that the routines change run, and what they leave in rax and at out keeps the promise. -/
theorem {s}wrote : ∃ _ : Routines, ∀ i ∈ {D}.own, ∀ v ∈ {s}paces i, Routine.Wrote machine P{c} {X} {F} ({D}.paced v) i :=
  have k : {D}.own.all (fun i => ({s}paces i).all fun v => Routine.fine machine {F} ({D}.paced v) i) = true := by kernel_decide
  let ⟨T, _, a, _⟩ := {s}joined (Met.loaded (g := call machine {F} ({D}.run 0)) (by kernel_decide))
  ⟨T, fun i hi v hv => .of (List.all_eq_true.1 (List.all_eq_true.1 k i hi) v hv) (a i hi v hv)⟩
/-- STATUS: the runs marked secret are those on keys and nonces. -/
theorem {s}marked : Routine.Marked {D} := by kernel_decide
""" + f"""/-- STATUS: witness: words hold the key 1, the nonce 1, the digest 1, the point G and the factor 1 as these runs are given them. -/
theorem {s}held : ∃ _ : Routines, ∀ i ∈ {secret}, Routine.Held P{c} {D} {X} i :=
  let ⟨T, ok, _⟩ := {s}joined (Met.loaded (g := call machine {F} ({D}.run 0)) (by kernel_decide))
  ⟨T, by simp only [List.forall_mem_cons]; exact ⟨{''.join('.of ok (by kernel_decide) (by kernel_decide) (by kernel_decide), ' for _ in secret)}nofun⟩⟩
""" * bool(secret))
    for x in stubs:
        k, g, d, n, values = re.fullmatch(r'\((\d+), "(\w+)", (\S+), (\d), (\[.*\])\)', x).groups()
        if d == D: watched.append((S, f"""/-- STATUS: witness: an environment and a state meet the premises of {s}strict{n}, and from there, whatever others write, a watched run returns. -/
theorem {s}returns{n} : ∀ v ∈ {values}, ∀ a, let r := ({D}.paced v).run {n}; ReturnsWatched prog (Stub.name "{g}" ({1000 * int(k)} + v)) (Stub.args r) (Routine.room r) a :=
  have m : {values}.all (fun v => let r := ({D}.paced v).run {n}; Isa.Witness.moderate flatProg {{ entry := 0, args := Stub.args r, stack := Routine.room r, «alias» := true }}) = true := by kernel_decide
  fun v hv a => strict_runs (fun _ l => ({s}strict{n} l v hv).1) (flat_eq ▸ List.all_eq_true.1 m v hv) a
"""))
for S in dict.fromkeys(x[0] for x in watched): put('Parts.Returns' + S, ['X86.Parts.Strict' + S, 'X86.StubWitness'], 'open StubWitness\n' + ''.join(x[1] for x in watched if x[0] == S))
def stub_text(M, x, p, stubs):      # module, names, program
    n, read = 48, f'⟨{p}.code, {p}.labels, [], []⟩'
    put(f'Parts.{M}Lines', [f'X86.Parts.{M}', 'Routine.StubText'], f'open Reading\nset_option maxHeartbeats 0\nwritten {x}Text : List String := routineLines [{", ".join(stubs)}]\n'
        f'found {x}Cuts : List Mark := (marks (parseRaw true) {{ placed := machine.code.length }} {x}Text ((List.range {n + 1}).map (· * {x}Text.length / {n}))).1\n'
        f'found {x}Keys : Table := keyed (symbols (machine.labels ++ {p}.labels) [])\nfound {x}Names : List (List ℕ) := spelled {x}Keys\n')
    for j in range(0, n, 3): put(f'Parts.{M}Read{j // 3}', [f'X86.Parts.{M}Lines'], 'open Reading\nset_option maxHeartbeats 0\nset_option Elab.async false\n' + ''.join(
        f'found {x}Lines{k} : List (List ℕ) := (slice {x}Text ({x}Cuts[{k}]!.at 0) ({x}Cuts[{k + 1}]!.at 0)).map (·.toList.map Char.toNat)\n'
        f'theorem {x}Read{k} : Reading.Part (parseRaw true) {x}Keys {x}Text {read} {x}Cuts {k} := ⟨chars {x}Lines{k}, by kernel_rfl, by rw [parseRaw.t_eq]; decide +kernel⟩\n' for k in range(j, j + 3)))
    put(f'Parts.{M}Text', [f'X86.Parts.{M}Read{j}' for j in range(n // 3)], 'open Reading\nset_option maxHeartbeats 0\n/-- STATUS: the stubs are those of the text that Routine.file writes. -/\n'
        f'theorem {x}_stubs : Follows {x}Text machine {p}.code {p}.labels :=\n'
        f'  reads (k := {x}Keys) (m := {x}Cuts) (n := {n}) (j := 0) (by kernel_rfl) (named (chars {x}Names) (by kernel_rfl) (by decide +kernel)) (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by\n'
        f'    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and]; exact {"⟨" * (n - 1)}{x}Read0{"".join(f", {x}Read{i}⟩" for i in range(1, n))})\n')
stub_text('Stubs', 'routine', 'routineStubs', stubs)
put('SetsMet', ['X86.Parts.StubsText'] + [f'X86.Parts.Met{S}' for S in joined] + [f'X86.Parts.Returns{S}' for S in dict.fromkeys(x[0] for x in watched)], '')
